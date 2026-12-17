//! The composition root (`architecture.md` §6): builds the Store, Clock, Notifier and Scheduler from
//! the configuration, applies the start rule for unleased rights, runs the lease reaper, and
//! serves the API until a shutdown signal or a corrupt store.

use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use entelia_engine::clock::SystemClock;
use entelia_engine::engine::{Engine, EngineConfig};
use entelia_engine::scheduler::{Candidate, Fair, OfferEvent, OfferFacts, OfferMeta, Random, Scheduler};
use entelia_store_sqlite::SqliteStore;
use tokio::sync::Notify;

use crate::config::{Config, UnleasedOnStart};
use crate::http::{App, ServerEngine, router};
use crate::waiters::Waiters;

/// The configured offer policy (`scheduler.md` §3): `fair`, or the test policy `random`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Policy {
    Fair(Fair),
    Random(Random),
}

impl Scheduler for Policy {
    fn on_event(&self, event: &OfferEvent, facts: &OfferFacts, meta: &mut OfferMeta, now: u64, seq: u64) {
        match self {
            Policy::Fair(p) => p.on_event(event, facts, meta, now, seq),
            Policy::Random(p) => p.on_event(event, facts, meta, now, seq),
        }
    }

    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize> {
        match self {
            Policy::Fair(p) => p.select(candidates, now),
            Policy::Random(p) => p.select(candidates, now),
        }
    }

    fn page_size(&self) -> u32 {
        match self {
            Policy::Fair(p) => p.page_size(),
            Policy::Random(p) => p.page_size(),
        }
    }
}

pub fn scheduler(config: &Config) -> Policy {
    match config.scheduler.policy.as_str() {
        "random" => Policy::Random(Random { seed: config.scheduler.seed }),
        _ => Policy::Fair(Fair {
            idle_offer_interval_ms: config.scheduler.idle_offer_interval_ms,
            max_retry_delay_ms: config.scheduler.max_retry_delay_ms,
        }),
    }
}

/// Opens the store of `config` and the Engine over it.
pub fn open_engine(config: &Config, waiters: Waiters) -> Result<ServerEngine, String> {
    let store = SqliteStore::open(&config.store.path)
        .map_err(|e| format!("cannot open the store {}: {e:?}", config.store.path.display()))?;
    let classifier = crate::classify::named(&config.acquire.classifier)
        .ok_or_else(|| format!("unknown classifier {:?}", config.acquire.classifier))?;
    let engine_config =
        EngineConfig { checkpoint_interval_records: config.checkpoint.interval_records, classifier };
    Engine::open_with(store, SystemClock, waiters, scheduler(config), engine_config)
        .map_err(|e| format!("cannot open the Engine: {e:?}"))
}

/// Removes the archive files no row names (store-sqlite.md §4.3): of an archive interrupted before
/// its transaction, or released by a forget. It may wait for a backup and for older reads, so no
/// request or start waits for it. A failure leaves them for the next collection and changes
/// nothing logical.
pub fn collect(engine: &ServerEngine) {
    match engine.store().collect_archive() {
        Ok(files) if files > 0 => tracing::info!(files, "removed unreferenced archive files"),
        Ok(_) => {}
        Err(error) => tracing::warn!(error = %error, "collecting unreferenced archive files"),
    }
}

/// The token in `path`, created with a random one (mode 0600 where supported) if absent.
pub fn token(path: &Path) -> Result<String, String> {
    match std::fs::read_to_string(path) {
        Ok(text) if !text.trim().is_empty() => Ok(text.trim().to_string()),
        Ok(_) => Err(format!("the token file {} is empty", path.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let mut raw = [0u8; 32];
            getrandom::fill(&mut raw).map_err(|e| format!("no random source: {e}"))?;
            let token: String = raw.iter().map(|b| format!("{b:02x}")).collect();
            write_private(path, &token).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
            tracing::info!(path = %path.display(), "created a token file");
            Ok(token)
        }
        Err(e) => Err(format!("cannot read {}: {e}", path.display())),
    }
}

fn write_private(path: &Path, text: &str) -> std::io::Result<()> {
    use std::io::Write as _;
    let mut options = std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        options.mode(0o600);
    }
    options.open(path)?.write_all(text.as_bytes())
}

/// The initial Worker credentials of `path` (api.md §2.1): names of 1 to 64 characters without `/`
/// (so no credential's Workers are another's), distinct, each token from its own file; classes
/// need a classifier. Returns `(name, token, classes)`.
type Initial = (String, String, Option<Vec<String>>);

fn worker_credentials(path: &std::path::Path, classifier: &str) -> Result<Vec<Initial>, String> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct File {
        credentials: Vec<Entry>,
    }
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Entry {
        name: String,
        token_file: std::path::PathBuf,
        classes: Option<Vec<String>>,
    }
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file: File = serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut names = std::collections::BTreeSet::new();
    let mut out = Vec::new();
    for c in file.credentials {
        if c.name.is_empty()
            || c.name.contains('/')
            || c.name.chars().count() > 64
            || !names.insert(c.name.clone())
        {
            return Err(format!(
                "{}: credential name {:?}: 1 to 64 characters, no '/', distinct",
                path.display(),
                c.name
            ));
        }
        if c.classes.is_some() && classifier == "none" {
            return Err(format!(
                "{}: credential {:?} has classes, but acquire.classifier is \"none\"",
                path.display(),
                c.name
            ));
        }
        let token_file = if c.token_file.is_relative() {
            path.parent().unwrap_or(std::path::Path::new(".")).join(&c.token_file)
        } else {
            c.token_file
        };
        out.push((c.name, token(&token_file)?, c.classes));
    }
    Ok(out)
}

/// Adds the initial credentials to the store's (engine.md §18), each as an admin add would: one
/// already there alike is kept as it is; a name or a token used otherwise refuses the start.
fn load_credentials(
    engine: &ServerEngine,
    initial: Vec<Initial>,
    unrestricted: Option<&str>,
) -> Result<(), String> {
    for (name, token, classes) in initial {
        let digest = crate::http::sha256(&token);
        if unrestricted.is_some_and(|t| crate::http::sha256(t) == digest) {
            return Err(format!("credential {name:?}: its token is the unrestricted Worker token"));
        }
        match engine.add_credential(&name, &digest, classes.as_deref()) {
            Ok(added) if added.created => {
                tracing::info!(credential = %name, "added an initial Worker credential")
            }
            Ok(added) if added.credential.disabled.is_some() => {
                tracing::warn!(credential = %name, "an initial Worker credential is disabled; it stays disabled")
            }
            Ok(_) => {}
            Err(entelia_engine::engine::EngineError::CredentialExists) => {
                return Err(format!(
                    "credential {name:?}: the store has a credential of this name, or of this token, \
                     that differs (a name and a token are used once, ever)"
                ));
            }
            Err(e) => return Err(format!("credential {name:?}: {e:?}")),
        }
    }
    Ok(())
}

/// Builds the application: opens the Engine, reads the tokens, adds the initial credentials,
/// applies the start rule for unleased rights (`engine.md` §11), before any request is accepted.
pub fn build(config: Config) -> Result<Arc<App>, String> {
    let worker_token = config
        .server
        .unrestricted_worker_token
        .then(|| token(&config.server.worker_token_file))
        .transpose()?;
    let initial = match &config.server.worker_credentials_file {
        Some(path) => worker_credentials(path, &config.acquire.classifier)?,
        None => Vec::new(),
    };
    let waiters = Waiters::default();
    let engine = open_engine(&config, waiters.clone())?;
    load_credentials(&engine, initial, worker_token.as_deref())?;
    let admin_token = token(&config.server.admin_token_file)?;
    let exposure_token = config.server.exposure_token_file.as_deref().map(token).transpose()?;
    start_rule(&engine, config.lease.unleased_on_start)?;
    let engine = Arc::new(engine);
    let collector = Arc::clone(&engine);
    std::thread::spawn(move || collect(&collector));
    Ok(Arc::new(App {
        engine,
        external_token_dir: config.server.external_token_dir.clone(),
        config,
        waiters,
        worker_token,
        credential_cache: std::sync::Mutex::new(std::collections::HashMap::new()),
        admin_token,
        exposure_token,
        stopped: AtomicBool::new(false),
        stopping: Notify::new(),
        draining: AtomicBool::new(false),
    }))
}

/// Unleased rights are revoked at start, one revoke each, unless the configuration keeps them.
/// Leased rights keep their absolute expiry; the reaper's first pass revokes those that expired.
pub fn start_rule(engine: &ServerEngine, rule: UnleasedOnStart) -> Result<(), String> {
    if rule == UnleasedOnStart::Keep {
        return Ok(());
    }
    let rights = engine.rights().map_err(|e| format!("cannot list rights: {e:?}"))?;
    for right in rights.iter().filter(|r| r.lease_expires.is_none()) {
        engine.revoke(&right.executor).map_err(|e| format!("cannot revoke {:?}: {e:?}", right.executor))?;
        tracing::info!(executor = ?right.executor, right = right.x, "revoked an unleased right at start");
    }
    Ok(())
}

/// The lease reaper: revokes expired rights every `lease.reaper_interval_ms` (D6 revoke).
pub async fn reaper(app: Arc<App>) {
    let mut interval = tokio::time::interval(Duration::from_millis(app.config.lease.reaper_interval_ms));
    interval.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
    loop {
        interval.tick().await;
        match app.call(|e| e.expire_leases()).await {
            Ok(expired) if !expired.is_empty() => tracing::info!(count = expired.len(), "leases expired"),
            Ok(_) => {}
            Err(e) => tracing::warn!(code = e.code, message = %e.message, "lease reaper"),
        }
    }
}

/// How long after a checkpoint that failed the next one is tried.
const CHECKPOINT_RETRY: Duration = Duration::from_secs(1);

/// Writes the checkpoints commits report as due (`engine.md` §9), one at a time, so no answer waits
/// for one; first whatever was due when the server stopped. A failure is logged with the count
/// and tried again; `Corrupt` stops the server.
pub async fn checkpointer(app: Arc<App>) {
    loop {
        while let Err(e) = app.call(|e| e.checkpoint_if_due()).await {
            let failures = app.engine.checkpoint_failures();
            tracing::warn!(code = e.code, message = %e.message, failures, "checkpoint");
            tokio::time::sleep(CHECKPOINT_RETRY).await;
        }
        app.waiters.checkpoints().notified().await;
    }
}

/// The archiver (`store-sqlite.md` §4.3): every `archive.interval_ms`, moves the records at or
/// below the latest checkpoint into segment files, `archive.segment_records` at most each. It
/// never stops the server: a failure is logged and tried again at the next interval.
pub async fn archiver(app: Arc<App>) {
    let each = app.config.archive.segment_records;
    let mut interval = tokio::time::interval(Duration::from_millis(app.config.archive.interval_ms));
    interval.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
    loop {
        interval.tick().await;
        let engine = Arc::clone(&app.engine);
        let done = tokio::task::spawn_blocking(move || -> Result<(u64, u64), String> {
            use entelia_engine::store::{ReadTx, Store};
            let store = engine.store();
            let sealed = store.read(|tx| tx.last_checkpoint()).map_err(|e| format!("{e:?}"))?.unwrap_or(0);
            let (mut segments, mut last) = (0, 0);
            while let Some((_, hi)) = store.archive(sealed, each).map_err(|e| e.0)? {
                (segments, last) = (segments + 1, hi);
            }
            Ok((segments, last))
        })
        .await;
        match done {
            Ok(Ok((0, _))) => {}
            Ok(Ok((segments, last))) => tracing::info!(segments, through = last, "archived"),
            Ok(Err(e)) => tracing::warn!(error = %e, "archiver"),
            Err(e) => tracing::warn!(error = %e, "archiver"),
        }
    }
}

/// Serves on `listener` until ctrl-c, SIGTERM or a corrupt store. Waiting acquires end at once
/// (`204`); requests in progress finish. After a corrupt store it returns an error, so the process
/// exits with a failure status.
pub async fn serve(app: Arc<App>, listener: tokio::net::TcpListener) -> std::io::Result<()> {
    let reaper = tokio::spawn(reaper(Arc::clone(&app)));
    let checkpointer = tokio::spawn(checkpointer(Arc::clone(&app)));
    let archiver = (app.config.archive.segment_records > 0).then(|| tokio::spawn(archiver(Arc::clone(&app))));
    let stopping = Arc::clone(&app);
    let shutdown = async move {
        tokio::select! {
            _ = signal() => tracing::info!("shutting down"),
            _ = stopping.stopping.notified() => tracing::error!("stopping: the store reported corruption"),
        }
        stopping.drain();
    };
    let result = axum::serve(listener, router(Arc::clone(&app))).with_graceful_shutdown(shutdown).await;
    reaper.abort();
    checkpointer.abort();
    if let Some(archiver) = archiver {
        archiver.abort();
    }
    result?;
    if app.stopped.load(std::sync::atomic::Ordering::SeqCst) {
        return Err(std::io::Error::other(
            "stopped: the store reported corruption or failed a check; run `entelia-server verify`",
        ));
    }
    Ok(())
}

async fn signal() {
    let ctrl_c = tokio::signal::ctrl_c();
    #[cfg(unix)]
    {
        let mut term = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate())
            .expect("a SIGTERM handler");
        tokio::select! {
            _ = ctrl_c => {}
            _ = term.recv() => {}
        }
    }
    #[cfg(not(unix))]
    {
        let _ = ctrl_c.await;
    }
}
