//! The composition root (`architecture.md` §6): builds the Store, Clock, Notifier and Scheduler from
//! the configuration, applies the start rule for unleased rights, runs the lease reaper, and
//! serves the API until a shutdown signal or a corrupt store.

use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use entelia_engine::clock::SystemClock;
use entelia_engine::engine::{Engine, EngineConfig};
use entelia_engine::scheduler::{Candidate, Fair, OfferEvent, OfferMeta, Random, Scheduler};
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
    fn on_event(&self, event: &OfferEvent, meta: &mut OfferMeta, now: u64, seq: u64) {
        match self {
            Policy::Fair(p) => p.on_event(event, meta, now, seq),
            Policy::Random(p) => p.on_event(event, meta, now, seq),
        }
    }

    fn select(&self, candidates: &[Candidate<'_>], now: u64) -> Option<usize> {
        match self {
            Policy::Fair(p) => p.select(candidates, now),
            Policy::Random(p) => p.select(candidates, now),
        }
    }

    fn page_size(&self, exposed_count: u32) -> u32 {
        match self {
            Policy::Fair(p) => p.page_size(exposed_count),
            Policy::Random(p) => p.page_size(exposed_count),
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

/// Builds the application: opens the Engine, reads the tokens, applies the start rule for
/// unleased rights (`engine.md` §11), before any request is accepted.
pub fn build(config: Config) -> Result<Arc<App>, String> {
    let waiters = Waiters::default();
    let engine = open_engine(&config, waiters.clone())?;
    let worker_token = token(&config.server.worker_token_file)?;
    let admin_token = token(&config.server.admin_token_file)?;
    let exposure_token = config.server.exposure_token_file.as_deref().map(token).transpose()?;
    start_rule(&engine, config.lease.unleased_on_start)?;
    Ok(Arc::new(App {
        engine: Arc::new(engine),
        external_token_dir: config.server.external_token_dir.clone(),
        config,
        waiters,
        worker_token,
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

/// Serves on `listener` until ctrl-c, SIGTERM or a corrupt store. Waiting acquires end at once
/// (`204`); requests in progress finish. After a corrupt store it returns an error, so the process
/// exits with a failure status.
pub async fn serve(app: Arc<App>, listener: tokio::net::TcpListener) -> std::io::Result<()> {
    let reaper = tokio::spawn(reaper(Arc::clone(&app)));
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
