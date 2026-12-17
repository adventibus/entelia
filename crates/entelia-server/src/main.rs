//! `entelia-server`: `init`, `serve`, `verify`, `backup`, `forget`, `credentials` (`architecture.md`
//! §2.3, §6).

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use entelia_engine::clock::SystemClock;
use entelia_server::config::{Config, LogFormat, LogLevel};
use entelia_server::http::ServerEngine;
use entelia_server::serve;
use entelia_server::waiters::Waiters;
use entelia_store_sqlite::SqliteStore;

const USAGE: &str = "\
usage:
  entelia-server init --initial <m0.json> [--state <file>] [--config <file>]
  entelia-server serve [--state <file>] [--config <file>]
  entelia-server verify [--state <file>] [--config <file>]
  entelia-server backup <destination> [--state <file>] [--config <file>]
  entelia-server forget <before> <generation> [--state <file>] [--config <file>]
  entelia-server credentials list [--state <file>] [--config <file>]
  entelia-server credentials add <name> <token_sha256> [<class>…] [--state <file>] [--config <file>]
  entelia-server credentials disable <name> [--state <file>] [--config <file>]
  entelia-server credentials disable-all [--state <file>] [--config <file>]

  --config  the configuration file (TOML); without it, every value is its default
  --state   the store file; overrides [store] path";

struct Args {
    command: String,
    config: Option<PathBuf>,
    state: Option<PathBuf>,
    initial: Option<PathBuf>,
    positional: Vec<String>,
}

fn parse_args() -> Result<Args, String> {
    let mut args = std::env::args().skip(1);
    let command = args.next().ok_or("no command")?;
    let mut parsed = Args { command, config: None, state: None, initial: None, positional: Vec::new() };
    while let Some(arg) = args.next() {
        let mut value = |name: &str| args.next().map(PathBuf::from).ok_or(format!("{name} needs a value"));
        match arg.as_str() {
            "--config" => parsed.config = Some(value("--config")?),
            "--state" => parsed.state = Some(value("--state")?),
            "--initial" => parsed.initial = Some(value("--initial")?),
            "-h" | "--help" => return Err(String::new()),
            other if other.starts_with('-') => return Err(format!("unknown option {other}")),
            other => parsed.positional.push(other.to_string()),
        }
    }
    Ok(parsed)
}

fn load_config(args: &Args) -> Result<Config, String> {
    let mut config = match &args.config {
        Some(path) => {
            let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
            Config::parse(&text).map_err(|e| format!("{}: {e}", path.display()))?
        }
        None => Config::default(),
    };
    if let Some(state) = &args.state {
        config.store.path = state.clone();
    }
    Ok(config)
}

fn init_logging(config: &Config) {
    let level = match config.log.level {
        LogLevel::Error => "error",
        LogLevel::Warn => "warn",
        LogLevel::Info => "info",
        LogLevel::Debug => "debug",
        LogLevel::Trace => "trace",
    };
    let builder = tracing_subscriber::fmt().with_env_filter(level).with_writer(std::io::stderr);
    match config.log.format {
        LogFormat::Json => builder.json().init(),
        LogFormat::Text => builder.init(),
    }
}

fn run(args: Args) -> Result<(), String> {
    let config = load_config(&args)?;
    init_logging(&config);
    match args.command.as_str() {
        "init" => {
            let path = args.initial.as_ref().ok_or("init needs --initial <m0.json>")?;
            let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
            let m0 = entelia_server::wire::parse_initial(&text)?;
            let store = SqliteStore::create(&config.store.path)
                .map_err(|e| format!("cannot create {}: {e:?}", config.store.path.display()))?;
            ServerEngine::init(&store, &serve::scheduler(&config), &SystemClock, &m0).map_err(|e| {
                drop(store);
                remove_store(&config.store.path);
                format!("invalid initial configuration: {e:?}")
            })?;
            println!("initialized {}", config.store.path.display());
            Ok(())
        }
        "serve" => {
            config.validate()?;
            let runtime = tokio::runtime::Runtime::new().map_err(|e| e.to_string())?;
            let served = runtime.block_on(async {
                let listener = tokio::net::TcpListener::bind(&config.server.listen)
                    .await
                    .map_err(|e| format!("cannot listen on {}: {e}", config.server.listen))?;
                let app = serve::build(config.clone())?;
                tracing::info!(listen = %config.server.listen, store = %config.store.path.display(), "serving");
                serve::serve(app, listener).await.map_err(|e| e.to_string())
            });
            // Background work may be waiting for a backup or an old read (store-sqlite.md §4.3);
            // what is left after this is abandoned as by a crash, which every transaction survives.
            runtime.shutdown_timeout(std::time::Duration::from_secs(30));
            served
        }
        "verify" => {
            let engine: ServerEngine = serve::open_engine(&config, Waiters::default())?;
            engine.verify().map_err(|e| format!("verify failed: {e:?}"))?;
            let segments = engine.store().check_archive().map_err(|e| format!("verify failed: {e}"))?;
            let rows = engine.store().check_rows().map_err(|e| format!("verify failed: {e}"))?;
            println!(
                "verified {} ({segments} archived segments checked whole, {rows} receipt, input, output and access rows checked)",
                config.store.path.display()
            );
            Ok(())
        }
        "backup" => {
            let [dest] = args.positional.as_slice() else {
                return Err("backup needs one destination".into());
            };
            SqliteStore::backup(&config.store.path, std::path::Path::new(dest))
                .map_err(|e| format!("backup failed: {e:?}"))?;
            // The copy must open and pass verify (store-sqlite.md SQ-5).
            let copy = Config {
                store: entelia_server::config::StoreConfig { path: dest.into(), ..config.store },
                ..config
            };
            let verified = serve::open_engine(&copy, Waiters::default()).and_then(|engine: ServerEngine| {
                engine.verify().map_err(|e| format!("{e:?}"))?;
                engine.store().check_archive().map_err(|e| e.0)?;
                engine.store().check_rows().map(drop).map_err(|e| e.0)
            });
            if let Err(e) = verified {
                remove_store(Path::new(dest));
                return Err(format!("the backup does not verify (removed): {e}"));
            }
            println!("backed up to {dest} (verified)");
            Ok(())
        }
        "forget" => {
            // D13 forget as a horizon (engine.md §3.7): irreversible; take a backup first.
            // The generation says which history is meant: after a restore the same index is another.
            let [before, generation] = args.positional.as_slice() else {
                return Err("forget needs a journal index and the generation it belongs to".into());
            };
            let before: u64 = before.parse().map_err(|_| format!("not a journal index: {before}"))?;
            let generation: u64 =
                generation.parse().map_err(|_| format!("not a generation: {generation}"))?;
            let engine: ServerEngine = serve::open_engine(&config, Waiters::default())?;
            let r = engine.forget(before, generation).map_err(|e| format!("forget failed: {e:?}"))?;
            println!(
                "horizon {} (journal length {}, generation {})",
                r.horizon, r.journal_length, r.generation
            );
            // The forget is done whatever becomes of the files: a later collection removes them.
            match engine.store().collect_archive() {
                Ok(files) => println!("{files} archived segment files removed"),
                Err(e) => eprintln!("archived segment files not removed yet: {e}"),
            }
            Ok(())
        }
        "credentials" => credentials(&config, &args.positional),
        other => Err(format!("unknown command {other}")),
    }
}

/// What a failed change of the credentials says: whether it happened, and what to do. A server that
/// writes without a pause can keep this process from the store's write lock (store-sqlite.md §3.2).
fn not_done(what: &str, error: &entelia_engine::engine::EngineError) -> String {
    use entelia_engine::engine::EngineError as E;
    match error {
        E::StoreUnavailable(why) => format!(
            "{what} failed: nothing was changed: the store is busy or unavailable ({why}); repeat the \
             command, or use the admin API of the server that serves the store"
        ),
        E::OutcomeUnknown(why) => format!(
            "{what}: it is unknown whether it took effect ({why}); repeat the command, or look at \
             `credentials list`"
        ),
        _ => format!("{what} failed: {error:?}"),
    }
}

/// The store's Worker credentials (engine.md §18), on the store directly; servers on the same store
/// see the change at their next request. `disable-all` is the recovery step after the store was
/// replaced by a backup: run it before serving, then add fresh credentials.
fn credentials(config: &Config, positional: &[String]) -> Result<(), String> {
    let engine: ServerEngine = serve::open_engine(config, Waiters::default())?;
    let show = |c: &entelia_engine::engine::Credential| {
        let state = match c.disabled {
            Some(at) => format!("disabled at {at}"),
            None => "enabled".into(),
        };
        let classes = c.classes.as_ref().map_or("every class".into(), |c| c.join(","));
        println!("{}\t{state}\t{classes}\t{} rights", c.name, c.rights.len());
    };
    match positional {
        [list] if list == "list" => {
            for c in engine.credentials().map_err(|e| format!("{e:?}"))? {
                show(&c);
            }
            Ok(())
        }
        [add, name, digest, classes @ ..] if add == "add" => {
            let digest = entelia_server::http::parse_digest(digest).map_err(|e| e.message)?;
            let classes = (!classes.is_empty()).then_some(classes);
            if classes.is_some() && config.acquire.classifier == "none" {
                return Err("classes need a classifier; acquire.classifier is \"none\"".into());
            }
            let added = engine.add_credential(name, &digest, classes).map_err(|e| not_done("add", &e))?;
            println!("{}", if added.created { "added" } else { "already there, unchanged" });
            show(&added.credential);
            Ok(())
        }
        [disable, name] if disable == "disable" => {
            let done = engine.disable_credential(name).map_err(|e| not_done("disable", &e))?;
            println!("disabled; {} rights revoked", done.revoked.len());
            show(&done.credential);
            Ok(())
        }
        [all] if all == "disable-all" => {
            let done = engine.disable_all_credentials().map_err(|e| not_done("disable-all", &e))?;
            println!("{} credentials disabled, {} rights revoked", done.disabled.len(), done.revoked.len());
            Ok(())
        }
        _ => {
            Err("credentials: list | add <name> <token_sha256> [<class>…] | disable <name> | disable-all"
                .into())
        }
    }
}

/// Removes a store file, SQLite's companion files and its archive.
fn remove_store(path: &Path) {
    for suffix in ["", "-wal", "-shm", "-journal", ".archive-lock"] {
        let mut name = path.as_os_str().to_owned();
        name.push(suffix);
        let _ = std::fs::remove_file(PathBuf::from(name));
    }
    let mut archive = path.as_os_str().to_owned();
    archive.push(".archive");
    let _ = std::fs::remove_dir_all(PathBuf::from(archive));
}

fn main() -> ExitCode {
    let args = match parse_args() {
        Ok(args) => args,
        Err(message) => {
            if !message.is_empty() {
                eprintln!("{message}");
            }
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    match run(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("entelia-server: {message}");
            ExitCode::FAILURE
        }
    }
}
