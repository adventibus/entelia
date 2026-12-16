//! The configuration file (`architecture.md` §6): one TOML file, validated at start. Unknown keys
//! and unsupported values are errors; every key has a default, so an empty file (or none) gives a
//! complete server. Relative paths are relative to the working directory.

use std::path::PathBuf;

use serde::Deserialize;

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, default)]
pub struct Config {
    pub store: StoreConfig,
    pub server: ServerConfig,
    pub lease: LeaseConfig,
    pub scheduler: SchedulerConfig,
    pub acquire: AcquireConfig,
    pub checkpoint: CheckpointConfig,
    pub archive: ArchiveConfig,
    pub log: LogConfig,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, default)]
pub struct StoreConfig {
    /// Milestone 1: only `"sqlite"`.
    pub backend: String,
    pub path: PathBuf,
}

impl Default for StoreConfig {
    fn default() -> Self {
        Self { backend: "sqlite".into(), path: "./state.db".into() }
    }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, default)]
pub struct ServerConfig {
    pub listen: String,
    pub max_request_bytes: u64,
    /// The unrestricted Worker token: every Worker name and class, under no credential of the
    /// store, so no disable stops it (engine.md §18). Created with a random token if it does not
    /// exist. Read only with `unrestricted_worker_token`.
    pub worker_token_file: PathBuf,
    /// Whether the `worker_token_file` token is accepted. `false`: only the store's credentials
    /// act on the Engine API, so disabling them all stops every commit (api.md §2.1).
    pub unrestricted_worker_token: bool,
    /// Created with a random token if it does not exist.
    pub admin_token_file: PathBuf,
    /// One file per alias, named after it, holding that alias's token; read at each request.
    pub external_token_dir: PathBuf,
    /// Optional: a credential accepted only on the exposure operations (`/v1/admin/exposure`);
    /// it cannot revoke, restore or inspect. Created with a random token if set and missing.
    pub exposure_token_file: Option<PathBuf>,
    /// Optional: initial Worker credentials (api.md §2.1), a JSON file
    /// `{"credentials": [{"name", "token_file", "classes"?}]}`, added to the store's credentials at
    /// start as `POST /v1/admin/worker-credentials` adds them: one already there alike is kept as
    /// it is (disabled stays disabled); a name or token used otherwise refuses the start. Each
    /// credential acquires only executors of its `classes` (all, if absent) and acts only as
    /// Workers named `name` or `name/…`.
    pub worker_credentials_file: Option<PathBuf>,
}

impl Default for ServerConfig {
    fn default() -> Self {
        Self {
            listen: "127.0.0.1:7400".into(),
            max_request_bytes: 16 * 1024 * 1024,
            worker_token_file: "./worker.token".into(),
            unrestricted_worker_token: true,
            admin_token_file: "./admin.token".into(),
            external_token_dir: "./aliases".into(),
            exposure_token_file: None,
            worker_credentials_file: None,
        }
    }
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum UnleasedOnStart {
    Revoke,
    Keep,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, default)]
pub struct LeaseConfig {
    pub min_ms: u64,
    pub max_ms: u64,
    pub reaper_interval_ms: u64,
    pub allow_unleased: bool,
    pub unleased_on_start: UnleasedOnStart,
}

impl Default for LeaseConfig {
    fn default() -> Self {
        Self {
            min_ms: 1_000,
            max_ms: 600_000,
            reaper_interval_ms: 1_000,
            allow_unleased: false,
            unleased_on_start: UnleasedOnStart::Revoke,
        }
    }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, default)]
pub struct SchedulerConfig {
    /// `"fair"`, or `"random"`: a test policy (`scheduler.md` §3), for checking that results do not
    /// depend on the policy; it gives no fairness.
    pub policy: String,
    /// The seed of `random`; ignored by `fair`.
    pub seed: u64,
    pub idle_offer_interval_ms: u64,
    pub max_retry_delay_ms: u64,
}

impl Default for SchedulerConfig {
    fn default() -> Self {
        Self { policy: "fair".into(), seed: 0, idle_offer_interval_ms: 60_000, max_retry_delay_ms: 300_000 }
    }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, default)]
pub struct AcquireConfig {
    pub max_wait_ms: u64,
    /// Long-poll waiters re-check even without a notice (engine.md §15).
    pub recheck_ms: u64,
    /// How executors' offer classes are derived for `types` (engine.md §7.1): `"typed-state"`
    /// (the SDK's `{"type": τ, "state": s}`) or `"none"`.
    pub classifier: String,
}

impl Default for AcquireConfig {
    fn default() -> Self {
        Self { max_wait_ms: 30_000, recheck_ms: 1_000, classifier: "typed-state".into() }
    }
}

/// Archival of the journal's oldest records into segment files (`store-sqlite.md` §4.3): every
/// `interval_ms`, the records at or below the latest checkpoint go to segments of at most
/// `segment_records`. `0`: off.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, default)]
pub struct ArchiveConfig {
    pub segment_records: u64,
    pub interval_ms: u64,
}

impl Default for ArchiveConfig {
    fn default() -> Self {
        Self { segment_records: 0, interval_ms: 600_000 }
    }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, default)]
pub struct CheckpointConfig {
    /// `0`: none.
    pub interval_records: u64,
}

impl Default for CheckpointConfig {
    fn default() -> Self {
        Self { interval_records: entelia_engine::engine::EngineConfig::DEFAULT_CHECKPOINT_INTERVAL_RECORDS }
    }
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum LogFormat {
    Json,
    Text,
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum LogLevel {
    Error,
    Warn,
    Info,
    Debug,
    Trace,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields, default)]
pub struct LogConfig {
    pub level: LogLevel,
    pub format: LogFormat,
}

impl Default for LogConfig {
    fn default() -> Self {
        Self { level: LogLevel::Info, format: LogFormat::Json }
    }
}

/// The API's bounds (`api.md` §2.1): the configuration may narrow them, never widen them.
const LEASE_BOUNDS: (u64, u64) = (1_000, 600_000);
const MAX_WAIT_MS: u64 = 30_000;
const MAX_REQUEST_BYTES: u64 = 16 * 1024 * 1024;

impl Config {
    /// Parses and validates a configuration file's text.
    pub fn parse(text: &str) -> Result<Config, String> {
        let config: Config = toml::from_str(text).map_err(|e| e.to_string())?;
        config.validate()?;
        Ok(config)
    }

    pub fn validate(&self) -> Result<(), String> {
        let fail = |message: String| Err(message);
        if self.store.backend != "sqlite" {
            return fail(format!(
                "store.backend: unsupported value {:?} (supported: \"sqlite\")",
                self.store.backend
            ));
        }
        if !matches!(self.scheduler.policy.as_str(), "fair" | "random") {
            return fail(format!(
                "scheduler.policy: unsupported value {:?} (supported: \"fair\", \"random\")",
                self.scheduler.policy
            ));
        }
        let lease = &self.lease;
        if !(LEASE_BOUNDS.0 <= lease.min_ms && lease.min_ms <= lease.max_ms && lease.max_ms <= LEASE_BOUNDS.1)
        {
            return fail(format!(
                "lease: need {} <= min_ms ({}) <= max_ms ({}) <= {}",
                LEASE_BOUNDS.0, lease.min_ms, lease.max_ms, LEASE_BOUNDS.1
            ));
        }
        if self.archive.segment_records > 0 && self.archive.interval_ms == 0 {
            return fail("archive.interval_ms: must be at least 1".into());
        }
        if lease.reaper_interval_ms == 0 {
            return fail("lease.reaper_interval_ms: must be at least 1".into());
        }
        if self.acquire.max_wait_ms > MAX_WAIT_MS {
            return fail(format!("acquire.max_wait_ms: at most {MAX_WAIT_MS}"));
        }
        if self.acquire.recheck_ms == 0 {
            return fail("acquire.recheck_ms: must be at least 1".into());
        }
        if crate::classify::named(&self.acquire.classifier).is_none() {
            return fail("acquire.classifier: \"typed-state\" or \"none\"".into());
        }
        if !(1..=MAX_REQUEST_BYTES).contains(&self.server.max_request_bytes) {
            return fail(format!("server.max_request_bytes: 1 to {MAX_REQUEST_BYTES}"));
        }
        if self.scheduler.idle_offer_interval_ms == 0 {
            // 0 would offer idle exposed executors on every acquire (scheduler.md §3).
            return fail("scheduler.idle_offer_interval_ms: must be at least 1".into());
        }
        if self.server.listen.parse::<std::net::SocketAddr>().is_err() {
            return fail(format!("server.listen: not an address and port: {:?}", self.server.listen));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_empty_file_gives_the_defaults() {
        assert_eq!(Config::parse("").unwrap(), Config::default());
        assert_eq!(Config::default().checkpoint.interval_records, 10_000);
    }

    #[test]
    fn the_documented_file_parses() {
        let text = r#"
[store]
backend = "sqlite"
path = "./state.db"

[server]
listen = "127.0.0.1:7400"
max_request_bytes = 16777216
worker_token_file = "./worker.token"
unrestricted_worker_token = true
admin_token_file = "./admin.token"
external_token_dir = "./aliases"

[lease]
min_ms = 1000
max_ms = 600000
reaper_interval_ms = 1000
allow_unleased = false
unleased_on_start = "revoke"

[scheduler]
policy = "fair"
idle_offer_interval_ms = 60000
max_retry_delay_ms = 300000

[acquire]
max_wait_ms = 30000
recheck_ms = 1000
classifier = "typed-state"

[checkpoint]
interval_records = 10000

[archive]
segment_records = 0
interval_ms = 600000

[log]
level = "info"
format = "json"
"#;
        assert_eq!(Config::parse(text).unwrap(), Config::default());
    }

    #[test]
    fn the_test_policy_random_is_configured_with_its_seed() {
        let config = Config::parse("[scheduler]\npolicy = \"random\"\nseed = 42").unwrap();
        assert_eq!((config.scheduler.policy.as_str(), config.scheduler.seed), ("random", 42));
        assert_eq!(
            crate::serve::scheduler(&config),
            crate::serve::Policy::Random(entelia_engine::scheduler::Random { seed: 42 })
        );
        let fair = Config::parse("[scheduler]\nseed = 42").unwrap();
        assert!(matches!(crate::serve::scheduler(&fair), crate::serve::Policy::Fair(_)));
    }

    #[test]
    fn unknown_keys_and_unsupported_values_are_errors() {
        for text in [
            "[store]\nbackend = \"postgres\"",
            "[scheduler]\npolicy = \"adversarial\"",
            "[lease]\nmin_ms = 10",
            "[lease]\nmax_ms = 700000",
            "[lease]\nmin_ms = 5000\nmax_ms = 2000",
            "[lease]\nunleased_on_start = \"forget\"",
            "[acquire]\nmax_wait_ms = 60000",
            "[acquire]\nrecheck_ms = 0",
            "[server]\nmax_request_bytes = 16777217",
            "[scheduler]\nidle_offer_interval_ms = 0",
            "[server]\nlisten = \"nowhere\"",
            "[server]\nport = 1",
            "[log]\nlevel = \"loud\"",
            "[extra]\n",
        ] {
            assert!(Config::parse(text).is_err(), "{text}");
        }
    }
}
