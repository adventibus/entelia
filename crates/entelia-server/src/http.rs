//! The HTTP adapter (`api.md`, `api/openapi.yaml`): each request is one Engine call or a read of
//! physical metadata (`architecture.md` §2.3), run on the blocking pool. This module adds no
//! semantics: it parses, authenticates, applies the configured limits, and maps results and
//! errors to the API's forms.

use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use axum::extract::{FromRequest, FromRequestParts, Path, Query, Request, State};
use axum::http::request::Parts;
use axum::http::{HeaderMap, StatusCode, header};
use axum::middleware::{Next, from_fn_with_state};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, post, put};
use axum::{Extension, Json, Router};
use entelia_engine::clock::SystemClock;
use entelia_engine::engine::{
    AcquireRequest, Activation, CommitRequest, Engine, EngineError, HeartbeatRequest, InputStatus, Outcome,
    OutputRequest, ReleaseRequest,
};
use entelia_engine::{Cre, Identity};
use entelia_store_sqlite::SqliteStore;
use serde::Deserialize;
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use tokio::sync::Notify;

use crate::config::Config;
use crate::serve::Policy;
use crate::waiters::Waiters;
use crate::wire;

pub type ServerEngine = Engine<SqliteStore, SystemClock, Waiters, Policy>;

/// What every handler shares.
pub struct App {
    pub engine: Arc<ServerEngine>,
    pub config: Config,
    pub waiters: Waiters,
    /// The unrestricted Worker token (api.md §2.1), for every class and Worker name, if configured
    /// (`server.unrestricted_worker_token`). The other Worker credentials are in the store.
    pub worker_token: Option<String>,
    /// Credentials found by token digest: their names and classes never change, and a disabled
    /// one stays disabled, so both are kept; whether one is enabled is checked again in the
    /// transaction of every request (engine.md §18).
    pub credential_cache: Mutex<HashMap<Vec<u8>, (WorkerCredential, bool)>>,
    pub admin_token: String,
    /// Accepted on the exposure operations only (api.md §4).
    pub exposure_token: Option<String>,
    pub external_token_dir: PathBuf,
    /// Set when the Engine reported `Corrupt` (store.md §3): every later request is refused, and
    /// `stopping` tells the server to shut down.
    pub stopped: AtomicBool,
    pub stopping: Notify,
    /// Set at a shutdown signal: waiting acquires answer `204` at once, so the shutdown does not
    /// wait for them.
    pub draining: AtomicBool,
}

/// A Worker credential (api.md §2.1). `name: None` and `classes: None` is the unrestricted token.
#[derive(Clone, Debug)]
pub struct WorkerCredential {
    pub name: Option<String>,
    pub classes: Option<Vec<String>>,
}

/// The SHA-256 digest of a token.
pub fn sha256(token: &str) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    Sha256::digest(token.as_bytes()).to_vec()
}

/// Lower-case hex.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// 64 hex digits (either case) as 32 bytes.
pub fn parse_digest(text: &str) -> Result<Vec<u8>> {
    let bad = || ApiError::malformed("token_sha256: 64 hex digits, the SHA-256 digest of the token");
    if text.len() != 64 || !text.is_ascii() {
        return Err(bad());
    }
    (0..32).map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).map_err(|_| bad())).collect()
}

impl WorkerCredential {
    /// Whether this credential may act as the Worker named `worker`: its name, or `name/…`.
    fn names(&self, worker: &str) -> bool {
        match &self.name {
            None => true,
            Some(n) => worker == n || worker.strip_prefix(n.as_str()).is_some_and(|r| r.starts_with('/')),
        }
    }

    /// The Worker name of a request, checked against the credential.
    fn worker(&self, text: &str) -> Result<String> {
        let w = worker(text)?;
        if self.names(&w) {
            Ok(w)
        } else {
            Err(ApiError::new(
                StatusCode::FORBIDDEN,
                "forbidden",
                "this credential does not act as that Worker",
            ))
        }
    }

    /// The classes an offer may list: the request's `types` within the credential's scope.
    /// `Some(vec![])`: nothing may be offered.
    fn offer_classes(&self, types: Option<Vec<String>>) -> Option<Vec<String>> {
        match (types, &self.classes) {
            (t, None) => t,
            (None, Some(a)) => Some(a.clone()),
            (Some(t), Some(a)) => Some(t.into_iter().filter(|c| a.contains(c)).collect()),
        }
    }
}

impl App {
    /// Runs one Engine call on the blocking pool. `Corrupt` stops the server.
    pub async fn call<T: Send + 'static>(
        self: &Arc<Self>,
        f: impl FnOnce(&ServerEngine) -> std::result::Result<T, EngineError> + Send + 'static,
    ) -> std::result::Result<T, ApiError> {
        if self.stopped.load(Ordering::SeqCst) {
            return Err(ApiError::new(
                StatusCode::SERVICE_UNAVAILABLE,
                "store_unavailable",
                "the server is stopping",
            ));
        }
        let engine = Arc::clone(&self.engine);
        let result = tokio::task::spawn_blocking(move || f(&engine))
            .await
            .map_err(|e| ApiError::new(StatusCode::SERVICE_UNAVAILABLE, "outcome_unknown", e.to_string()))?;
        result.map_err(|e| {
            if let EngineError::Corrupt(message) | EngineError::VerifyFailed(message) = &e {
                tracing::error!(%message, "the store is corrupt or the Engine failed a check; stopping");
                self.stop();
            }
            ApiError::from(e)
        })
    }

    pub fn stop(&self) {
        self.stopped.store(true, Ordering::SeqCst);
        // One waiter (`serve`); a permit is kept if it is not waiting yet.
        self.stopping.notify_one();
        self.waiters.offers().notify_waiters();
    }

    /// Ends every waiting acquire (`204`); new acquires do not wait.
    pub fn drain(&self) {
        self.draining.store(true, Ordering::SeqCst);
        self.waiters.offers().notify_waiters();
    }
}

// ---- errors ------------------------------------------------------------------------------------

/// An error response: status and `{"error", "message", ...details}` (`api.md` §2.1).
#[derive(Debug)]
pub struct ApiError {
    pub status: StatusCode,
    pub code: &'static str,
    pub message: String,
    pub details: Option<Value>,
}

impl ApiError {
    pub fn new(status: StatusCode, code: &'static str, message: impl Into<String>) -> Self {
        Self { status, code, message: message.into(), details: None }
    }

    pub fn malformed(message: impl Into<String>) -> Self {
        Self::new(StatusCode::BAD_REQUEST, "malformed", message)
    }

    fn unauthorized() -> Self {
        Self::new(StatusCode::UNAUTHORIZED, "unauthorized", "missing or wrong bearer token")
    }
}

impl From<EngineError> for ApiError {
    fn from(e: EngineError) -> Self {
        use StatusCode as S;
        let message = format!("{e:?}");
        let status = match &e {
            EngineError::NotLive | EngineError::UnknownAlias | EngineError::UnknownInput => S::NOT_FOUND,
            EngineError::RightHeld
            | EngineError::NotExecutable
            | EngineError::StaleRight
            | EngineError::GenerationChanged { .. }
            | EngineError::AliasInUse => S::CONFLICT,
            EngineError::IllegalStep(_)
            | EngineError::LimitExceeded(_)
            | EngineError::BadPrefix
            | EngineError::BeyondRetention { .. } => S::UNPROCESSABLE_ENTITY,
            EngineError::RealizationFailed { .. } => S::INTERNAL_SERVER_ERROR,
            EngineError::RightsExhausted
            | EngineError::StoreUnavailable(_)
            | EngineError::OutcomeUnknown(_) => S::SERVICE_UNAVAILABLE,
            EngineError::InvalidInitialConfig(_) => S::BAD_REQUEST,
            EngineError::CredentialDisabled { .. }
            | EngineError::OtherCredential
            | EngineError::OutOfScope => S::FORBIDDEN,
            EngineError::CredentialExists => S::CONFLICT,
            EngineError::UnknownCredential => S::NOT_FOUND,
            EngineError::InvalidCredential(message) => return ApiError::malformed(message.clone()),
            // The Engine stops (store.md §3): whether the request took effect is unknown to the
            // caller.
            EngineError::Corrupt(_) | EngineError::VerifyFailed(_) => {
                // The details are in the server's log, not for clients.
                let message = "the server stopped on an internal failure; the outcome is unknown";
                return ApiError::new(S::SERVICE_UNAVAILABLE, "outcome_unknown", message);
            }
        };
        let mut error = ApiError::new(status, e.code(), message);
        match &e {
            EngineError::IllegalStep(illegal) => {
                error.details = Some(json!({"index": illegal.index, "premise": illegal.premise.code()}));
            }
            EngineError::LimitExceeded(limit) => {
                error.details = Some(json!({"index": limit.index, "limit": limit.limit.code()}));
            }
            EngineError::GenerationChanged { generation } => {
                error.details = Some(json!({"generation": generation}));
            }
            EngineError::BeyondRetention { horizon } => {
                error.details = Some(json!({"horizon": horizon}));
            }
            EngineError::CredentialDisabled { credential } => {
                error.message = format!("the Worker credential {credential:?} is disabled");
                error.details = Some(json!({"credential": credential, "reason": "disabled"}));
            }
            EngineError::OtherCredential => {
                error.message = "the right was acquired under another Worker credential".into();
                error.details = Some(json!({"reason": "other_credential"}));
            }
            EngineError::OutOfScope => {
                error.message = "an executor outside this credential's classes".into();
                error.details = Some(json!({"reason": "out_of_scope"}));
            }
            _ => {}
        }
        error
    }
}

impl IntoResponse for ApiError {
    fn into_response(self) -> Response {
        let mut body = json!({"error": self.code, "message": self.message});
        if let Some(Value::Object(details)) = self.details {
            body.as_object_mut().unwrap().extend(details);
        }
        (self.status, Json(body)).into_response()
    }
}

type Result<T> = std::result::Result<T, ApiError>;

// ---- extractors: every rejection is an API error -------------------------------------------------

/// A JSON body within `server.max_request_bytes` (`413 too_large`), with no unknown field
/// (`400 malformed`).
pub struct Body<T>(pub T);

impl<T: DeserializeOwned> FromRequest<Arc<App>> for Body<T> {
    type Rejection = ApiError;

    async fn from_request(req: Request, app: &Arc<App>) -> Result<Self> {
        let limit = usize::try_from(app.config.server.max_request_bytes).unwrap_or(usize::MAX);
        let bytes = axum::body::to_bytes(req.into_body(), limit).await.map_err(|e| {
            let mut source: Option<&(dyn std::error::Error + 'static)> = Some(&e);
            while let Some(error) = source {
                if error.is::<http_body_util::LengthLimitError>() {
                    let message = format!("the body exceeds {limit} bytes");
                    return ApiError::new(StatusCode::PAYLOAD_TOO_LARGE, "too_large", message);
                }
                source = error.source();
            }
            ApiError::malformed(format!("the body could not be read: {e}"))
        })?;
        serde_json::from_slice(&bytes).map(Body).map_err(|e| ApiError::malformed(e.to_string()))
    }
}

/// Query parameters; a malformed query is `400 malformed`.
pub struct Q<T>(pub T);

impl<T: DeserializeOwned + Send, S: Send + Sync> FromRequestParts<S> for Q<T> {
    type Rejection = ApiError;

    async fn from_request_parts(parts: &mut Parts, state: &S) -> Result<Self> {
        Query::<T>::from_request_parts(parts, state)
            .await
            .map(|Query(t)| Q(t))
            .map_err(|e| ApiError::malformed(e.body_text()))
    }
}

/// Path parameters; a malformed one is `400 malformed`.
pub struct P<T>(pub T);

impl<T: DeserializeOwned + Send, S: Send + Sync> FromRequestParts<S> for P<T> {
    type Rejection = ApiError;

    async fn from_request_parts(parts: &mut Parts, state: &S) -> Result<Self> {
        Path::<T>::from_request_parts(parts, state)
            .await
            .map(|Path(t)| P(t))
            .map_err(|e| ApiError::malformed(e.body_text()))
    }
}

// ---- authentication (architecture.md §3.11) ------------------------------------------------------

fn bearer(headers: &HeaderMap) -> Option<&str> {
    // The scheme is case-insensitive (RFC 7235 §2.1).
    let value = headers.get(header::AUTHORIZATION)?.to_str().ok()?;
    let (scheme, token) = value.split_once(' ')?;
    scheme.eq_ignore_ascii_case("bearer").then_some(token.trim_start())
}

/// Compares without an early exit on the first differing byte.
fn same_token(given: &str, expected: &str) -> bool {
    given.len() == expected.len()
        && given.bytes().zip(expected.bytes()).fold(0, |acc, (a, b)| acc | (a ^ b)) == 0
}

fn require(headers: &HeaderMap, expected: &str) -> Result<()> {
    match bearer(headers) {
        Some(given) if !expected.is_empty() && same_token(given, expected) => Ok(()),
        _ => Err(ApiError::unauthorized()),
    }
}

/// The worker plane's credential, checked before the request is read any further: the
/// unrestricted token, or a credential of the store found by its token's digest. A disabled one is
/// `403 forbidden`; an enabled one is checked again in the request's transaction (engine.md §18).
/// The handler gets it to check the Worker name and the classes (api.md §2.1).
async fn worker_auth(State(app): State<Arc<App>>, mut request: Request, next: Next) -> Response {
    let Some(given) = bearer(request.headers()).map(str::to_string) else {
        return ApiError::unauthorized().into_response();
    };
    if app.worker_token.as_deref().is_some_and(|t| !t.is_empty() && same_token(&given, t)) {
        request.extensions_mut().insert(Arc::new(WorkerCredential { name: None, classes: None }));
        return next.run(request).await;
    }
    let digest = sha256(&given);
    let cached = app.credential_cache.lock().expect("the cache lock").get(&digest).cloned();
    let found = match cached {
        Some(found) => Some(found),
        None => {
            let lookup = digest.clone();
            match app.call(move |e| e.credential_for_token(&lookup)).await {
                Ok(Some(row)) => {
                    let found = (
                        WorkerCredential { name: Some(row.name), classes: row.classes },
                        row.disabled.is_some(),
                    );
                    app.credential_cache.lock().expect("the cache lock").insert(digest, found.clone());
                    Some(found)
                }
                Ok(None) => None,
                Err(e) => return e.into_response(),
            }
        }
    };
    match found {
        Some((c, false)) => {
            request.extensions_mut().insert(Arc::new(c));
            next.run(request).await
        }
        Some((c, true)) => {
            ApiError::from(EngineError::CredentialDisabled { credential: c.name.unwrap_or_default() })
                .into_response()
        }
        None => ApiError::unauthorized().into_response(),
    }
}

/// The admin plane's token, checked before the request is read any further.
async fn admin_auth(State(app): State<Arc<App>>, request: Request, next: Next) -> Response {
    match require(request.headers(), &app.admin_token) {
        Ok(()) => next.run(request).await,
        Err(e) => e.into_response(),
    }
}

/// The exposure credential's one operation (api.md §4), when an exposure token is configured.
async fn exposure_auth(State(app): State<Arc<App>>, request: Request, next: Next) -> Response {
    match app.exposure_token.as_deref().map(|t| require(request.headers(), t)) {
        Some(Ok(())) => next.run(request).await,
        Some(Err(e)) => e.into_response(),
        None => ApiError::unauthorized().into_response(),
    }
}

/// An alias's token is the content of `<external_token_dir>/<alias>`, read at each request so that
/// aliases are granted and withdrawn while serving; a missing or empty file grants nothing. The
/// alias is checked against the API's pattern first, so it never names another path.
async fn alias_auth(
    State(app): State<Arc<App>>,
    P(params): P<std::collections::HashMap<String, String>>,
    request: Request,
    next: Next,
) -> Response {
    let given = bearer(request.headers()).map(str::to_string);
    let check = async {
        let alias = params.get("alias").ok_or_else(|| ApiError::malformed("no alias"))?;
        check_alias(alias)?;
        let expected = tokio::fs::read_to_string(app.external_token_dir.join(alias))
            .await
            .map_err(|_| ApiError::unauthorized())?;
        let expected = expected.trim();
        match given {
            Some(given) if !expected.is_empty() && same_token(&given, expected) => Ok(()),
            _ => Err(ApiError::unauthorized()),
        }
    };
    match check.await {
        Ok(()) => next.run(request).await,
        Err(e) => e.into_response(),
    }
}

/// `^[a-z0-9][a-z0-9._-]{0,63}$` (`api/openapi.yaml`).
fn check_alias(alias: &str) -> Result<()> {
    let ok = !alias.is_empty()
        && alias.len() <= 64
        && alias.bytes().enumerate().all(|(i, b)| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || (i > 0 && matches!(b, b'.' | b'_' | b'-'))
        });
    if ok {
        Ok(())
    } else {
        Err(ApiError::malformed(format!("alias {alias:?} does not match ^[a-z0-9][a-z0-9._-]{{0,63}}$")))
    }
}

// ---- common parsing ------------------------------------------------------------------------------

fn executor(text: &str) -> Result<Cre> {
    wire::parse_identity(text).map_err(ApiError::malformed)
}

fn worker(text: &str) -> Result<String> {
    let chars = text.chars().count();
    if (1..=128).contains(&chars) {
        Ok(text.to_string())
    } else {
        Err(ApiError::malformed("worker: 1 to 128 characters"))
    }
}

fn lease(app: &App, lease_ms: u64) -> Result<u64> {
    let (min, max) = (app.config.lease.min_ms, app.config.lease.max_ms);
    if (min..=max).contains(&lease_ms) {
        Ok(lease_ms)
    } else {
        Err(ApiError::malformed(format!("lease_ms: between {min} and {max}")))
    }
}

fn activation(a: &Activation) -> Value {
    let mut value = json!({
        "executor": wire::identity(&a.executor),
        "right": a.x,
        "n": a.n,
        "view": wire::view(&a.view),
        "observed_at": a.observed_at,
    });
    if let Some(expires) = a.lease_expires {
        value["lease_expires_ms"] = json!(expires);
    }
    value
}

fn right_ref(cre: &Identity, x: u64) -> Value {
    json!({"executor": wire::identity(cre), "right": x})
}

// ---- router --------------------------------------------------------------------------------------

pub fn router(app: Arc<App>) -> Router {
    let engine = Router::new()
        .route("/v1/engine/acquire", post(acquire))
        .route("/v1/engine/commit", post(commit))
        .route("/v1/engine/release", post(release))
        .route("/v1/engine/heartbeat", post(heartbeat))
        .route("/v1/engine/rights", get(worker_rights))
        .route("/v1/engine/commits/{right}/{n}", get(commit_outcome))
        .route("/v1/engine/inputs", get(pending_inputs))
        .route("/v1/engine/outputs", post(post_output))
        .route_layer(from_fn_with_state(Arc::clone(&app), worker_auth));
    let external = Router::new()
        .route("/v1/external/{alias}/inputs", post(submit_input))
        .route("/v1/external/{alias}/inputs/{id}", get(input_status))
        .route("/v1/external/{alias}/outputs", get(read_outputs))
        .route("/v1/external/{alias}/outputs/ack", post(ack_outputs))
        .route("/v1/external/{alias}/data", get(read_data))
        .route_layer(from_fn_with_state(Arc::clone(&app), alias_auth));
    let admin = Router::new()
        .route("/v1/admin/revoke", post(revoke))
        .route("/v1/admin/restore", post(restore))
        .route("/v1/admin/forget", post(forget))
        .route("/v1/admin/executable", get(list_executable))
        .route("/v1/admin/journal", get(read_journal))
        .route("/v1/admin/executors", get(list_executors))
        .route("/v1/admin/channels", get(list_channels))
        .route("/v1/admin/rights", get(list_rights))
        .route("/v1/admin/snapshot", get(snapshot))
        .route("/v1/admin/exposure", get(list_exposure))
        .route("/v1/admin/exposure/{alias}", put(set_exposure).delete(delete_exposure))
        .route("/v1/admin/worker-credentials", get(list_credentials).post(add_credential))
        .route("/v1/admin/worker-credentials/disable-all", post(disable_all_credentials))
        .route("/v1/admin/worker-credentials/{name}/disable", post(disable_credential))
        .route_layer(from_fn_with_state(Arc::clone(&app), admin_auth));
    let exposure = Router::new()
        .route("/v1/exposure/{alias}", put(claim_exposure))
        .route_layer(from_fn_with_state(Arc::clone(&app), exposure_auth));
    Router::new()
        .merge(engine)
        .merge(exposure)
        .merge(external)
        .merge(admin)
        .fallback(|| async { ApiError::new(StatusCode::NOT_FOUND, "malformed", "no such operation") })
        .with_state(app)
}

// ---- Engine API (api.md §3) ----------------------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AcquireBody {
    worker: String,
    executor: Option<String>,
    lease_ms: Option<u64>,
    wait_ms: Option<u64>,
    /// Offer only executors of these program types (§3.1; engine.md §7.1).
    types: Option<Vec<String>>,
}

/// At most this many program types in one acquire, each at most this many bytes.
const MAX_TYPES: usize = 64;
const MAX_TYPE_BYTES: usize = 256;

/// §3.1. Without `executor`, a long-poll: the offer is retried when a notice arrives and at least
/// every `acquire.recheck_ms`, until `wait_ms` has passed (engine.md §15).
async fn acquire(
    State(app): State<Arc<App>>,
    Extension(cred): Extension<Arc<WorkerCredential>>,
    Body(b): Body<AcquireBody>,
) -> Result<Response> {
    let lease_ms = match b.lease_ms {
        Some(ms) => Some(lease(&app, ms)?),
        None if app.config.lease.allow_unleased => None,
        None => return Err(ApiError::malformed("lease_ms is required (unleased rights are not allowed)")),
    };
    let wait_ms = b.wait_ms.unwrap_or(0);
    if wait_ms > app.config.acquire.max_wait_ms {
        return Err(ApiError::malformed(format!("wait_ms: at most {}", app.config.acquire.max_wait_ms)));
    }
    let request = AcquireRequest {
        worker: cred.worker(&b.worker)?,
        executor: b.executor.as_deref().map(executor).transpose()?,
        lease_ms,
        classes: cred.offer_classes(types(b.types)?),
    };
    if request.classes.as_ref().is_some_and(Vec::is_empty) {
        return Ok(StatusCode::NO_CONTENT.into_response()); // nothing in this credential's scope
    }
    if let (Some(cre), Some(allowed)) = (request.executor, cred.classes.clone()) {
        // A quick refusal for a named acquire outside the scope. Not the authorization: a program may
        // change its data (and class) before the acquire, so the Engine checks the scope again in the
        // acquire's own transaction (`OutOfScope`).
        let class = app.call(move |e| e.offer_class(&cre)).await?;
        if !class.is_some_and(|c| allowed.contains(&c)) {
            return Err(ApiError::new(
                StatusCode::FORBIDDEN,
                "forbidden",
                "an executor outside this credential's classes",
            ));
        }
    }
    let named = request.executor.is_some();
    let deadline = Instant::now() + Duration::from_millis(wait_ms);
    let recheck = Duration::from_millis(app.config.acquire.recheck_ms);
    loop {
        // Registered before the attempt, so a notice sent during it is not missed. A named acquire
        // does not wait, so it does not register (it would take a wake-up meant for a waiter).
        let notified = app.waiters.offers().notified();
        tokio::pin!(notified);
        if !named {
            notified.as_mut().enable();
        }
        let r = request.clone();
        let as_ = cred.name.clone();
        if let Some(a) = app.call(move |e| e.acquire_as(as_.as_deref(), &r)).await? {
            if !named {
                // The wake-up this waiter may have taken could stand for more than one offer.
                app.waiters.offers().notify_one();
            }
            let mut body = activation(&a);
            if let Some(name) = &cred.name {
                body["credential"] = json!(name);
            }
            return Ok(Json(body).into_response());
        }
        let now = Instant::now();
        if named || now >= deadline || app.draining.load(Ordering::SeqCst) {
            return Ok(StatusCode::NO_CONTENT.into_response());
        }
        let _ = tokio::time::timeout((deadline - now).min(recheck), notified).await;
    }
}

/// The `types` of an acquire: none (every executor), or a non-empty list of short texts.
fn types(types: Option<Vec<String>>) -> Result<Option<Vec<String>>> {
    let Some(types) = types else { return Ok(None) };
    if types.is_empty() || types.len() > MAX_TYPES {
        return Err(ApiError::malformed(format!("types: 1 to {MAX_TYPES} program types")));
    }
    if types.iter().any(|t| t.is_empty() || t.len() > MAX_TYPE_BYTES) {
        return Err(ApiError::malformed(format!("types: each 1 to {MAX_TYPE_BYTES} bytes")));
    }
    Ok(Some(types))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CommitBody {
    executor: String,
    worker: String,
    right: u64,
    n: u64,
    steps: Vec<wire::WireStep>,
    #[serde(default)]
    inputs: Vec<u64>,
}

/// §3.2.
async fn commit(
    State(app): State<Arc<App>>,
    Extension(cred): Extension<Arc<WorkerCredential>>,
    Body(b): Body<CommitBody>,
) -> Result<Json<Value>> {
    let request = CommitRequest {
        executor: executor(&b.executor)?,
        worker: cred.worker(&b.worker)?,
        x: b.right,
        n: b.n,
        steps: b
            .steps
            .iter()
            .map(wire::parse_step)
            .collect::<std::result::Result<_, _>>()
            .map_err(ApiError::malformed)?,
        inputs: b.inputs,
    };
    let as_ = cred.name.clone();
    let result = app.call(move |e| e.commit_as(as_.as_deref(), &request)).await?;
    let mut body = json!({
        "record": result.record,
        "generation": result.generation,
        "inputs_ignored": result.inputs_ignored,
    });
    match &result.next {
        Some((n, view)) => {
            body["n"] = json!(n);
            body["view"] = wire::view(view);
        }
        None => body["ended"] = json!(true),
    }
    Ok(Json(body))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReleaseBody {
    executor: String,
    worker: String,
    right: u64,
    retry_after_ms: Option<u64>,
}

/// §3.3.
async fn release(
    State(app): State<Arc<App>>,
    Extension(cred): Extension<Arc<WorkerCredential>>,
    Body(b): Body<ReleaseBody>,
) -> Result<StatusCode> {
    if b.retry_after_ms.is_some_and(|ms| ms > 86_400_000) {
        return Err(ApiError::malformed("retry_after_ms: at most 86400000"));
    }
    let request = ReleaseRequest {
        executor: executor(&b.executor)?,
        worker: cred.worker(&b.worker)?,
        x: b.right,
        retry_after_ms: b.retry_after_ms,
    };
    let as_ = cred.name.clone();
    app.call(move |e| e.release_as(as_.as_deref(), &request)).await?;
    Ok(StatusCode::NO_CONTENT)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RightRefBody {
    executor: String,
    right: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HeartbeatBody {
    worker: String,
    lease_ms: u64,
    rights: Vec<RightRefBody>,
}

/// §3.4.
async fn heartbeat(
    State(app): State<Arc<App>>,
    Extension(cred): Extension<Arc<WorkerCredential>>,
    Body(b): Body<HeartbeatBody>,
) -> Result<Json<Value>> {
    let request = HeartbeatRequest {
        worker: cred.worker(&b.worker)?,
        lease_ms: lease(&app, b.lease_ms)?,
        rights: b.rights.iter().map(|r| Ok((executor(&r.executor)?, r.right))).collect::<Result<_>>()?,
    };
    let as_ = cred.name.clone();
    let result = app.call(move |e| e.heartbeat_as(as_.as_deref(), &request)).await?;
    Ok(Json(json!({"ended": result.ended.iter().map(|(c, x)| right_ref(c, *x)).collect::<Vec<_>>()})))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WorkerQuery {
    worker: String,
}

/// §3.4a.
async fn worker_rights(
    State(app): State<Arc<App>>,
    Extension(cred): Extension<Arc<WorkerCredential>>,
    Q(q): Q<WorkerQuery>,
) -> Result<Json<Value>> {
    let w = cred.worker(&q.worker)?;
    let as_ = cred.name.clone();
    let rights = app.call(move |e| e.rights_of_as(as_.as_deref(), &w)).await?;
    let rights: Vec<Value> = rights
        .iter()
        .map(|r| {
            let mut v = json!({"executor": wire::identity(&r.executor), "right": r.x, "n": r.n});
            if let Some(expires) = r.lease_expires {
                v["lease_expires_ms"] = json!(expires);
            }
            v
        })
        .collect();
    Ok(Json(json!({"rights": rights})))
}

/// §3.5.
async fn commit_outcome(
    State(app): State<Arc<App>>,
    Extension(cred): Extension<Arc<WorkerCredential>>,
    P((x, n)): P<(u64, u64)>,
) -> Result<Json<Value>> {
    let as_ = cred.name.clone();
    let outcome = app.call(move |e| e.outcome_as(as_.as_deref(), x, n)).await?;
    Ok(Json(match outcome {
        Outcome::Applied { record, generation } => {
            json!({"status": "applied", "record": record, "generation": generation})
        }
        Outcome::RolledBack { record, generation } => {
            json!({"status": "rolled_back", "record": record, "generation": generation})
        }
        Outcome::NotApplied { possible } => json!({"status": "not_applied", "possible": possible}),
        Outcome::BeyondRetention { horizon } => json!({"status": "beyond_retention", "horizon": horizon}),
    }))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HeldQuery {
    executor: String,
    worker: String,
    right: u64,
}

/// §3.6.
async fn pending_inputs(
    State(app): State<Arc<App>>,
    Extension(cred): Extension<Arc<WorkerCredential>>,
    Q(q): Q<HeldQuery>,
) -> Result<Json<Value>> {
    let (cre, w, x) = (executor(&q.executor)?, cred.worker(&q.worker)?, q.right);
    let as_ = cred.name.clone();
    let inputs = app.call(move |e| e.pending_inputs_as(as_.as_deref(), &cre, &w, x)).await?;
    let inputs: Vec<Value> = inputs
        .iter()
        .map(|i| json!({"id": i.id, "input": wire::bytes(&i.body), "submitted_ms": i.submitted}))
        .collect();
    Ok(Json(json!({"inputs": inputs})))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OutputBody {
    executor: String,
    worker: String,
    right: u64,
    key: String,
    output: String,
}

/// §3.7.
async fn post_output(
    State(app): State<Arc<App>>,
    Extension(cred): Extension<Arc<WorkerCredential>>,
    Body(b): Body<OutputBody>,
) -> Result<Json<Value>> {
    if !(1..=256).contains(&b.key.chars().count()) {
        return Err(ApiError::malformed("key: 1 to 256 characters"));
    }
    let request = OutputRequest {
        executor: executor(&b.executor)?,
        worker: cred.worker(&b.worker)?,
        x: b.right,
        key: b.key,
        body: wire::parse_bytes(&b.output).map_err(ApiError::malformed)?,
    };
    let as_ = cred.name.clone();
    let stored = app.call(move |e| e.post_output_as(as_.as_deref(), &request)).await?;
    Ok(Json(json!({"stored": stored})))
}

// ---- External API (api.md §4) --------------------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InputBody {
    input: String,
    /// Fences the input to this generation (api.md §4, engine.md §13).
    #[serde(default)]
    expected_generation: Option<u64>,
}

async fn submit_input(
    State(app): State<Arc<App>>,
    P(alias): P<String>,
    Body(b): Body<InputBody>,
) -> Result<Response> {
    let input = wire::parse_bytes(&b.input).map_err(ApiError::malformed)?;
    let fence = b.expected_generation;
    let id = app.call(move |e| e.submit_input(&alias, &input, fence)).await?;
    Ok((StatusCode::ACCEPTED, Json(json!({"id": id}))).into_response())
}

async fn input_status(State(app): State<Arc<App>>, P((alias, id)): P<(String, u64)>) -> Result<Json<Value>> {
    let status = app.call(move |e| e.input_status(&alias, id)).await?;
    Ok(Json(match status {
        InputStatus::Pending => json!({"status": "pending"}),
        InputStatus::Committed { record, generation } => {
            json!({"status": "committed", "record": record, "generation": generation})
        }
        InputStatus::RolledBack { record, generation } => {
            json!({"status": "rolled_back", "record": record, "generation": generation})
        }
        InputStatus::Fenced { generation } => json!({"status": "fenced", "generation": generation}),
        InputStatus::BeyondRetention { horizon } => json!({"status": "beyond_retention", "horizon": horizon}),
    }))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OutputsQuery {
    #[serde(default)]
    after: u64,
    limit: Option<u32>,
}

async fn read_outputs(
    State(app): State<Arc<App>>,
    P(alias): P<String>,
    Q(q): Q<OutputsQuery>,
) -> Result<Json<Value>> {
    let limit = q.limit.unwrap_or(100);
    if !(1..=1000).contains(&limit) {
        return Err(ApiError::malformed("limit: 1 to 1000"));
    }
    let outputs = app.call(move |e| e.outputs(&alias, q.after, limit)).await?;
    let outputs: Vec<Value> = outputs
        .iter()
        .map(|o| json!({"seq": o.seq, "key": o.key, "output": wire::bytes(&o.body), "posted_ms": o.posted}))
        .collect();
    Ok(Json(json!({"outputs": outputs})))
}

/// K4 egress by observing committed data (api.md §4): the data of the executor the alias
/// is bound to; `410 ended` once it has ended.
async fn read_data(State(app): State<Arc<App>>, P(alias): P<String>) -> Result<Json<Value>> {
    let d = app.call(move |e| e.exposed_data(&alias)).await?;
    let Some(data) = d.data else {
        return Err(ApiError::new(StatusCode::GONE, "ended", "the executor has ended"));
    };
    Ok(Json(json!({
        "generation": d.generation,
        "journal_length": d.journal_length,
        "data": wire::payload(&data),
    })))
}

// ---- admin (api.md §5) ---------------------------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecutorBody {
    executor: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RevokeBody {
    executor: String,
    right: Option<u64>,
}

async fn revoke(State(app): State<Arc<App>>, Body(b): Body<RevokeBody>) -> Result<StatusCode> {
    let cre = executor(&b.executor)?;
    app.call(move |e| e.revoke_if(&cre, b.right)).await?;
    Ok(StatusCode::NO_CONTENT)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RestoreBody {
    prefix: u64,
    expected_generation: Option<u64>,
}

async fn restore(State(app): State<Arc<App>>, Body(b): Body<RestoreBody>) -> Result<Json<Value>> {
    let r = app.call(move |e| e.restore_if(b.prefix, b.expected_generation)).await?;
    tracing::info!(prefix = b.prefix, generation = r.generation, "restored");
    Ok(Json(json!({"generation": r.generation, "journal_length": r.journal_length})))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ForgetBody {
    before: u64,
    expected_generation: u64,
}

/// §5: D13 forget as a horizon (engine.md §3.7). Irreversible.
async fn forget(State(app): State<Arc<App>>, Body(b): Body<ForgetBody>) -> Result<Json<Value>> {
    let r = app.call(move |e| e.forget(b.before, b.expected_generation)).await?;
    tracing::info!(horizon = r.horizon, "forgot");
    // Segment files the forget released (store-sqlite.md §4.4); not awaited, and
    // on a thread of its own: the runtime's shutdown would wait for a blocking task.
    let engine = Arc::clone(&app.engine);
    std::thread::spawn(move || crate::serve::collect(&engine));
    Ok(Json(json!({"horizon": r.horizon, "generation": r.generation, "journal_length": r.journal_length})))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AckBody {
    through: u64,
}

/// §4: the reader acknowledges outputs `seq ≤ through`.
async fn ack_outputs(
    State(app): State<Arc<App>>,
    P(alias): P<String>,
    Body(b): Body<AckBody>,
) -> Result<Json<Value>> {
    let deleted = app.call(move |e| e.ack_outputs(&alias, b.through)).await?;
    Ok(Json(json!({"deleted": deleted})))
}

async fn set_exposure(
    State(app): State<Arc<App>>,
    P(alias): P<String>,
    Body(b): Body<ExecutorBody>,
) -> Result<StatusCode> {
    check_alias(&alias)?;
    let cre = executor(&b.executor)?;
    app.call(move |e| e.set_exposure(&alias, Some(&cre))).await?;
    Ok(StatusCode::NO_CONTENT)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ClaimBody {
    executor: String,
    worker: String,
    right: u64,
}

/// Binds an alias with the exposure credential: only by the holder of the executor's current
/// right, never rebinding an alias bound to another executor, never unbinding.
async fn claim_exposure(
    State(app): State<Arc<App>>,
    P(alias): P<String>,
    Body(b): Body<ClaimBody>,
) -> Result<StatusCode> {
    check_alias(&alias)?;
    let cre = executor(&b.executor)?;
    app.call(move |e| e.claim_exposure(&alias, &cre, &b.worker, b.right)).await?;
    Ok(StatusCode::NO_CONTENT)
}

async fn delete_exposure(State(app): State<Arc<App>>, P(alias): P<String>) -> Result<StatusCode> {
    check_alias(&alias)?;
    app.call(move |e| e.set_exposure(&alias, None)).await?;
    Ok(StatusCode::NO_CONTENT)
}

async fn list_exposure(State(app): State<Arc<App>>) -> Result<Json<Value>> {
    let listing = app.call(|e| e.exposures()).await?;
    let exposure: Vec<Value> = listing
        .exposures
        .iter()
        .map(|(alias, cre)| json!({"alias": alias, "executor": wire::identity(cre)}))
        .collect();
    Ok(Json(json!({"generation": listing.generation, "exposure": exposure})))
}

async fn list_executable(State(app): State<Arc<App>>) -> Result<Json<Value>> {
    let s = app.call(|e| e.inspect()).await?;
    let held: std::collections::BTreeSet<Cre> = s.rights.iter().map(|(r, _)| r.executor).collect();
    let listed: Vec<Value> = s
        .executable
        .iter()
        .map(|c| json!({"executor": wire::identity(c), "right_held": held.contains(c)}))
        .collect();
    Ok(Json(json!({"executable": listed})))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JournalQuery {
    from: Option<u64>,
    limit: Option<u32>,
}

async fn read_journal(State(app): State<Arc<App>>, Q(q): Q<JournalQuery>) -> Result<Json<Value>> {
    let from = q.from.unwrap_or(1);
    let limit = q.limit.unwrap_or(100);
    if from == 0 || !(1..=1000).contains(&limit) {
        return Err(ApiError::malformed("from: at least 1; limit: 1 to 1000"));
    }
    let page = app.call(move |e| e.journal_page(from, limit)).await?;
    let records: Vec<Value> = page.records.iter().map(|(i, r)| wire::record(*i, r)).collect();
    Ok(Json(
        json!({"generation": page.generation, "journal_length": page.journal_length, "records": records}),
    ))
}

async fn list_executors(State(app): State<Arc<App>>) -> Result<Json<Value>> {
    let s = app.call(|e| e.inspect()).await?;
    let executable: std::collections::BTreeSet<&Cre> = s.executable.iter().collect();
    let executors: Vec<Value> = s
        .executors
        .iter()
        .map(|(c, d)| {
            json!({"executor": wire::identity(c), "data": wire::payload(d), "executable": executable.contains(c)})
        })
        .collect();
    Ok(Json(json!({"executors": executors})))
}

async fn list_channels(State(app): State<Arc<App>>) -> Result<Json<Value>> {
    let s = app.call(|e| e.inspect()).await?;
    let end = |(owner, h): &(Identity, entelia_engine::Payload)| json!({"owner": wire::identity(owner), "h": wire::payload(h)});
    let channels: Vec<Value> = s
        .channels
        .iter()
        .map(|c| {
            json!({"name": wire::channel(&c.name), "ref": wire::identity(&c.identity), "plus": end(&c.plus), "minus": end(&c.minus)})
        })
        .collect();
    Ok(Json(json!({"channels": channels})))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RightsQuery {
    worker: Option<String>,
}

async fn list_rights(State(app): State<Arc<App>>, Q(q): Q<RightsQuery>) -> Result<Json<Value>> {
    let only = q.worker.as_deref().map(worker).transpose()?;
    let s = app.call(|e| e.inspect()).await?;
    let listed: Vec<Value> = s
        .rights
        .iter()
        .filter(|(r, _)| only.as_ref().is_none_or(|w| *w == r.worker))
        .map(|(r, lease)| {
            let mut v = json!({
                "executor": wire::identity(&r.executor), "worker": r.worker, "right": r.x, "n": r.n,
                "view": wire::view(&r.view), "observed_at": r.observed_at,
            });
            if let Some(expires) = lease {
                v["lease_expires_ms"] = json!(expires);
            }
            if let Some(credential) = s.right_credentials.get(&r.executor) {
                v["credential"] = json!(credential);
            }
            v
        })
        .collect();
    Ok(Json(json!({"rights": listed})))
}

// ---- Worker credentials (api.md §5.1; engine.md §18) ---------------------------------------------

fn credential_json(c: &entelia_engine::engine::Credential) -> Value {
    let rights: Vec<Value> = c
        .rights
        .iter()
        .map(|r| {
            let mut v =
                json!({"executor": wire::identity(&r.executor), "worker": r.worker, "right": r.x, "n": r.n});
            if let Some(expires) = r.lease_expires {
                v["lease_expires_ms"] = json!(expires);
            }
            v
        })
        .collect();
    let mut v = json!({
        "name": c.name,
        "token_sha256": hex(&c.token_sha256),
        "state": if c.disabled.is_some() { "disabled" } else { "enabled" },
        "added_ms": c.added,
        "rights": rights,
    });
    if let Some(classes) = &c.classes {
        v["classes"] = json!(classes);
    }
    if let Some(at) = c.disabled {
        v["disabled_ms"] = json!(at);
    }
    v
}

fn revoked_json(revoked: &[(Cre, u64)]) -> Vec<Value> {
    revoked.iter().map(|(c, x)| right_ref(c, *x)).collect()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CredentialBody {
    name: String,
    token_sha256: String,
    classes: Option<Vec<String>>,
}

/// Adds an enabled credential: `201`, or `200` for a repeat of the same request. A name or a token
/// digest used before, by any credential enabled or disabled, is `409 exists`; so is the digest of
/// the unrestricted token.
async fn add_credential(State(app): State<Arc<App>>, Body(b): Body<CredentialBody>) -> Result<Response> {
    let digest = parse_digest(&b.token_sha256)?;
    if b.classes.is_some() && app.config.acquire.classifier == "none" {
        return Err(ApiError::malformed(
            "classes: acquire.classifier is \"none\", so no executor has a class",
        ));
    }
    if app.worker_token.as_deref().is_some_and(|t| sha256(t) == digest) {
        return Err(ApiError::new(
            StatusCode::CONFLICT,
            "exists",
            "the unrestricted Worker token has this digest",
        ));
    }
    let added = app.call(move |e| e.add_credential(&b.name, &digest, b.classes.as_deref())).await?;
    let status = if added.created { StatusCode::CREATED } else { StatusCode::OK };
    if added.created {
        tracing::info!(credential = %added.credential.name, "added a Worker credential");
    }
    Ok((status, Json(credential_json(&added.credential))).into_response())
}

/// Disables a credential, permanently, revoking its rights in the same transaction.
async fn disable_credential(State(app): State<Arc<App>>, P(name): P<String>) -> Result<Json<Value>> {
    let done = app.call(move |e| e.disable_credential(&name)).await?;
    let digest = done.credential.token_sha256.clone();
    let principal = WorkerCredential {
        name: Some(done.credential.name.clone()),
        classes: done.credential.classes.clone(),
    };
    app.credential_cache.lock().expect("the cache lock").insert(digest, (principal, true));
    tracing::info!(credential = %done.credential.name, revoked = done.revoked.len(), "disabled a Worker credential");
    Ok(Json(json!({"credential": credential_json(&done.credential), "revoked": revoked_json(&done.revoked)})))
}

/// The recovery step after the store was replaced by a backup (engine.md §18): disables every
/// credential, revoking their rights, in one transaction.
async fn disable_all_credentials(State(app): State<Arc<App>>) -> Result<Json<Value>> {
    let done = app.call(|e| e.disable_all_credentials()).await?;
    app.credential_cache.lock().expect("the cache lock").clear();
    tracing::info!(
        disabled = done.disabled.len(),
        revoked = done.revoked.len(),
        "disabled every Worker credential"
    );
    Ok(Json(json!({"disabled": done.disabled, "revoked": revoked_json(&done.revoked)})))
}

/// Every credential, with whether this server accepts the unrestricted token; `quiesced` when no
/// Worker can use the Engine API's transitions through this server: every credential disabled and
/// no unrestricted token.
async fn list_credentials(State(app): State<Arc<App>>) -> Result<Json<Value>> {
    let credentials = app.call(|e| e.credentials()).await?;
    let unrestricted = app.worker_token.is_some();
    let quiesced = !unrestricted && credentials.iter().all(|c| c.disabled.is_some());
    Ok(Json(json!({
        "unrestricted_token": unrestricted,
        "quiesced": quiesced,
        "credentials": credentials.iter().map(credential_json).collect::<Vec<_>>(),
    })))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SnapshotQuery {
    prefix: Option<u64>,
}

/// The logical snapshot, or with `prefix` the executors and channels after `J≤prefix`.
async fn snapshot(State(app): State<Arc<App>>, Q(q): Q<SnapshotQuery>) -> Result<Json<Value>> {
    let Some(prefix) = q.prefix else {
        let budget = entelia_engine::engine::SNAPSHOT_BYTES;
        let Some(s) = app.call(move |e| e.snapshot_within(budget)).await? else {
            let message = format!("the journal is over {budget} bytes: read it with /v1/admin/journal");
            return Err(ApiError::new(StatusCode::PAYLOAD_TOO_LARGE, "too_large", &message));
        };
        return Ok(Json(wire::snapshot(&s)));
    };
    let s = app.call(move |e| e.state_at(prefix)).await?;
    Ok(Json(wire::state_at(&s)))
}
