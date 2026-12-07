//! A server in the test process, called through its router. Every response is checked against
//! `api/openapi.yaml`: its status must be documented for the operation, and its body must match the
//! documented schema (or be empty where none is documented).

#![allow(dead_code)]

use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

use axum::Router;
use axum::body::Body;
use axum::http::{Method, Request, StatusCode};
use entelia_engine::clock::SystemClock;
use entelia_server::config::Config;
use entelia_server::http::{App, ServerEngine};
use entelia_server::{serve, wire};
use entelia_store_sqlite::SqliteStore;
use serde_json::{Value, json};
use tempfile::TempDir;
use tower::ServiceExt as _;

pub const WORKER_TOKEN: &str = "worker-secret";
pub const ADMIN_TOKEN: &str = "admin-secret";

pub fn b64(bytes: &[u8]) -> String {
    wire::bytes(bytes)
}

/// A payload of distinct messages, each once.
pub fn payload(messages: &[&str]) -> Value {
    Value::Array(messages.iter().map(|m| json!({"msg": b64(m.as_bytes()), "count": 1})).collect())
}

/// `n` executors `gen:0..n` in a ring of channels `init(k)`: `gen:k` owns `init(k)+` and
/// `init(k−1)−`; `exposed` of them, from `gen:0`, under aliases `x0`, `x1`, …
pub fn ring(n: u64, exposed: u64) -> Value {
    json!({
        "executors": (0..n).map(|k| json!({"id": k, "data": payload(&[&format!("e{k}")])})).collect::<Vec<_>>(),
        "channels": (0..n).map(|k| json!({
            "id": k,
            "plus": {"owner": k, "payload": []},
            "minus": {"owner": (k + 1) % n, "payload": []},
        })).collect::<Vec<_>>(),
        "exposure": (0..exposed).map(|k| (format!("x{k}"), json!(k))).collect::<serde_json::Map<_, _>>(),
    })
}

/// The same `M0` in the oracle's input form.
pub fn oracle_m0(m0: &Value) -> Value {
    json!({
        "executors": m0["executors"].as_array().unwrap().iter()
            .map(|e| json!({"cre": format!("gen:{}", e["id"]), "data": e["data"]})).collect::<Vec<_>>(),
        "channels": m0["channels"].as_array().unwrap().iter().map(|c| json!({
            "name": {"init": c["id"]},
            "plus": {"owner": format!("gen:{}", c["plus"]["owner"]), "payload": c["plus"]["payload"]},
            "minus": {"owner": format!("gen:{}", c["minus"]["owner"]), "payload": c["minus"]["payload"]},
        })).collect::<Vec<_>>(),
    })
}

pub struct Server {
    pub dir: TempDir,
    pub config: Config,
    pub app: Arc<App>,
    router: Router,
}

/// A configuration whose files are in `dir`; tokens are written there.
pub fn config_in(dir: &std::path::Path) -> Config {
    let mut config = Config::default();
    config.store.path = dir.join("state.db");
    config.server.worker_token_file = dir.join("worker.token");
    config.server.admin_token_file = dir.join("admin.token");
    config.server.external_token_dir = dir.join("aliases");
    std::fs::write(&config.server.worker_token_file, WORKER_TOKEN).unwrap();
    std::fs::write(&config.server.admin_token_file, ADMIN_TOKEN).unwrap();
    std::fs::create_dir_all(&config.server.external_token_dir).unwrap();
    config
}

impl Server {
    /// A new store from `m0` (api.md §6 form) and a server over it.
    pub fn start(m0: &Value, tweak: impl FnOnce(&mut Config)) -> Server {
        let dir = tempfile::tempdir().unwrap();
        let mut config = config_in(dir.path());
        tweak(&mut config);
        config.validate().unwrap();
        let m0 = wire::parse_initial(&m0.to_string()).unwrap();
        let store = SqliteStore::create(&config.store.path).unwrap();
        ServerEngine::init(&store, &serve::scheduler(&config), &SystemClock, &m0).unwrap();
        drop(store);
        Server::open(dir, config)
    }

    /// A server over the existing store of `dir` (a restart).
    pub fn open(dir: TempDir, config: Config) -> Server {
        let app = serve::build(config.clone()).unwrap();
        let router = entelia_server::http::router(Arc::clone(&app));
        Server { dir, config, app, router }
    }

    /// Stops this server and starts another over the same files.
    pub fn restart(self, tweak: impl FnOnce(&mut Config)) -> Server {
        let Server { dir, mut config, app, router } = self;
        drop(router);
        drop(app);
        tweak(&mut config);
        Server::open(dir, config)
    }

    pub fn alias_token(&self, alias: &str, token: &str) {
        std::fs::write(self.config.server.external_token_dir.join(alias), token).unwrap();
    }

    /// One request; the response checked against the OpenAPI document under `template`.
    pub async fn call(
        &self,
        method: Method,
        template: &str,
        path: &str,
        token: Option<&str>,
        body: Option<&Value>,
    ) -> (StatusCode, Value) {
        let mut request = Request::builder().method(method.clone()).uri(path);
        if let Some(token) = token {
            request = request.header("authorization", format!("Bearer {token}"));
        }
        let request = match body {
            Some(b) => request.header("content-type", "application/json").body(Body::from(b.to_string())),
            None => request.body(Body::empty()),
        }
        .unwrap();
        let response = self.router.clone().oneshot(request).await.unwrap();
        let status = response.status();
        let bytes = axum::body::to_bytes(response.into_body(), usize::MAX).await.unwrap();
        let value = if bytes.is_empty() { Value::Null } else { serde_json::from_slice(&bytes).unwrap() };
        conforms(&method, template, status, &value);
        (status, value)
    }

    pub async fn engine_post(&self, op: &str, body: &Value) -> (StatusCode, Value) {
        let path = format!("/v1/engine/{op}");
        self.call(Method::POST, &path, &path, Some(WORKER_TOKEN), Some(body)).await
    }

    pub async fn admin_get(&self, op: &str) -> Value {
        let path = format!("/v1/admin/{op}");
        let template = path.split('?').next().unwrap().to_string();
        let (status, body) = self.call(Method::GET, &template, &path, Some(ADMIN_TOKEN), None).await;
        assert_eq!(status, StatusCode::OK, "{op}: {body}");
        body
    }

    pub async fn snapshot(&self) -> Value {
        self.admin_get("snapshot").await
    }

    pub async fn acquire(
        &self,
        worker: &str,
        executor: Option<&str>,
        lease_ms: Option<u64>,
    ) -> (StatusCode, Value) {
        let mut body = json!({"worker": worker});
        if let Some(e) = executor {
            body["executor"] = json!(e);
        }
        if let Some(ms) = lease_ms {
            body["lease_ms"] = json!(ms);
        }
        self.engine_post("acquire", &body).await
    }

    pub async fn commit(&self, a: &Value, worker: &str, n: u64, steps: Value) -> (StatusCode, Value) {
        let body =
            json!({"executor": a["executor"], "worker": worker, "right": a["right"], "n": n, "steps": steps});
        self.engine_post("commit", &body).await
    }

    pub async fn release(&self, a: &Value, worker: &str) -> StatusCode {
        let body = json!({"executor": a["executor"], "worker": worker, "right": a["right"]});
        self.engine_post("release", &body).await.0
    }
}

// ---- OpenAPI conformance ---------------------------------------------------------------------------

fn spec() -> &'static Value {
    static SPEC: OnceLock<Value> = OnceLock::new();
    SPEC.get_or_init(|| {
        let text =
            std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../api/openapi.yaml")).unwrap();
        serde_yaml_ng::from_str(&text).unwrap()
    })
}

fn resolve(value: &Value) -> &Value {
    match value.get("$ref").and_then(Value::as_str) {
        Some(pointer) => {
            resolve(spec().pointer(pointer.trim_start_matches('#')).expect("a $ref of the document"))
        }
        None => value,
    }
}

type Validators = Mutex<HashMap<String, Arc<jsonschema::Validator>>>;

/// Asserts that `status` is documented for the operation and that `body` matches its schema.
pub fn conforms(method: &Method, template: &str, status: StatusCode, body: &Value) {
    let operation = &spec()["paths"][template][method.as_str().to_lowercase()];
    assert!(operation.is_object(), "{method} {template} is not in the API document");
    // The document's description: any request may be answered 401, 413 or 503 (as an error).
    let anywhere = json!({"$ref": "#/components/responses/Error"});
    let documented = match &operation["responses"][status.as_str()] {
        Value::Null if matches!(status.as_u16(), 401 | 413 | 503) => &anywhere,
        documented => documented,
    };
    assert!(documented.is_object(), "{method} {template}: status {status} is not documented ({body})");
    let response = resolve(documented);
    let Some(schema) = response.pointer("/content/application~1json/schema") else {
        assert!(body.is_null(), "{method} {template} {status}: a body where none is documented: {body}");
        return;
    };
    static VALIDATORS: OnceLock<Validators> = OnceLock::new();
    let key = format!("{method} {template} {status}");
    let validator = {
        let mut cache = VALIDATORS.get_or_init(Default::default).lock().unwrap();
        Arc::clone(cache.entry(key.clone()).or_insert_with(|| {
            // The schema with the document's components beside it, so its $refs resolve.
            let mut root = json!({"allOf": [schema], "components": spec()["components"]});
            root["$schema"] = json!("https://json-schema.org/draft/2020-12/schema");
            Arc::new(jsonschema::validator_for(&root).unwrap())
        }))
    };
    let errors: Vec<String> =
        validator.iter_errors(body).map(|e| format!("{e} at {}", e.instance_path)).collect();
    assert!(errors.is_empty(), "{key}: {body}\ndoes not match the API document: {errors:?}");
}
