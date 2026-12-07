//! SQ-2 (`store-sqlite.md` §5): I/O faults injected by a SQLite VFS wrapper that fails a chosen
//! `write`, `sync` or `truncate` call. For every such call of an Engine commit:
//!
//! - the commit is applied (`Ok`), rolled back (`store_unavailable`) or indeterminate
//!   (`outcome_unknown`);
//! - the next transaction, a read, sees a committed state: the commit present if it was applied,
//!   absent if it was rolled back, either if it was indeterminate;
//! - a simulated crash at that moment (the database and WAL files copied while the store is open,
//!   then opened, which runs SQLite's recovery) sees the same decision;
//! - the store then continues: `verify` passes, a later commit is applied.
//!
//! The wrapper is registered as the process's default VFS; this file is its own test binary.

#![allow(non_snake_case, clippy::missing_safety_doc)]

use std::ffi::{c_char, c_int, c_void};
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

use entelia_engine::clock::ManualClock;
use entelia_engine::engine::{
    AcquireRequest, CommitRequest, Engine, EngineError, InitialChannel, InitialConfig,
};
use entelia_engine::notify::RecordingNotifier;
use entelia_engine::scheduler::Fifo;
use entelia_engine::{ChannelName, Endpoint, Identity, LocalStep, Payload, Sign};
use entelia_store_sqlite::SqliteStore;
use rusqlite::ffi;

// ---- the fault plan -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    Write,
    Sync,
    Truncate,
}

/// Fail the `countdown`-th call of `op` (on any file), once.
struct Plan {
    op: Op,
    countdown: u32,
}

static PLAN: Mutex<Option<Plan>> = Mutex::new(None);
static HIT: AtomicBool = AtomicBool::new(false);

fn arm(op: Op, k: u32) {
    HIT.store(false, Ordering::SeqCst);
    *PLAN.lock().unwrap() = Some(Plan { op, countdown: k });
}

/// Disarms; returns whether the fault was injected.
fn disarm() -> bool {
    *PLAN.lock().unwrap() = None;
    HIT.load(Ordering::SeqCst)
}

fn fails(op: Op) -> bool {
    let mut plan = PLAN.lock().unwrap();
    match plan.as_mut() {
        Some(p) if p.op == op => {
            p.countdown -= 1;
            if p.countdown == 0 {
                *plan = None;
                HIT.store(true, Ordering::SeqCst);
                return true;
            }
            false
        }
        _ => false,
    }
}

// ---- the VFS wrapper ----------------------------------------------------------------------------

/// Our file: the `sqlite3_file` base, then the default VFS's file at `INNER`.
#[repr(C)]
struct File {
    base: ffi::sqlite3_file,
}

const INNER: usize = 16; // after the base pointer, 16-aligned

unsafe fn inner(f: *mut ffi::sqlite3_file) -> *mut ffi::sqlite3_file {
    unsafe { (f as *mut u8).add(INNER) as *mut ffi::sqlite3_file }
}

unsafe fn methods(f: *mut ffi::sqlite3_file) -> &'static ffi::sqlite3_io_methods {
    unsafe { &*(*inner(f)).pMethods }
}

static mut BASE_VFS: *mut ffi::sqlite3_vfs = std::ptr::null_mut();

unsafe extern "C" fn x_close(f: *mut ffi::sqlite3_file) -> c_int {
    unsafe { (methods(f).xClose.unwrap())(inner(f)) }
}
unsafe extern "C" fn x_read(f: *mut ffi::sqlite3_file, buf: *mut c_void, n: c_int, off: i64) -> c_int {
    unsafe { (methods(f).xRead.unwrap())(inner(f), buf, n, off) }
}
unsafe extern "C" fn x_write(f: *mut ffi::sqlite3_file, buf: *const c_void, n: c_int, off: i64) -> c_int {
    if fails(Op::Write) {
        return ffi::SQLITE_IOERR_WRITE;
    }
    unsafe { (methods(f).xWrite.unwrap())(inner(f), buf, n, off) }
}
unsafe extern "C" fn x_truncate(f: *mut ffi::sqlite3_file, size: i64) -> c_int {
    if fails(Op::Truncate) {
        return ffi::SQLITE_IOERR_TRUNCATE;
    }
    unsafe { (methods(f).xTruncate.unwrap())(inner(f), size) }
}
unsafe extern "C" fn x_sync(f: *mut ffi::sqlite3_file, flags: c_int) -> c_int {
    if fails(Op::Sync) {
        return ffi::SQLITE_IOERR_FSYNC;
    }
    unsafe { (methods(f).xSync.unwrap())(inner(f), flags) }
}
unsafe extern "C" fn x_file_size(f: *mut ffi::sqlite3_file, size: *mut i64) -> c_int {
    unsafe { (methods(f).xFileSize.unwrap())(inner(f), size) }
}
unsafe extern "C" fn x_lock(f: *mut ffi::sqlite3_file, l: c_int) -> c_int {
    unsafe { (methods(f).xLock.unwrap())(inner(f), l) }
}
unsafe extern "C" fn x_unlock(f: *mut ffi::sqlite3_file, l: c_int) -> c_int {
    unsafe { (methods(f).xUnlock.unwrap())(inner(f), l) }
}
unsafe extern "C" fn x_check_reserved_lock(f: *mut ffi::sqlite3_file, out: *mut c_int) -> c_int {
    unsafe { (methods(f).xCheckReservedLock.unwrap())(inner(f), out) }
}
unsafe extern "C" fn x_file_control(f: *mut ffi::sqlite3_file, op: c_int, arg: *mut c_void) -> c_int {
    unsafe { (methods(f).xFileControl.unwrap())(inner(f), op, arg) }
}
unsafe extern "C" fn x_sector_size(f: *mut ffi::sqlite3_file) -> c_int {
    unsafe { (methods(f).xSectorSize.unwrap())(inner(f)) }
}
unsafe extern "C" fn x_device_characteristics(f: *mut ffi::sqlite3_file) -> c_int {
    unsafe { (methods(f).xDeviceCharacteristics.unwrap())(inner(f)) }
}
unsafe extern "C" fn x_shm_map(
    f: *mut ffi::sqlite3_file,
    pg: c_int,
    sz: c_int,
    extend: c_int,
    out: *mut *mut c_void,
) -> c_int {
    unsafe { (methods(f).xShmMap.unwrap())(inner(f), pg, sz, extend, out) }
}
unsafe extern "C" fn x_shm_lock(f: *mut ffi::sqlite3_file, offset: c_int, n: c_int, flags: c_int) -> c_int {
    unsafe { (methods(f).xShmLock.unwrap())(inner(f), offset, n, flags) }
}
unsafe extern "C" fn x_shm_barrier(f: *mut ffi::sqlite3_file) {
    unsafe { (methods(f).xShmBarrier.unwrap())(inner(f)) }
}
unsafe extern "C" fn x_shm_unmap(f: *mut ffi::sqlite3_file, delete: c_int) -> c_int {
    unsafe { (methods(f).xShmUnmap.unwrap())(inner(f), delete) }
}
unsafe extern "C" fn x_fetch(f: *mut ffi::sqlite3_file, off: i64, n: c_int, out: *mut *mut c_void) -> c_int {
    unsafe { (methods(f).xFetch.unwrap())(inner(f), off, n, out) }
}
unsafe extern "C" fn x_unfetch(f: *mut ffi::sqlite3_file, off: i64, p: *mut c_void) -> c_int {
    unsafe { (methods(f).xUnfetch.unwrap())(inner(f), off, p) }
}

static METHODS: ffi::sqlite3_io_methods = ffi::sqlite3_io_methods {
    iVersion: 3,
    xClose: Some(x_close),
    xRead: Some(x_read),
    xWrite: Some(x_write),
    xTruncate: Some(x_truncate),
    xSync: Some(x_sync),
    xFileSize: Some(x_file_size),
    xLock: Some(x_lock),
    xUnlock: Some(x_unlock),
    xCheckReservedLock: Some(x_check_reserved_lock),
    xFileControl: Some(x_file_control),
    xSectorSize: Some(x_sector_size),
    xDeviceCharacteristics: Some(x_device_characteristics),
    xShmMap: Some(x_shm_map),
    xShmLock: Some(x_shm_lock),
    xShmBarrier: Some(x_shm_barrier),
    xShmUnmap: Some(x_shm_unmap),
    xFetch: Some(x_fetch),
    xUnfetch: Some(x_unfetch),
};

unsafe extern "C" fn x_open(
    _vfs: *mut ffi::sqlite3_vfs,
    name: ffi::sqlite3_filename,
    f: *mut ffi::sqlite3_file,
    flags: c_int,
    out_flags: *mut c_int,
) -> c_int {
    unsafe {
        let base = BASE_VFS;
        (*(f as *mut File)).base.pMethods = std::ptr::null();
        let rc = ((*base).xOpen.unwrap())(base, name, inner(f), flags, out_flags);
        if rc == ffi::SQLITE_OK && !(*inner(f)).pMethods.is_null() {
            (*(f as *mut File)).base.pMethods = &METHODS;
        }
        rc
    }
}

fn register() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| unsafe {
        let base = ffi::sqlite3_vfs_find(std::ptr::null());
        assert!(!base.is_null());
        BASE_VFS = base;
        let mut vfs: ffi::sqlite3_vfs = std::ptr::read(base);
        vfs.szOsFile = INNER as c_int + (*base).szOsFile;
        vfs.zName = c"faulty".as_ptr() as *const c_char;
        vfs.pNext = std::ptr::null_mut();
        vfs.xOpen = Some(x_open);
        let vfs = Box::leak(Box::new(vfs));
        assert_eq!(ffi::sqlite3_vfs_register(vfs, 1), ffi::SQLITE_OK);
    });
}

// ---- the test -----------------------------------------------------------------------------------

type TestEngine<'a> = Engine<SqliteStore, &'a ManualClock, &'a RecordingNotifier, Fifo>;

fn p(keys: &[&str]) -> Payload {
    Payload::from_pairs(keys.iter().map(|k| (k.as_bytes().to_vec(), 1))).unwrap()
}

fn m0() -> InitialConfig {
    InitialConfig {
        executors: vec![(0, p(&["a"])), (1, p(&["b"]))],
        channels: vec![InitialChannel {
            k: 0,
            plus: (0, Payload::default()),
            minus: (1, Payload::default()),
        }],
        exposure: vec![],
    }
}

/// A commit by `gen:0` that writes `size` bytes toward `gen:1` (large ones spill pages).
fn commit(engine: &TestEngine<'_>, tag: &str, size: usize) -> Result<(), EngineError> {
    let a = engine
        .acquire(&AcquireRequest { worker: "w".into(), executor: Some(Identity::Gen(0)), lease_ms: None })?
        .expect("named");
    commit_with(engine, &a, tag, size)?;
    release(engine, &a);
    Ok(())
}

fn release(engine: &TestEngine<'_>, a: &entelia_engine::engine::Activation) {
    let request = entelia_engine::engine::ReleaseRequest {
        executor: a.executor,
        worker: "w".into(),
        x: a.x,
        retry_after_ms: None,
    };
    engine.release(&request).unwrap();
}

fn commit_with(
    engine: &TestEngine<'_>,
    a: &entelia_engine::engine::Activation,
    tag: &str,
    size: usize,
) -> Result<(), EngineError> {
    let v = Payload::single(format!("{tag}:{}", "x".repeat(size)).into_bytes());
    let d = a.view.data.clone();
    let steps = vec![
        LocalStep::Comp { data: d.checked_add(&v).unwrap() },
        LocalStep::Write { p: Endpoint::new(ChannelName::Init(0), Sign::Plus), d0: d, v },
    ];
    engine.commit(&CommitRequest {
        executor: Identity::Gen(0),
        worker: "w".into(),
        x: a.x,
        n: a.n,
        steps,
        inputs: vec![],
    })?;
    Ok(())
}

/// The journal length of a copy of the files taken now (what a crash would leave), after
/// SQLite's recovery at open.
fn after_a_crash(state: &Path, into: &Path) -> u64 {
    let copy = into.join("copy.db");
    std::fs::copy(state, &copy).unwrap();
    let wal = state.with_extension("db-wal");
    if wal.exists() {
        std::fs::copy(&wal, into.join("copy.db-wal")).unwrap();
    }
    let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
    let engine = Engine::open(SqliteStore::open(&copy).unwrap(), &clock, &notifier, Fifo).unwrap();
    engine.verify().unwrap();
    engine.snapshot().unwrap().journal.len() as u64
}

#[derive(Debug, Default)]
struct Seen {
    applied: u32,
    rolled_back: u32,
    indeterminate: u32,
    indeterminate_present: u32,
}

/// The fault plan is global: one injection run at a time.
static SERIAL: Mutex<()> = Mutex::new(());

fn inject(op: Op, size: usize) -> Seen {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    register();
    let mut seen = Seen::default();
    for k in 1..400 {
        let dir = tempfile::tempdir().unwrap();
        let state = dir.path().join("state.db");
        let (clock, notifier) = (ManualClock::new(0), RecordingNotifier::default());
        let store = SqliteStore::create(&state).unwrap();
        TestEngine::init(&store, &Fifo, &&clock, &m0()).unwrap();
        let engine = Engine::open(store, &clock, &notifier, Fifo).unwrap();
        for i in 0..3 {
            commit(&engine, &format!("before{i}"), size).unwrap();
        }
        let length = engine.snapshot().unwrap().journal.len() as u64;
        let a = engine
            .acquire(&AcquireRequest { worker: "w".into(), executor: Some(Identity::Gen(0)), lease_ms: None })
            .unwrap()
            .unwrap();

        arm(op, k);
        let result = commit_with(&engine, &a, "faulted", size);
        if !disarm() {
            result.unwrap();
            break; // fewer than k calls of `op`: every call has been failed once
        }
        // The next transaction, a read, sees a committed state; a crash copy sees the same.
        let present = engine.snapshot().unwrap().journal.len() as u64 == length + 1;
        match &result {
            Ok(()) => {
                assert!(present, "{op:?} {k}: applied but absent");
                seen.applied += 1;
            }
            Err(EngineError::StoreUnavailable(_)) => {
                assert!(!present, "{op:?} {k}: rolled back but present");
                seen.rolled_back += 1;
            }
            Err(EngineError::OutcomeUnknown(_)) => {
                seen.indeterminate += 1;
                seen.indeterminate_present += u32::from(present);
            }
            Err(other) => panic!("{op:?} {k}: {other:?}"),
        }
        let crash = tempfile::tempdir().unwrap();
        assert_eq!(
            after_a_crash(&state, crash.path()),
            length + u64::from(present),
            "{op:?} {k}: crash copy"
        );
        // The store continues: the right is released, a new commit is applied.
        engine.verify().unwrap();
        release(&engine, &a);
        commit(&engine, "next", size).unwrap();
        engine.verify().unwrap();
        let expected = length + u64::from(present) + 1;
        assert_eq!(engine.snapshot().unwrap().journal.len() as u64, expected, "{op:?} {k}: continuing");
        assert_eq!(after_a_crash(&state, crash.path()), expected, "{op:?} {k}: crash copy after continuing");
    }
    seen
}

#[test]
fn failed_writes() {
    for size in [10, 20_000] {
        let seen = inject(Op::Write, size);
        eprintln!("write, {size} bytes: {seen:?}");
        assert!(seen.rolled_back + seen.indeterminate > 0, "{seen:?}");
    }
}

#[test]
fn failed_syncs() {
    let seen = inject(Op::Sync, 10);
    eprintln!("sync: {seen:?}");
    assert!(seen.indeterminate > 0, "a failed sync of the commit is indeterminate: {seen:?}");
}

#[test]
fn failed_truncates() {
    let seen = inject(Op::Truncate, 10);
    eprintln!("truncate: {seen:?}");
}
