//! Test only: a SQLite VFS wrapper that injects I/O faults into the SQLite Store
//! (`store-sqlite.md` SQ-1, SQ-2). It forwards every call to the default VFS and, as the armed plan
//! says, fails `write`, `sync` or `truncate` calls with an I/O error, fails every `write` from one
//! call on with `SQLITE_FULL` (a full disk, as the unix VFS reports `ENOSPC`, until [`disarm`]),
//! or kills the process at one `write` or `sync` call (`SIGKILL` at that point of SQLite's work);
//! [`arm_steps`] chains these. [`on_fault`] runs a test's hook at each injected fault or kill,
//! just before it, to record what only that moment shows (`group_crash.rs`: the batch's members).
//!
//! The wrapper is registered as the process's default VFS by [`register`], so every store opened
//! afterwards in the process goes through it. The plan is global: one injection at a time.
//!
//! Only the file methods are wrapped. The VFS methods other than `xOpen` (`xAccess`,
//! `xFullPathname`, …) are the default VFS's own, called with the wrapper's `sqlite3_vfs`
//! pointer; the unix VFS does not read that pointer's fields beyond those copied from it.

#![allow(non_snake_case, clippy::missing_safety_doc)]

use std::collections::VecDeque;
use std::ffi::{c_char, c_int, c_void};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use rusqlite::ffi;

// ---- the fault plan -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Write,
    Sync,
    Truncate,
}

/// What to do at the `countdown`-th matching call (on any file).
enum Plan {
    /// Fail that call of `op` with an I/O error (`SQLITE_FULL` if `full`), and the `more` calls
    /// of `op` after it.
    Fail { op: Op, countdown: u64, more: u64, full: bool },
    /// Kill the process at that call of `op`, or of `write` or `sync` if none is given, before it
    /// reaches the file.
    Kill { op: Option<Op>, countdown: u64 },
}

/// One step of a fault plan: [`arm_steps`] runs them in order, each counting calls from the end
/// of the one before it.
#[derive(Clone, Copy, Debug)]
pub enum Step {
    /// Fail the `k`-th call of `op`.
    Fail(Op, u64),
    /// Kill the process at the `k`-th `write` or `sync` call.
    Kill(u64),
    /// Kill the process at the `k`-th call of `op`.
    KillAt(Op, u64),
}

static PLAN: Mutex<VecDeque<Plan>> = Mutex::new(VecDeque::new());
static HIT: AtomicBool = AtomicBool::new(false);
/// Calls of `write`, `sync` and `truncate` since the last [`reset_calls`].
static CALLS: [AtomicU64; 3] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];

fn arm_plan(plans: impl IntoIterator<Item = Plan>) {
    HIT.store(false, Ordering::SeqCst);
    *PLAN.lock().unwrap() = plans.into_iter().collect();
}

/// Fails the `k`-th call of `op` from now (counted from 1), once.
pub fn arm(op: Op, k: u64) {
    arm_plan([Plan::Fail { op, countdown: k, more: 0, full: false }]);
}

/// Fails the `k`-th call of `op` from now and the `n - 1` calls of `op` after it.
pub fn arm_n(op: Op, k: u64, n: u64) {
    arm_plan([Plan::Fail { op, countdown: k, more: n.saturating_sub(1), full: false }]);
}

/// The disk is full from the `k`-th `write` call from now on: that call and every later one fails
/// with `SQLITE_FULL`, until [`disarm`] (space is back). `sync` and `truncate` still succeed.
pub fn arm_full(k: u64) {
    arm_plan([Plan::Fail { op: Op::Write, countdown: k, more: u64::MAX, full: true }]);
}

/// Runs `steps` in order: each fault or kill counted from the step before it.
pub fn arm_steps(steps: &[Step]) {
    arm_plan(steps.iter().map(|step| match *step {
        Step::Fail(op, k) => Plan::Fail { op, countdown: k, more: 0, full: false },
        Step::Kill(k) => Plan::Kill { op: None, countdown: k },
        Step::KillAt(op, k) => Plan::Kill { op: Some(op), countdown: k },
    }));
}

/// Kills the process at the `k`-th `write` or `sync` call from now (counted from 1).
pub fn arm_kill(k: u64) {
    arm_plan([Plan::Kill { op: None, countdown: k }]);
}

/// What to run at each injected fault or kill, just before it takes effect: a test records there
/// what it can only learn at that moment. It must not call SQLite (the call being faulted is one).
static ON_FAULT: Mutex<Option<Box<dyn Fn() + Send>>> = Mutex::new(None);

/// Runs `f` at each injected fault and each kill, just before it (a kill: before the `SIGKILL`).
pub fn on_fault(f: impl Fn() + Send + 'static) {
    *ON_FAULT.lock().unwrap() = Some(Box::new(f));
}

/// Runs nothing at a fault any more.
pub fn no_fault_hook() {
    *ON_FAULT.lock().unwrap() = None;
}

fn fault_hook() {
    if let Some(f) = ON_FAULT.lock().unwrap().as_ref() {
        f();
    }
}

/// Kills this process with `SIGKILL`: no handler, destructor or core dump runs, as when the
/// operating system or an operator kills it.
pub fn kill_self() -> ! {
    // SAFETY: `kill` with this process's own id has no memory effects.
    unsafe {
        libc::kill(libc::getpid(), libc::SIGKILL);
    }
    unreachable!("SIGKILL cannot be caught")
}

/// Disarms; returns whether a fault was injected.
pub fn disarm() -> bool {
    PLAN.lock().unwrap().clear();
    HIT.load(Ordering::SeqCst)
}

/// Whether a fault was injected since the plan was armed (it stays armed).
pub fn hit() -> bool {
    HIT.load(Ordering::SeqCst)
}

pub fn reset_calls() {
    for c in &CALLS {
        c.store(0, Ordering::SeqCst);
    }
}

/// Calls of `op` (on any file) since the last [`reset_calls`].
pub fn calls(op: Op) -> u64 {
    CALLS[op as usize].load(Ordering::SeqCst)
}

/// How a call of `op` ends: `None` forwards it; `Some(code)` fails it with that code.
fn fails(op: Op) -> Option<c_int> {
    CALLS[op as usize].fetch_add(1, Ordering::SeqCst);
    let mut plan = PLAN.lock().unwrap();
    match plan.front_mut() {
        Some(Plan::Fail { op: o, countdown, more, full }) if *o == op => {
            *countdown -= 1;
            if *countdown > 0 {
                return None;
            }
            HIT.store(true, Ordering::SeqCst);
            fault_hook();
            let code = match op {
                Op::Write if *full => ffi::SQLITE_FULL,
                Op::Write => ffi::SQLITE_IOERR_WRITE,
                Op::Sync => ffi::SQLITE_IOERR_FSYNC,
                Op::Truncate => ffi::SQLITE_IOERR_TRUNCATE,
            };
            if *more > 0 {
                (*countdown, *more) = (1, *more - 1);
            } else {
                plan.pop_front();
            }
            Some(code)
        }
        Some(Plan::Kill { op: o, countdown }) if o.map_or(op != Op::Truncate, |o| o == op) => {
            *countdown -= 1;
            if *countdown == 0 {
                fault_hook();
                kill_self();
            }
            None
        }
        _ => None,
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
    if let Some(code) = fails(Op::Write) {
        return code;
    }
    unsafe { (methods(f).xWrite.unwrap())(inner(f), buf, n, off) }
}
unsafe extern "C" fn x_truncate(f: *mut ffi::sqlite3_file, size: i64) -> c_int {
    if let Some(code) = fails(Op::Truncate) {
        return code;
    }
    unsafe { (methods(f).xTruncate.unwrap())(inner(f), size) }
}
unsafe extern "C" fn x_sync(f: *mut ffi::sqlite3_file, flags: c_int) -> c_int {
    if let Some(code) = fails(Op::Sync) {
        return code;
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
        let methods = (*inner(f)).pMethods;
        // SQLite calls `xClose` on a file whose `pMethods` is set, even after a failed open: set
        // ours whenever the inner file has methods, so the inner file is closed.
        if !methods.is_null() {
            // METHODS forwards every method of version 3 and unwraps each: the inner file must
            // have them (the unix VFS's files do).
            if (*methods).iVersion < 3 {
                ((*methods).xClose.unwrap())(inner(f));
                return ffi::SQLITE_CANTOPEN;
            }
            (*(f as *mut File)).base.pMethods = &METHODS;
        }
        rc
    }
}

/// Registers the wrapper as the process's default VFS (once).
pub fn register() {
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
