//! The Store conformance suite (`store.md` §4), feature `store-conformance`. A backend's test
//! crate implements [`Harness`] and expands [`store_conformance_tests!`](crate::store_conformance_tests),
//! which generates one test per item SC-1 … SC-17.
//!
//! The suite checks the contract's observable behaviour only; costs (`store.md` §2.3) are
//! measured by benchmarks, not here.

use std::collections::BTreeSet;
use std::sync::Barrier;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::scheduler::OfferMeta;
use crate::store::{
    ChannelRow, CheckpointRow, CheckpointWrite, CredentialRow, ExecutorRow, Exposure, ExternalWrite,
    InputRow, LogicalWrite, Meta, NewInput, NewOutput, OfferWrite, OutputRow, ReadTx, Receipt, RecordRow,
    RightRow, Store, StoreFault, TxError, WorkerWrite, WriteTx,
};
use crate::value::{ChannelName, Cre, Identity};

/// How the suite gets stores.
pub trait Harness: Sync {
    type Store: Store;
    /// A fresh, empty store.
    fn fresh(&self) -> Self::Store;
    /// Drops `store` and opens the same storage again. A backend without durable storage (in
    /// memory) returns `store` itself; the reopen items then check the same store.
    fn reopen(&self, store: Self::Store) -> Self::Store;
}

/// The error of the suite's transaction functions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TestError {
    Store(StoreFault),
    /// The function chose to abort.
    Abort,
}

impl From<StoreFault> for TestError {
    fn from(fault: StoreFault) -> Self {
        TestError::Store(fault)
    }
}

type Outcome<T> = Result<T, TxError<TestError>>;

/// Sets its flag when dropped, so a thread that panics still releases the threads waiting on it.
struct SetOnDrop<'a>(&'a AtomicBool);

impl Drop for SetOnDrop<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::SeqCst);
    }
}

/// Counts up when dropped (see [`SetOnDrop`]).
struct CountOnDrop<'a>(&'a AtomicU64);

impl Drop for CountOnDrop<'_> {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

fn is_corrupt<T: std::fmt::Debug>(outcome: &Outcome<T>) -> bool {
    matches!(outcome, Err(TxError::Corrupt(_)))
}

fn write<S: Store, T>(store: &S, mut f: impl FnMut(&mut S::Write<'_>) -> Result<T, StoreFault>) -> T {
    store.write(|tx| f(tx).map_err(TestError::from)).expect("write transaction commits")
}

fn read<S: Store, T>(store: &S, mut f: impl FnMut(&S::Read<'_>) -> Result<T, StoreFault>) -> T {
    store.read(|tx| f(tx).map_err(TestError::from)).expect("read transaction succeeds")
}

// ---- sample values --------------------------------------------------------------------------

fn g(k: u64) -> Cre {
    Identity::Gen(k)
}

fn at(generation: u64, record: u64, step: u64) -> Cre {
    Identity::At { generation, record, step }
}

fn bytes(seed: u8, len: usize) -> Vec<u8> {
    (0..len).map(|i| seed.wrapping_add(i as u8)).collect()
}

fn meta(generation: u64) -> Meta {
    Meta {
        format: 1,
        generation,
        journal_length: 0,
        next_right: 7,
        next_seq: 3,
        m0: bytes(1, 40),
        classifier: "typed-state".into(),
        horizon: 0,
        base_digest: bytes(9, 32),
        x_floor: 1,
        input_floor: 4,
    }
}

fn executor(cre: Cre, offer_key: Option<u64>) -> ExecutorRow {
    ExecutorRow {
        cre,
        data: bytes(2, 16),
        decl: None,
        executable: offer_key.is_some(),
        offer_key,
        not_before: None,
        sched_state: Vec::new(),
        touched: false,
        last_acquired: None,
        class: None,
    }
}

fn full_executor(cre: Cre) -> ExecutorRow {
    ExecutorRow {
        cre,
        data: bytes(3, 1 << 20),
        decl: Some(Vec::new()),
        executable: true,
        offer_key: Some(u64::MAX >> 1),
        not_before: Some(12),
        sched_state: bytes(4, 9),
        touched: true,
        last_acquired: Some((1 << 63) - 1),
        class: Some("std.agent".into()),
    }
}

fn channel(name: ChannelName, plus: Cre, minus: Cre) -> ChannelRow {
    ChannelRow {
        name,
        identity: bytes(5, 6),
        plus_owner: plus,
        plus_h: Vec::new(),
        minus_owner: minus,
        minus_h: bytes(6, 3),
    }
}

fn right(cre: Cre, x: u64, worker: &str, lease_expires: Option<u64>) -> RightRow {
    RightRow {
        cre,
        worker: worker.into(),
        x,
        n: 2,
        view: bytes(7, 10),
        observed_at: 4,
        lease_expires,
        credential: None,
    }
}

fn credential(name: &str, seed: u8, classes: Option<&[&str]>) -> CredentialRow {
    CredentialRow {
        name: name.into(),
        token_sha256: bytes(seed, 32),
        classes: classes.map(|c| c.iter().map(|s| s.to_string()).collect()),
        added: 5,
        disabled: None,
    }
}

fn record(index: u64) -> RecordRow {
    RecordRow { index, generation: 1, actor: g(index % 3), steps: bytes(index as u8, 5), decl: None }
}

fn new_input(cre: Cre) -> NewInput {
    NewInput { alias: "in".into(), cre, body: bytes(8, 4), submitted: 9, fence: None }
}

fn new_output(cre: Cre, key: &str) -> NewOutput {
    NewOutput { cre, key: key.into(), body: bytes(9, 4), posted: 10 }
}

fn offer(key: u64, not_before: Option<u64>, state: &[u8]) -> OfferMeta {
    OfferMeta { key, not_before, state: state.to_vec() }
}

/// Everything the suite's writes can touch, read in one transaction.
#[derive(Debug, PartialEq, Eq)]
struct Snapshot {
    meta: Option<Meta>,
    executors: Vec<ExecutorRow>,
    channels: Vec<ChannelRow>,
    rights: Vec<RightRow>,
    records: Vec<RecordRow>,
    receipts: Vec<Option<Receipt>>,
    checkpoints: Vec<Option<CheckpointRow>>,
    exposures: Vec<Option<Exposure>>,
    all_exposures: Vec<Exposure>,
    exposed: u32,
    inputs: Vec<Option<InputRow>>,
    outputs: Vec<OutputRow>,
    offers: Vec<ExecutorRow>,
    executable: Vec<Cre>,
    credentials: Vec<CredentialRow>,
}

const CRES: [Cre; 4] = [
    Identity::Gen(0),
    Identity::Gen(1),
    Identity::Gen(2),
    Identity::At { generation: 0, record: 1, step: 1 },
];

fn snapshot<S: Store>(store: &S) -> Snapshot {
    read(store, |tx| {
        let mut outputs = Vec::new();
        for cre in CRES {
            outputs.extend(tx.outputs(&cre, 0, 1000)?);
        }
        Ok(Snapshot {
            meta: tx.meta()?,
            executors: tx.all_executors()?,
            channels: tx.all_channels()?,
            rights: tx.all_rights()?,
            records: tx.records(0, u64::MAX)?,
            receipts: (0..4)
                .flat_map(|x| (0..4).map(move |n| (x, n)))
                .map(|(x, n)| tx.receipt(x, n))
                .collect::<Result<_, _>>()?,
            checkpoints: (0..12).map(|i| tx.checkpoint_at_or_before(i)).collect::<Result<_, _>>()?,
            exposures: ["a", "b", "c"].iter().map(|a| tx.exposure(a)).collect::<Result<_, _>>()?,
            all_exposures: tx.exposures()?,
            exposed: tx.exposed_count()?,
            inputs: (0..12).map(|i| tx.input(i)).collect::<Result<_, _>>()?,
            outputs,
            offers: tx.offer_candidates(u64::MAX >> 1, 100, None)?,
            executable: tx.executable_executors()?,
            credentials: tx.credentials()?,
        })
    })
}

/// A populated store: meta, four executors, two channels, a credential and a right acquired under
/// it, three records, receipts, checkpoints, an exposure, inputs and outputs.
fn populate<S: Store>(store: &S) {
    write(store, |tx| {
        tx.put_meta(&meta(0))?;
        for (i, cre) in CRES.into_iter().enumerate() {
            tx.put_executor(&executor(cre, Some(10 - i as u64)))?;
        }
        tx.put_channel(&channel(ChannelName::Init(0), g(0), g(1)))?;
        tx.put_channel(&channel(ChannelName::Alloc { x: 1, n: 0, i: 1 }, g(2), g(2)))?;
        tx.put_credential(&credential("c", 20, Some(&["t"])))?;
        tx.put_right(&RightRow { credential: Some("c".into()), ..right(g(1), 1, "w", Some(50)) })?;
        for i in 1..=3 {
            tx.append_record(&record(i))?;
        }
        tx.put_receipt(&Receipt { x: 1, n: 0, index: 2, generation: 0 })?;
        tx.put_checkpoint(&CheckpointRow { index: 2, state: bytes(10, 8) })?;
        tx.put_exposure(&Exposure { alias: "a".into(), cre: g(0) })?;
        tx.insert_input(&new_input(g(0)))?;
        tx.insert_output_if_absent(&new_output(g(0), "k"))?;
        Ok(())
    });
}

/// Every write operation, each as one closure, over a populated store.
type WriteOp = Box<dyn Fn(&mut dyn WriteTx) -> Result<(), StoreFault>>;

fn every_write() -> Vec<WriteOp> {
    vec![
        Box::new(|tx| tx.put_meta(&meta(5))),
        Box::new(|tx| tx.put_executor(&full_executor(g(5)))),
        Box::new(|tx| tx.put_executor(&executor(g(0), None))),
        Box::new(|tx| tx.delete_executor(&g(2))),
        Box::new(|tx| tx.clear_due_delays(100)),
        Box::new(|tx| tx.put_offer(&g(0), &offer(8, Some(9), &[7]))),
        Box::new(|tx| tx.renew_lease(&g(1), 1, 77)),
        Box::new(|tx| tx.put_channel(&channel(ChannelName::Init(7), g(0), g(0)))),
        Box::new(|tx| tx.delete_channel(&ChannelName::Init(0))),
        Box::new(|tx| tx.put_right(&right(g(0), 9, "v", None))),
        Box::new(|tx| tx.delete_right(&g(1))),
        Box::new(|tx| tx.delete_all_rights()),
        Box::new(|tx| tx.append_record(&record(4))),
        Box::new(|tx| tx.truncate_records(1)),
        Box::new(|tx| tx.put_receipt(&Receipt { x: 3, n: 3, index: 1, generation: 0 })),
        Box::new(|tx| tx.put_checkpoint(&CheckpointRow { index: 3, state: vec![] })),
        Box::new(|tx| tx.delete_checkpoints_after(0)),
        Box::new(|tx| {
            tx.replace_resources(&[executor(g(9), Some(1))], &[channel(ChannelName::Init(9), g(9), g(9))])
        }),
        Box::new(|tx| tx.put_exposure(&Exposure { alias: "b".into(), cre: g(2) })),
        Box::new(|tx| tx.delete_exposure("a")),
        Box::new(|tx| tx.insert_input(&new_input(g(1))).map(drop)),
        Box::new(|tx| {
            let mut input = tx.input(1)?.expect("input 1");
            input.taken = Some((3, 0));
            tx.put_input(&input)
        }),
        Box::new(|tx| tx.insert_output_if_absent(&new_output(g(1), "k")).map(drop)),
        Box::new(|tx| tx.put_credential(&credential("d", 21, None))),
        Box::new(|tx| {
            tx.put_credential(&CredentialRow { disabled: Some(9), ..credential("c", 20, Some(&["t"])) })
        }),
    ]
}

// ---- SC-1 … SC-15 ---------------------------------------------------------------------------

/// SC-1: every entity round-trips field for field; empty and 1 MiB byte values.
pub fn sc01_round_trip<H: Harness>(h: &H) {
    let store = h.fresh();
    assert_eq!(read(&store, |tx| tx.meta()), None, "a fresh store has no Meta");
    let big = full_executor(at(u64::MAX >> 1, 1 << 40, 3));
    let small = executor(g(0), None);
    let ch = ChannelRow {
        minus_h: bytes(0, 1 << 20),
        ..channel(ChannelName::Alloc { x: 1 << 62, n: 0, i: 1 }, big.cre, small.cre)
    };
    let r = RightRow {
        view: Vec::new(),
        credential: Some("credential é".into()),
        ..right(big.cre, (1 << 63) - 1, "worker é", Some(0))
    };
    let rec = RecordRow { decl: Some(bytes(1, 1 << 20)), steps: Vec::new(), ..record(1) };
    let receipt = Receipt { x: (1 << 63) - 1, n: 5, index: 1, generation: 2 };
    let cp = CheckpointRow { index: 1, state: bytes(2, 1 << 20) };
    let exposure = Exposure { alias: "alias".into(), cre: big.cre };
    let id = write(&store, |tx| {
        tx.put_meta(&meta(3))?;
        tx.put_executor(&big)?;
        tx.put_executor(&small)?;
        tx.put_channel(&ch)?;
        tx.put_right(&r)?;
        tx.append_record(&rec)?;
        tx.put_receipt(&receipt)?;
        tx.put_checkpoint(&cp)?;
        tx.put_exposure(&exposure)?;
        tx.insert_output_if_absent(&NewOutput { body: Vec::new(), ..new_output(big.cre, "") })?;
        tx.insert_input(&NewInput { body: bytes(3, 1 << 20), ..new_input(small.cre) })
    });
    read(&store, |tx| {
        assert_eq!(tx.meta()?, Some(meta(3)));
        assert_eq!(tx.executor(&big.cre)?, Some(big.clone()));
        assert_eq!(tx.executor(&small.cre)?, Some(small.clone()));
        assert_eq!(tx.channel(&ch.name)?, Some(ch.clone()));
        assert_eq!(tx.right(&r.cre)?, Some(r.clone()));
        assert_eq!(tx.right_by_x(r.x)?, Some(r.clone()));
        assert_eq!(tx.records(1, 1)?, vec![rec.clone()]);
        assert_eq!(tx.receipt(receipt.x, receipt.n)?, Some(receipt));
        assert_eq!(tx.checkpoint_at_or_before(1)?, Some(cp.clone()));
        assert_eq!(tx.exposure("alias")?, Some(exposure.clone()));
        assert_eq!(tx.exposure_of(&big.cre)?, Some(exposure.clone()));
        let input = tx.input(id)?.expect("the inserted input");
        assert_eq!(
            (input.alias.as_str(), input.cre, input.body.len(), input.submitted, input.taken),
            ("in", small.cre, 1 << 20, 9, None)
        );
        let outputs = tx.outputs(&big.cre, 0, 10)?;
        assert_eq!(outputs.len(), 1);
        assert_eq!(
            (outputs[0].key.as_str(), outputs[0].body.as_slice(), outputs[0].posted),
            ("", &[][..], 10)
        );
        Ok(())
    });
    assert_eq!(read(&store, |tx| tx.executor(&g(77))), None);
    assert_eq!(read(&store, |tx| tx.channel(&ChannelName::Init(77))), None);
    assert_eq!(read(&store, |tx| tx.right(&g(77))), None);
}

/// SC-2: inside one write transaction, each write is visible to the reads after it.
pub fn sc02_read_your_writes<H: Harness>(h: &H) {
    let store = h.fresh();
    populate(&store);
    write(&store, |tx| {
        tx.put_meta(&meta(9))?;
        assert_eq!(tx.meta()?.map(|m| m.generation), Some(9));
        tx.put_executor(&full_executor(g(5)))?;
        assert_eq!(tx.executor(&g(5))?, Some(full_executor(g(5))));
        tx.delete_executor(&g(5))?;
        assert_eq!(tx.executor(&g(5))?, None);
        tx.put_channel(&channel(ChannelName::Init(4), g(3), g(0)))?;
        assert_eq!(tx.channels_of(&g(3))?.len(), 1);
        tx.delete_channel(&ChannelName::Init(4))?;
        assert_eq!(tx.channel(&ChannelName::Init(4))?, None);
        tx.put_right(&right(g(0), 8, "v", Some(3)))?;
        assert_eq!(tx.right_by_x(8)?.map(|r| r.cre), Some(g(0)));
        assert!(
            tx.offer_candidates(1000, 10, None)?.iter().all(|e| e.cre != g(0)),
            "a right hides the executor"
        );
        tx.delete_right(&g(0))?;
        assert!(
            tx.offer_candidates(1000, 10, None)?.iter().any(|e| e.cre == g(0)),
            "and its deletion shows it"
        );
        tx.append_record(&record(4))?;
        assert_eq!(tx.records(4, 4)?, vec![record(4)]);
        tx.truncate_records(2)?;
        assert_eq!(tx.records(0, 10)?.len(), 2);
        tx.put_receipt(&Receipt { x: 2, n: 1, index: 1, generation: 0 })?;
        assert!(tx.receipt(2, 1)?.is_some());
        tx.put_checkpoint(&CheckpointRow { index: 5, state: vec![1] })?;
        assert_eq!(tx.checkpoint_at_or_before(9)?.map(|c| c.index), Some(5));
        tx.delete_checkpoints_after(2)?;
        assert_eq!(tx.checkpoint_at_or_before(9)?.map(|c| c.index), Some(2));
        tx.put_exposure(&Exposure { alias: "c".into(), cre: g(3) })?;
        assert_eq!(tx.exposed_count()?, 2);
        tx.delete_exposure("c")?;
        assert_eq!(tx.exposure_of(&g(3))?, None);
        let id = tx.insert_input(&new_input(g(3)))?;
        assert_eq!(tx.pending_inputs(&g(3), 8)?.len(), 1);
        let mut input = tx.input(id)?.expect("inserted");
        assert_eq!(input.fence, None);
        input.taken = Some((4, 0));
        tx.put_input(&input)?;
        assert!(tx.pending_inputs(&g(3), 8)?.is_empty());
        // a fenced input keeps its fence through insert and put (engine.md §13)
        let id = tx.insert_input(&NewInput { fence: Some(7), ..new_input(g(3)) })?;
        let mut input = tx.input(id)?.expect("inserted");
        assert_eq!(input.fence, Some(7));
        input.fence = Some(8);
        tx.put_input(&input)?;
        assert_eq!(tx.input(id)?.and_then(|i| i.fence), Some(8));
        assert_eq!(tx.pending_inputs(&g(3), 8)?.iter().map(|i| i.fence).collect::<Vec<_>>(), vec![Some(8)]);
        // offered at a generation: unfenced, or fenced to it; the count reads no body
        let other = tx.insert_input(&NewInput { fence: Some(9), ..new_input(g(3)) })?;
        let open = tx.insert_input(&new_input(g(3)))?;
        for (generation, offered) in [(8, vec![id, open]), (9, vec![other, open]), (10, vec![open])] {
            let ids: Vec<u64> = tx.pending_inputs(&g(3), generation)?.iter().map(|i| i.id).collect();
            assert_eq!(ids, offered, "offered at generation {generation}");
        }
        assert_eq!(
            (
                tx.pending_input_count(&g(3), 8)?,
                tx.pending_input_count(&g(3), 9)?,
                tx.pending_input_count(&g(3), 10)?
            ),
            (2, 2, 1)
        );
        assert!(tx.insert_output_if_absent(&new_output(g(3), "x"))?);
        assert_eq!(tx.outputs(&g(3), 0, 10)?.len(), 1);
        tx.put_executor(&ExecutorRow { not_before: Some(5), ..executor(g(3), Some(0)) })?;
        tx.clear_due_delays(5)?;
        assert_eq!(tx.executor(&g(3))?.and_then(|e| e.not_before), None);
        tx.delete_all_rights()?;
        assert!(tx.all_rights()?.is_empty());
        tx.replace_resources(&[executor(g(9), Some(1))], &[])?;
        assert_eq!(tx.all_executors()?.len(), 1);
        Ok(())
    });
}

/// SC-3: `f` returns `Err` after `k` writes, for every `k`: the store is as before.
pub fn sc03_atomicity_on_abort<H: Harness>(h: &H) {
    let store = h.fresh();
    populate(&store);
    let before = snapshot(&store);
    let writes = every_write();
    for k in 0..=writes.len() {
        let outcome: Outcome<()> = store.write(|tx| {
            for w in &writes[..k] {
                w(tx)?;
            }
            Err(TestError::Abort)
        });
        assert_eq!(outcome, Err(TxError::Aborted(TestError::Abort)), "k = {k}");
        assert_eq!(snapshot(&store), before, "nothing written after aborting at k = {k}");
    }
}

/// SC-4: a failed operation poisons the transaction: whatever `f` returns, the store reports the
/// fault and is as before. The failure is a real one, a duplicate receipt (`store.md` §2.2),
/// at every position; a contract violation is `Corrupt` (§3). `Unavailable` faults need fault
/// injection inside the backend and are its own tests (`store-sqlite.md` SQ-2).
pub fn sc04_atomicity_on_failure<H: Harness>(h: &H) {
    let store = h.fresh();
    populate(&store);
    let before = snapshot(&store);
    let writes = every_write();
    for k in 0..=writes.len() {
        let outcome: Outcome<()> = store.write(|tx| {
            for w in &writes[..k] {
                w(tx)?;
            }
            let failed = tx.put_receipt(&Receipt { x: 1, n: 0, index: 1, generation: 0 });
            assert!(failed.is_err(), "duplicate receipt fails");
            // The function ignores the failure, writes on and returns Ok.
            let _ = tx.put_meta(&meta(77));
            Ok(())
        });
        assert!(is_corrupt(&outcome), "k = {k}: {outcome:?}");
        assert_eq!(snapshot(&store), before, "nothing written after a failure at k = {k}");
    }
}

/// SC-5: committed transactions survive reopen; one whose `f` never finished (it panicked) is
/// absent, and the store still works. A process killed while `f` runs is the backend's own test
/// (`store-sqlite.md` SQ-1).
pub fn sc05_durability_across_reopen<H: Harness>(h: &H) {
    let store = h.fresh();
    populate(&store);
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _: Outcome<()> = store.write(|tx| {
            tx.put_meta(&meta(66))?;
            tx.put_executor(&full_executor(g(6)))?;
            panic!("the transaction function dies mid-way");
        });
    }));
    assert!(panicked.is_err());
    let committed = snapshot(&store);
    assert_eq!(
        committed.meta.as_ref().map(|m| m.generation),
        Some(0),
        "the unfinished transaction is absent"
    );
    write(&store, |tx| tx.append_record(&record(4)));
    let committed = snapshot(&store);
    let store = h.reopen(store);
    assert_eq!(snapshot(&store), committed);
    write(&store, |tx| tx.append_record(&record(5)));
}

/// SC-6: `T` threads each run `N` read-modify-write transactions over a counter and two rows;
/// the final counts are `T × N`, and no read sees a half-applied transaction.
pub fn sc06_serializability<H: Harness>(h: &H) {
    const T: u64 = 4;
    const N: u64 = 40;
    let store = h.fresh();
    write(&store, |tx| {
        tx.put_meta(&meta(0))?;
        tx.put_executor(&executor(g(0), None))?;
        tx.put_executor(&executor(g(1), None))
    });
    let done = AtomicBool::new(false);
    let finished = AtomicU64::new(0);
    std::thread::scope(|scope| {
        for _ in 0..T {
            scope.spawn(|| {
                let _finished = CountOnDrop(&finished);
                for _ in 0..N {
                    write(&store, |tx| {
                        let mut m = tx.meta()?.expect("meta");
                        m.next_seq += 1;
                        let mut a = tx.executor(&g(0))?.expect("row a");
                        let mut b = tx.executor(&g(1))?.expect("row b");
                        a.last_acquired = Some(a.last_acquired.unwrap_or(0) + 1);
                        b.last_acquired = Some(b.last_acquired.unwrap_or(0) + 1);
                        tx.put_meta(&m)?;
                        tx.put_executor(&a)?;
                        tx.put_executor(&b)
                    });
                }
            });
        }
        scope.spawn(|| {
            while !done.load(Ordering::SeqCst) {
                read(&store, |tx| {
                    let m = tx.meta()?.expect("meta");
                    let a = tx.executor(&g(0))?.expect("row a").last_acquired.unwrap_or(0);
                    let b = tx.executor(&g(1))?.expect("row b").last_acquired.unwrap_or(0);
                    assert!(a == b && m.next_seq == 3 + a, "a read saw a half-applied transaction");
                    Ok(())
                });
            }
        });
        // The reader stops once every writer has ended, normally or by a panic, which the
        // scope then reports.
        let _done = SetOnDrop(&done);
        while finished.load(Ordering::SeqCst) < T {
            std::thread::yield_now();
        }
    });
    let m = read(&store, |tx| tx.meta()).expect("meta");
    assert_eq!(m.next_seq, 3 + T * N);
    let a = read(&store, |tx| tx.executor(&g(0))).expect("row a");
    assert_eq!(a.last_acquired, Some(T * N));
}

/// SC-7: a read transaction running across concurrent writes returns values of one committed
/// state.
pub fn sc07_snapshot_reads<H: Harness>(h: &H) {
    let store = h.fresh();
    write(&store, |tx| {
        tx.put_executor(&executor(g(0), None))?;
        tx.put_executor(&executor(g(1), None))
    });
    let stop = AtomicBool::new(false);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let _stop = SetOnDrop(&stop);
            for i in 1..=200u64 {
                write(&store, |tx| {
                    tx.put_executor(&ExecutorRow { last_acquired: Some(i), ..executor(g(0), None) })?;
                    tx.put_executor(&ExecutorRow { last_acquired: Some(i), ..executor(g(1), None) })
                });
            }
        });
        while !stop.load(Ordering::SeqCst) {
            read(&store, |tx| {
                let a = tx.executor(&g(0))?.expect("a").last_acquired;
                std::thread::yield_now();
                let b = tx.executor(&g(1))?.expect("b").last_acquired;
                assert_eq!(a, b, "one read transaction saw two committed states");
                Ok(())
            });
        }
    });
}

/// SC-7a: a transaction started after a write returned `Ok` sees that write, from every thread.
pub fn sc07a_real_time_order<H: Harness>(h: &H) {
    const ROUNDS: u64 = 100;
    let store = h.fresh();
    write(&store, |tx| tx.put_meta(&meta(0)));
    let published = AtomicU64::new(0);
    let barrier = Barrier::new(3);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for round in 1..=ROUNDS {
                write(&store, |tx| tx.put_meta(&meta(round)));
                published.store(round, Ordering::SeqCst);
                barrier.wait();
                barrier.wait();
            }
        });
        for reader in 0..2 {
            let (store, published, barrier) = (&store, &published, &barrier);
            scope.spawn(move || {
                for _ in 1..=ROUNDS {
                    barrier.wait();
                    let returned = published.load(Ordering::SeqCst);
                    let seen = if reader == 0 {
                        read(store, |tx| Ok(tx.meta()?.expect("meta").generation))
                    } else {
                        write(store, |tx| Ok(tx.meta()?.expect("meta").generation))
                    };
                    assert!(seen >= returned, "saw generation {seen} after {returned} returned");
                    barrier.wait();
                }
            });
        }
    });
}

/// A store that runs every write twice: the first run is aborted after `f`, the second commits.
struct RetryOnce<'s, S>(&'s S);

#[derive(Debug)]
enum Retry {
    Inner(TestError),
    Forced,
}

impl From<StoreFault> for Retry {
    fn from(fault: StoreFault) -> Self {
        Retry::Inner(TestError::Store(fault))
    }
}

impl<S: Store> RetryOnce<'_, S> {
    fn write<T>(&self, mut f: impl FnMut(&mut S::Write<'_>) -> Result<T, TestError>) -> Outcome<T> {
        let first: Result<T, TxError<Retry>> = self.0.write(|tx| {
            f(tx).map_err(Retry::Inner)?;
            Err(Retry::Forced)
        });
        match first {
            Err(TxError::Aborted(Retry::Forced)) => self.0.write(f),
            Err(TxError::Aborted(Retry::Inner(error))) => Err(TxError::Aborted(error)),
            Err(other) => panic!("the first run must abort: {other:?}"),
            Ok(_) => unreachable!("the first run never returns Ok"),
        }
    }
}

/// SC-8: a re-executed `f` leaves only the last run's writes.
pub fn sc08_re_execution<H: Harness>(h: &H) {
    let store = h.fresh();
    populate(&store);
    let runs = AtomicU64::new(0);
    let retrying = RetryOnce(&store);
    let id = retrying
        .write(|tx| {
            let run = runs.fetch_add(1, Ordering::SeqCst);
            tx.put_meta(&meta(100 + run))?;
            tx.append_record(&record(4))?;
            Ok(tx.insert_input(&new_input(g(2)))?)
        })
        .expect("the second run commits");
    assert_eq!(runs.load(Ordering::SeqCst), 2);
    read(&store, |tx| {
        assert_eq!(tx.meta()?.map(|m| m.generation), Some(101), "the last run's meta");
        assert_eq!(tx.records(0, 10)?.len(), 4, "one record appended");
        assert_eq!(tx.pending_inputs(&g(2), 0)?.iter().map(|i| i.id).collect::<Vec<_>>(), vec![id]);
        Ok(())
    });
}

/// SC-9: the journal appends only at `journal_length + 1`, ranges, and truncates.
pub fn sc09_journal<H: Harness>(h: &H) {
    let store = h.fresh();
    for (index, ok) in [(0, false), (2, false), (1, true), (1, false), (3, false), (2, true), (3, true)] {
        let outcome: Outcome<()> = store.write(|tx| Ok(tx.append_record(&record(index))?));
        assert_eq!(outcome.is_ok(), ok, "append at {index}");
    }
    read(&store, |tx| {
        let indexes = |r: Vec<RecordRow>| r.into_iter().map(|r| r.index).collect::<Vec<_>>();
        assert_eq!(indexes(tx.records(1, 3)?), [1, 2, 3]);
        assert_eq!(indexes(tx.records(2, 2)?), [2]);
        assert_eq!(indexes(tx.records(2, 100)?), [2, 3]);
        assert_eq!(indexes(tx.records(0, u64::MAX)?), [1, 2, 3]);
        assert!(tx.records(3, 2)?.is_empty());
        assert!(tx.records(4, 9)?.is_empty());
        assert_eq!(tx.records(2, 2)?, vec![record(2)]);
        // A byte budget ends the answer with the record that reaches it, and never before one.
        for (budget, read) in
            [(0, &[1][..]), (1, &[1]), (5, &[1]), (6, &[1, 2]), (10, &[1, 2]), (11, &[1, 2, 3])]
        {
            assert_eq!(indexes(tx.records_within(1, 3, budget)?), read, "budget {budget}");
        }
        assert_eq!(indexes(tx.records_within(2, 3, 1)?), [2]);
        assert!(tx.records_within(4, 9, 1)?.is_empty());
        Ok(())
    });
    write(&store, |tx| tx.truncate_records(1));
    assert!(is_corrupt(&store.write(|tx| Ok::<_, TestError>(tx.append_record(&record(3))?))));
    write(&store, |tx| tx.append_record(&RecordRow { generation: 2, ..record(2) }));
    assert_eq!(
        read(&store, |tx| tx.records(0, 9)).iter().map(|r| (r.index, r.generation)).collect::<Vec<_>>(),
        [(1, 1), (2, 2)]
    );
    write(&store, |tx| tx.truncate_records(0));
    assert!(read(&store, |tx| tx.records(0, 9)).is_empty());
    write(&store, |tx| tx.append_record(&record(1)));
}

/// SC-10: `checkpoint_at_or_before` picks the greatest index `≤ i`, `last_checkpoint` the greatest;
/// `delete_checkpoints_after`.
pub fn sc10_checkpoints<H: Harness>(h: &H) {
    let store = h.fresh();
    write(&store, |tx| {
        for index in [3, 6, 9] {
            tx.put_checkpoint(&CheckpointRow { index, state: bytes(index as u8, 3) })?;
        }
        Ok(())
    });
    let picked = |i| read(&store, |tx| tx.checkpoint_at_or_before(i)).map(|c| c.index);
    let last = || read(&store, |tx| tx.last_checkpoint());
    assert_eq!(last(), Some(9));
    assert_eq!(
        [0, 2, 3, 5, 6, 8, 9, 100, u64::MAX].map(picked),
        [None, None, Some(3), Some(3), Some(6), Some(6), Some(9), Some(9), Some(9)]
    );
    assert_eq!(read(&store, |tx| tx.checkpoint_at_or_before(7)).map(|c| c.state), Some(bytes(6, 3)));
    write(&store, |tx| tx.delete_checkpoints_after(6));
    assert_eq!([5, 6, 100].map(picked), [Some(3), Some(6), Some(6)]);
    assert_eq!(last(), Some(6));
    write(&store, |tx| tx.delete_checkpoints_after(0));
    assert_eq!(picked(100), None);
    assert_eq!(last(), None);
}

/// SC-11: offer candidates: only executable executors without a right whose `not_before` is
/// absent or due, with or without `clear_due_delays`; ascending `(offer_key, cre)`, ties by
/// `cre`; `limit` respected.
pub fn sc11_offer_candidates<H: Harness>(h: &H) {
    let store = h.fresh();
    let delayed =
        |k, key, not_before| ExecutorRow { not_before: Some(not_before), ..executor(g(k), Some(key)) };
    write(&store, |tx| {
        tx.put_executor(&executor(g(0), Some(5)))?;
        tx.put_executor(&executor(g(1), Some(5)))?; // tie with g(0): ordered by cre
        tx.put_executor(&executor(g(10), Some(5)))?; // g(10) after g(1): canonical, not textual
        tx.put_executor(&executor(at(0, 1, 1), Some(5)))?; // at after gen
        tx.put_executor(&executor(g(2), Some(1)))?;
        tx.put_executor(&executor(g(3), None))?; // not executable
        tx.put_executor(&executor(g(4), Some(0)))?; // holds a right
        tx.put_right(&right(g(4), 1, "w", None))?;
        tx.put_executor(&delayed(5, 2, 100))?; // due at 100
        tx.put_executor(&delayed(6, 7, 200))?; // due at 200
        tx.put_right(&right(g(7), 2, "w", None))?; // right first, executor after
        tx.put_executor(&executor(g(7), Some(0)))
    });
    let offers = |now, limit| {
        read(&store, |tx| tx.offer_candidates(now, limit, None))
            .into_iter()
            .map(|e| e.cre)
            .collect::<Vec<_>>()
    };
    let undelayed = vec![g(2), g(0), g(1), g(10), at(0, 1, 1)];
    assert_eq!(offers(99, 100), undelayed);
    assert_eq!(offers(100, 100), vec![g(2), g(5), g(0), g(1), g(10), at(0, 1, 1)]);
    assert_eq!(offers(500, 100), vec![g(2), g(5), g(0), g(1), g(10), at(0, 1, 1), g(6)]);
    assert_eq!(offers(500, 3), vec![g(2), g(5), g(0)]);
    assert_eq!(offers(500, 0), Vec::<Cre>::new());
    write(&store, |tx| tx.clear_due_delays(150));
    let rows = read(&store, |tx| Ok((tx.executor(&g(5))?, tx.executor(&g(6))?)));
    assert_eq!((rows.0.and_then(|e| e.not_before), rows.1.and_then(|e| e.not_before)), (None, Some(200)));
    assert_eq!(offers(150, 100), vec![g(2), g(5), g(0), g(1), g(10), at(0, 1, 1)]);
    write(&store, |tx| {
        tx.delete_right(&g(4))?;
        tx.put_right(&right(g(2), 3, "w", None))?;
        tx.put_executor(&executor(g(0), None))
    });
    assert_eq!(offers(150, 100), vec![g(4), g(5), g(1), g(10), at(0, 1, 1)]);
    write(&store, |tx| tx.delete_all_rights());
    assert_eq!(offers(150, 100), vec![g(4), g(7), g(2), g(5), g(1), g(10), at(0, 1, 1)]);
    // An executor that holds a right stays hidden from offers when its row is rewritten, and when
    // it is deleted and written again in one transaction.
    write(&store, |tx| {
        tx.put_right(&right(g(4), 4, "w", None))?;
        tx.put_executor(&ExecutorRow { data: bytes(1, 2), ..executor(g(4), Some(0)) })
    });
    assert_eq!(offers(150, 100), vec![g(7), g(2), g(5), g(1), g(10), at(0, 1, 1)]);
    write(&store, |tx| {
        tx.delete_executor(&g(4))?;
        tx.put_executor(&executor(g(4), Some(0)))
    });
    assert_eq!(offers(150, 100), vec![g(7), g(2), g(5), g(1), g(10), at(0, 1, 1)]);
    write(&store, |tx| tx.delete_right(&g(4)));
    assert_eq!(offers(150, 100), vec![g(4), g(7), g(2), g(5), g(1), g(10), at(0, 1, 1)]);
    let executable = read(&store, |tx| tx.executable_executors());
    let mut sorted = executable.clone();
    sorted.sort();
    assert_eq!(executable, sorted);
    assert_eq!(executable.len(), 8);
    // With classes (engine.md §7.1): only executors of those classes, in the same order; an
    // executor without a class is never listed; delayed ones only when due.
    let store = h.fresh();
    let of = |k, key, class: Option<&str>| ExecutorRow {
        class: class.map(Into::into),
        ..executor(g(k), Some(key))
    };
    write(&store, |tx| {
        tx.put_executor(&of(0, 3, Some("a")))?;
        tx.put_executor(&of(1, 1, Some("b")))?;
        tx.put_executor(&of(2, 2, Some("a")))?;
        tx.put_executor(&of(3, 0, None))?;
        tx.put_executor(&ExecutorRow { not_before: Some(100), ..of(4, 0, Some("b")) })?;
        tx.put_executor(&ExecutorRow { executable: false, ..of(5, 0, Some("a")) })?;
        tx.put_executor(&of(6, 0, Some("a")))?;
        tx.put_right(&right(g(6), 9, "w", None))
    });
    let classed = |now, limit, classes: &[&str]| {
        let classes: Vec<String> = classes.iter().map(|c| (*c).into()).collect();
        read(&store, |tx| tx.offer_candidates(now, limit, Some(&classes)))
            .into_iter()
            .map(|e| e.cre)
            .collect::<Vec<_>>()
    };
    assert_eq!(classed(0, 10, &["a"]), vec![g(2), g(0)]);
    assert_eq!(classed(0, 10, &["a", "b"]), vec![g(1), g(2), g(0)]);
    assert_eq!(classed(100, 10, &["b", "a"]), vec![g(4), g(1), g(2), g(0)]);
    assert_eq!(classed(100, 2, &["a", "b", "a"]), vec![g(4), g(1)]);
    assert_eq!(classed(0, 10, &["c"]), Vec::<Cre>::new());
    assert_eq!(offers_all(&store), vec![g(3), g(1), g(2), g(0)]);
}

/// SC-12: `channels_of` returns channels owned at either end, both ends at once included;
/// `right_by_x`; `rights_of_worker`; `expired_rights`; `exposures` ascending by alias.
pub fn sc12_lookups<H: Harness>(h: &H) {
    let store = h.fresh();
    write(&store, |tx| {
        for k in 0..3 {
            tx.put_executor(&executor(g(k), None))?;
        }
        tx.put_channel(&channel(ChannelName::Init(0), g(0), g(1)))?;
        tx.put_channel(&channel(ChannelName::Init(1), g(1), g(0)))?;
        tx.put_channel(&channel(ChannelName::Init(2), g(0), g(0)))?;
        tx.put_channel(&channel(ChannelName::Alloc { x: 0, n: 0, i: 1 }, g(2), g(1)))?;
        tx.put_right(&right(g(0), 4, "w1", Some(10)))?;
        tx.put_right(&right(g(1), 5, "w2", Some(20)))?;
        tx.put_right(&right(g(2), 6, "w1", None))?;
        for (alias, k) in [("c", 0), ("a", 1), ("b", 2)] {
            tx.put_exposure(&Exposure { alias: alias.into(), cre: g(k) })?;
        }
        Ok(())
    });
    read(&store, |tx| {
        let listed: Vec<(String, Cre)> = tx.exposures()?.into_iter().map(|e| (e.alias, e.cre)).collect();
        assert_eq!(listed, [("a".into(), g(1)), ("b".into(), g(2)), ("c".into(), g(0))]);
        let names = |cre| -> Result<Vec<ChannelName>, StoreFault> {
            Ok(tx.channels_of(&cre)?.into_iter().map(|c| c.name).collect())
        };
        assert_eq!(names(g(0))?, [ChannelName::Init(0), ChannelName::Init(1), ChannelName::Init(2)]);
        assert_eq!(
            names(g(1))?,
            [ChannelName::Init(0), ChannelName::Init(1), ChannelName::Alloc { x: 0, n: 0, i: 1 }]
        );
        assert_eq!(names(g(2))?, [ChannelName::Alloc { x: 0, n: 0, i: 1 }]);
        assert!(names(g(3))?.is_empty());
        assert_eq!(tx.right_by_x(5)?.map(|r| r.cre), Some(g(1)));
        assert_eq!(tx.right_by_x(7)?, None);
        let workers = |w| -> Result<Vec<Cre>, StoreFault> {
            Ok(tx.rights_of_worker(w)?.into_iter().map(|r| r.cre).collect())
        };
        assert_eq!(workers("w1")?, [g(0), g(2)]);
        assert!(workers("w3")?.is_empty());
        let expired = |now| tx.expired_rights(now).map(|e| e.into_iter().collect::<BTreeSet<_>>());
        assert!(expired(9)?.is_empty());
        assert_eq!(expired(10)?, BTreeSet::from([(g(0), 4)]));
        assert_eq!(expired(u64::MAX >> 1)?, BTreeSet::from([(g(0), 4), (g(1), 5)]));
        // Arguments no stored value can have (2^63 or more) find nothing or bound nothing;
        // they are never a failure.
        assert_eq!(expired(u64::MAX)?, BTreeSet::from([(g(0), 4), (g(1), 5)]));
        assert_eq!(tx.right_by_x(1 << 63)?, None);
        assert_eq!(tx.receipt(1, u64::MAX)?, None);
        assert_eq!(tx.receipt(u64::MAX, 0)?, None);
        assert_eq!(tx.input(u64::MAX)?, None);
        assert!(tx.records(u64::MAX, u64::MAX)?.is_empty());
        assert!(tx.outputs(&g(0), u64::MAX, 10)?.is_empty());
        assert_eq!(
            tx.offer_candidates(u64::MAX, 10, None)?.len(),
            tx.offer_candidates(1 << 40, 10, None)?.len()
        );
        Ok(())
    });
}

/// SC-13: a duplicate receipt fails; a second right with the same `x` fails;
/// `insert_output_if_absent` keeps the first; a second alias for one executor fails.
pub fn sc13_uniqueness<H: Harness>(h: &H) {
    let store = h.fresh();
    populate(&store);
    let before = snapshot(&store);
    let fails = |f: &dyn Fn(&mut dyn WriteTx) -> Result<(), StoreFault>| {
        let outcome: Outcome<()> = store.write(|tx| Ok(f(tx)?));
        assert!(is_corrupt(&outcome), "{outcome:?}");
        assert_eq!(snapshot(&store), before);
    };
    fails(&|tx| tx.put_receipt(&Receipt { x: 1, n: 0, index: 3, generation: 0 }));
    fails(&|tx| tx.put_right(&right(g(0), 1, "w", None)));
    fails(&|tx| tx.put_exposure(&Exposure { alias: "b".into(), cre: g(0) }));
    write(&store, |tx| {
        assert!(!tx.insert_output_if_absent(&NewOutput { body: vec![0], ..new_output(g(0), "k") })?);
        assert!(tx.insert_output_if_absent(&new_output(g(1), "k"))?);
        Ok(())
    });
    assert_eq!(
        read(&store, |tx| tx.outputs(&g(0), 0, 10)).iter().map(|o| o.body.clone()).collect::<Vec<_>>(),
        [bytes(9, 4)]
    );
    // A right re-put for the same executor is an update, x included.
    write(&store, |tx| tx.put_right(&right(g(1), 11, "v", None)));
    assert_eq!(read(&store, |tx| tx.right_by_x(1)), None);
    assert_eq!(read(&store, |tx| tx.right_by_x(11)).map(|r| r.cre), Some(g(1)));
}

/// SC-14: `replace_resources` replaces every executor and channel and leaves rights, records,
/// receipts, checkpoints, exposures, inputs and outputs untouched.
pub fn sc14_replace_resources<H: Harness>(h: &H) {
    let store = h.fresh();
    populate(&store);
    let before = snapshot(&store);
    let executors = [executor(g(1), Some(1)), executor(g(8), Some(0))];
    let channels = [channel(ChannelName::Init(5), g(8), g(1))];
    write(&store, |tx| tx.replace_resources(&executors, &channels));
    let after = snapshot(&store);
    assert_eq!(after.executors, executors);
    assert_eq!(after.channels, channels);
    assert_eq!(
        (&after.meta, &after.rights, &after.records, &after.receipts, &after.checkpoints),
        (&before.meta, &before.rights, &before.records, &before.receipts, &before.checkpoints)
    );
    assert_eq!(
        (&after.exposures, &after.inputs, &after.outputs),
        (&before.exposures, &before.inputs, &before.outputs)
    );
    // g(1) still holds its right, so only g(8) is offered.
    assert_eq!(after.offers.iter().map(|e| e.cre).collect::<Vec<_>>(), [g(8)]);
    write(&store, |tx| tx.delete_all_rights());
    write(&store, |tx| tx.replace_resources(&[], &[]));
    let empty = snapshot(&store);
    assert!(empty.executors.is_empty() && empty.channels.is_empty() && empty.offers.is_empty());
}

/// SC-15: input ids and output `seq` increase across transactions and across reopen.
pub fn sc15_increasing_ids<H: Harness>(h: &H) {
    let store = h.fresh();
    let mut inputs = Vec::new();
    let mut seqs = Vec::new();
    let mut add = |store: &H::Store, round: u64| {
        let (a, b) =
            write(store, |tx| Ok((tx.insert_input(&new_input(g(0)))?, tx.insert_input(&new_input(g(1)))?)));
        inputs.extend([a, b]);
        write(store, |tx| {
            tx.insert_output_if_absent(&new_output(g(0), &format!("k{round}")))?;
            tx.insert_output_if_absent(&new_output(g(1), &format!("k{round}")))
        });
        // An aborted insert leaves no gap that is later visible out of order.
        let _: Outcome<()> = store.write(|tx| {
            tx.insert_input(&new_input(g(0)))?;
            Err(TestError::Abort)
        });
    };
    add(&store, 0);
    add(&store, 1);
    let store = h.reopen(store);
    add(&store, 2);
    for cre in [g(0), g(1)] {
        seqs.extend(read(&store, |tx| tx.outputs(&cre, 0, 100)).into_iter().map(|o| (o.seq, o.key)));
    }
    assert!(inputs.windows(2).all(|w| w[0] < w[1]), "input ids increase: {inputs:?}");
    let by_key = |k: &str| seqs.iter().filter(|(_, key)| key == k).map(|(s, _)| *s).collect::<Vec<_>>();
    let (k0, k1, k2) = (by_key("k0"), by_key("k1"), by_key("k2"));
    assert!(k0.iter().max() < k1.iter().min() && k1.iter().max() < k2.iter().min(), "{seqs:?}");
    let unique: BTreeSet<_> = seqs.iter().map(|(s, _)| *s).collect();
    assert_eq!(unique.len(), seqs.len());
    // Pagination by seq.
    let first = read(&store, |tx| tx.outputs(&g(0), 0, 2));
    assert_eq!(first.len(), 2);
    let rest = read(&store, |tx| tx.outputs(&g(0), first[1].seq, 100));
    assert_eq!(rest.len(), 1);
}

/// SC-16: forgetting (engine.md §3.7). `forget_records(h)` removes exactly the records `≤ h`;
/// with the horizon in Meta, appends continue after the journal and truncation works above it;
/// the checkpoint, receipt, input and output reclamations touch exactly their ranges.
pub fn sc16_forgetting<H: Harness>(h: &H) {
    let store = h.fresh();
    let indexes = |r: Vec<RecordRow>| r.into_iter().map(|r| r.index).collect::<Vec<_>>();
    write(&store, |tx| {
        for index in 1..=5 {
            tx.append_record(&record(index))?;
        }
        tx.put_meta(&Meta { journal_length: 5, horizon: 0, ..meta(0) })
    });
    write(&store, |tx| {
        tx.forget_records(3)?;
        tx.put_meta(&Meta { journal_length: 5, horizon: 3, ..meta(0) })
    });
    assert_eq!(read(&store, |tx| tx.meta()).map(|m| m.horizon), Some(3));
    assert_eq!(read(&store, |tx| tx.records(0, u64::MAX).map(indexes)), [4, 5]);
    assert!(read(&store, |tx| tx.records(1, 3)).is_empty());
    assert!(is_corrupt(&store.write(|tx| Ok::<_, TestError>(tx.append_record(&record(5))?))));
    write(&store, |tx| tx.append_record(&record(6)));
    // Truncation to the horizon, then appends from just above it.
    write(&store, |tx| tx.truncate_records(3));
    assert!(read(&store, |tx| tx.records(0, u64::MAX)).is_empty());
    assert!(is_corrupt(&store.write(|tx| Ok::<_, TestError>(tx.append_record(&record(3))?))));
    write(&store, |tx| tx.append_record(&RecordRow { generation: 2, ..record(4) }));
    assert_eq!(read(&store, |tx| tx.records(0, u64::MAX).map(indexes)), [4]);
    // Forgetting everything kept: appends continue after it.
    write(&store, |tx| {
        tx.forget_records(4)?;
        tx.put_meta(&Meta { journal_length: 4, horizon: 4, ..meta(0) })
    });
    assert!(read(&store, |tx| tx.records(0, u64::MAX)).is_empty());
    write(&store, |tx| tx.append_record(&record(5)));
    assert_eq!(read(&store, |tx| tx.records(0, u64::MAX).map(indexes)), [5]);

    // Checkpoints below an index.
    write(&store, |tx| {
        for index in [2, 4, 6] {
            tx.put_checkpoint(&CheckpointRow { index, state: bytes(index as u8, 3) })?;
        }
        tx.delete_checkpoints_before(4)
    });
    let picked = |i| read(&store, |tx| tx.checkpoint_at_or_before(i)).map(|c| c.index);
    assert_eq!([3, 4, 9].map(picked), [None, Some(4), Some(6)]);

    // Receipts below a right, and the least right with a receipt above an index.
    write(&store, |tx| {
        for (x, n, index) in [(1, 0, 2), (2, 0, 3), (2, 1, 5), (3, 0, 4)] {
            tx.put_receipt(&Receipt { x, n, index, generation: 1 })?;
        }
        Ok(())
    });
    assert_eq!(read(&store, |tx| tx.min_receipt_x_after(3)), Some(2));
    assert_eq!(read(&store, |tx| tx.min_receipt_x_after(4)), Some(2));
    assert_eq!(read(&store, |tx| tx.min_receipt_x_after(5)), None);
    write(&store, |tx| tx.delete_receipts_below(2));
    let receipts = |store: &H::Store| {
        read(store, |tx| {
            Ok([(1, 0), (2, 0), (2, 1), (3, 0)].map(|(x, n)| tx.receipt(x, n).ok().flatten().is_some()))
        })
    };
    assert_eq!(receipts(&store), [false, true, true, true]);

    // Inputs taken at or below an index; pending ones stay; ids never fall.
    let ids = write(&store, |tx| {
        let ids = [0, 1, 2, 3].map(|_| tx.insert_input(&new_input(g(0))));
        let ids = ids.into_iter().collect::<Result<Vec<_>, _>>()?;
        for (id, taken) in ids.iter().zip([Some(2), Some(5), None, Some(3)]) {
            let mut row = tx.input(*id)?.expect("inserted");
            row.taken = taken.map(|t| (t, 1));
            tx.put_input(&row)?;
        }
        Ok(ids)
    });
    assert_eq!(read(&store, |tx| tx.last_input_id()), ids[3]);
    write(&store, |tx| tx.delete_inputs_taken_through(3));
    let present = read(&store, |tx| {
        Ok(ids.iter().map(|id| tx.input(*id).ok().flatten().is_some()).collect::<Vec<_>>())
    });
    assert_eq!(present, [false, true, true, false]);
    assert_eq!(read(&store, |tx| tx.last_input_id()), ids[3]);
    let next = write(&store, |tx| tx.insert_input(&new_input(g(0))));
    assert!(next > ids[3]);

    // Outputs acknowledged through a seq: hidden, their keys still taken.
    let seqs = write(&store, |tx| {
        for key in ["a", "b", "c"] {
            tx.insert_output_if_absent(&new_output(g(0), key))?;
        }
        tx.insert_output_if_absent(&new_output(g(1), "a"))?;
        Ok(tx.outputs(&g(0), 0, 10)?.into_iter().map(|o| o.seq).collect::<Vec<_>>())
    });
    assert_eq!(write(&store, |tx| tx.ack_outputs_through(&g(0), seqs[1])), 2);
    assert_eq!(write(&store, |tx| tx.ack_outputs_through(&g(0), seqs[1])), 0);
    let keys =
        |cre| read(&store, |tx| tx.outputs(&cre, 0, 10)).into_iter().map(|o| o.key).collect::<Vec<_>>();
    assert_eq!(keys(g(0)), ["c"]);
    assert_eq!(keys(g(1)), ["a"]);
    assert!(!write(&store, |tx| tx.insert_output_if_absent(&new_output(g(0), "a"))));
    assert!(write(&store, |tx| tx.insert_output_if_absent(&new_output(g(0), "d"))));
    let store = h.reopen(store);
    assert_eq!(receipts(&store), [false, true, true, true]);
    assert_eq!(read(&store, |tx| tx.last_input_id()), next);
}

/// Generates one `#[test]` per conformance item for a harness expression.
#[macro_export]
macro_rules! store_conformance_tests {
    ($harness:expr) => {
        #[test]
        fn sc01_round_trip() {
            $crate::store_conformance::sc01_round_trip(&$harness)
        }
        #[test]
        fn sc02_read_your_writes() {
            $crate::store_conformance::sc02_read_your_writes(&$harness)
        }
        #[test]
        fn sc03_atomicity_on_abort() {
            $crate::store_conformance::sc03_atomicity_on_abort(&$harness)
        }
        #[test]
        fn sc04_atomicity_on_failure() {
            $crate::store_conformance::sc04_atomicity_on_failure(&$harness)
        }
        #[test]
        fn sc05_durability_across_reopen() {
            $crate::store_conformance::sc05_durability_across_reopen(&$harness)
        }
        #[test]
        fn sc06_serializability() {
            $crate::store_conformance::sc06_serializability(&$harness)
        }
        #[test]
        fn sc07_snapshot_reads() {
            $crate::store_conformance::sc07_snapshot_reads(&$harness)
        }
        #[test]
        fn sc07a_real_time_order() {
            $crate::store_conformance::sc07a_real_time_order(&$harness)
        }
        #[test]
        fn sc08_re_execution() {
            $crate::store_conformance::sc08_re_execution(&$harness)
        }
        #[test]
        fn sc09_journal() {
            $crate::store_conformance::sc09_journal(&$harness)
        }
        #[test]
        fn sc10_checkpoints() {
            $crate::store_conformance::sc10_checkpoints(&$harness)
        }
        #[test]
        fn sc11_offer_candidates() {
            $crate::store_conformance::sc11_offer_candidates(&$harness)
        }
        #[test]
        fn sc12_lookups() {
            $crate::store_conformance::sc12_lookups(&$harness)
        }
        #[test]
        fn sc13_uniqueness() {
            $crate::store_conformance::sc13_uniqueness(&$harness)
        }
        #[test]
        fn sc14_replace_resources() {
            $crate::store_conformance::sc14_replace_resources(&$harness)
        }
        #[test]
        fn sc15_increasing_ids() {
            $crate::store_conformance::sc15_increasing_ids(&$harness)
        }
        #[test]
        fn sc16_forgetting() {
            $crate::store_conformance::sc16_forgetting(&$harness)
        }
        #[test]
        fn sc17_credentials() {
            $crate::store_conformance::sc17_credentials(&$harness)
        }
        #[test]
        fn sc18_narrow_writes() {
            $crate::store_conformance::sc18_narrow_writes(&$harness)
        }
    };
}

/// SC-17: Worker credentials round-trip; they are found by name and by token digest, listed by
/// name, updated in place (disabled), and kept across a reopen; a second credential with the same
/// token digest fails; the rights of a credential are those acquired under it; restoring the
/// resources or ending every right leaves the credentials as they were.
pub fn sc17_credentials<H: Harness>(h: &H) {
    let store = h.fresh();
    populate(&store);
    let b = credential("b é", 22, Some(&["t1", "t2"]));
    write(&store, |tx| {
        tx.put_credential(&b)?;
        tx.put_right(&RightRow { credential: Some("b é".into()), ..right(g(2), 2, "b é/1", None) })?;
        tx.put_right(&right(g(0), 3, "w", None))
    });
    read(&store, |tx| {
        assert_eq!(tx.credential("b é")?, Some(b.clone()));
        assert_eq!(tx.credential("x")?, None);
        assert_eq!(tx.credential_by_token(&bytes(22, 32))?, Some(b.clone()));
        assert_eq!(tx.credential_by_token(&bytes(99, 32))?, None);
        let names: Vec<String> = tx.credentials()?.into_iter().map(|c| c.name).collect();
        assert_eq!(names, ["b é", "c"]);
        let of = |name: &str| -> Result<Vec<u64>, StoreFault> {
            Ok(tx.rights_of_credential(name)?.into_iter().map(|r| r.x).collect())
        };
        assert_eq!((of("c")?, of("b é")?, of("x")?), (vec![1], vec![2], vec![]));
        assert_eq!(tx.right(&g(0))?.and_then(|r| r.credential), None);
        Ok(())
    });
    // a second credential with the same token digest fails, and changes nothing
    let before = snapshot(&store);
    let outcome: Outcome<()> = store.write(|tx| Ok(tx.put_credential(&credential("e", 22, None))?));
    assert!(is_corrupt(&outcome), "{outcome:?}");
    assert_eq!(snapshot(&store), before);
    // disabled in place; resources replaced and rights ended leave the credentials
    let disabled = CredentialRow { disabled: Some(77), ..b.clone() };
    write(&store, |tx| {
        tx.put_credential(&disabled)?;
        tx.replace_resources(&[executor(g(9), Some(1))], &[])?;
        tx.delete_all_rights()
    });
    let store = h.reopen(store);
    read(&store, |tx| {
        assert_eq!(tx.credential("b é")?, Some(disabled.clone()));
        assert_eq!(tx.credential("c")?, Some(credential("c", 20, Some(&["t"]))));
        assert!(tx.rights_of_credential("c")?.is_empty());
        Ok(())
    });
}

/// SC-18: `put_offer` replaces the policy's metadata of a live executor and `renew_lease` the end
/// of one right's lease; each changes nothing else, whatever the row holds, and refuses what does
/// not exist.
pub fn sc18_narrow_writes<H: Harness>(h: &H) {
    let store = h.fresh();
    populate(&store);
    write(&store, |tx| tx.put_executor(&ExecutorRow { touched: true, ..full_executor(g(5)) }));
    write(&store, |tx| tx.put_right(&RightRow { lease_expires: None, ..right(g(5), 4, "v", None) }));
    let mut expected = snapshot(&store);

    for (cre, meta) in
        [(g(5), offer(8, Some(9), &[7, 0, 7])), (g(5), offer(0, None, &[])), (g(1), offer(3, None, &[1]))]
    {
        write(&store, |tx| tx.put_offer(&cre, &meta));
        let row = expected.executors.iter_mut().find(|e| e.cre == cre).expect("live");
        (row.offer_key, row.not_before, row.sched_state) = (Some(meta.key), meta.not_before, meta.state);
        assert_eq!(snapshot(&store), expected, "put_offer of {cre:?}");
    }
    for (cre, x, expires) in [(g(1), 1, 77), (g(1), 1, 3), (g(5), 4, 9)] {
        write(&store, |tx| {
            tx.renew_lease(&cre, x, expires)?;
            assert_eq!(tx.right(&cre)?.and_then(|r| r.lease_expires), Some(expires));
            Ok(())
        });
        let row = expected.rights.iter_mut().find(|r| r.cre == cre).expect("held");
        row.lease_expires = Some(expires);
        assert_eq!(snapshot(&store), expected, "renew_lease of {cre:?}");
    }
    assert_eq!(read(&store, |tx| tx.expired_rights(9)), vec![(g(1), 1), (g(5), 4)]);

    // not live; not held; held under another number
    let fails = |f: &dyn Fn(&mut dyn WriteTx) -> Result<(), StoreFault>| {
        let outcome: Outcome<()> = store.write(|tx| Ok(f(tx)?));
        assert!(is_corrupt(&outcome), "{outcome:?}");
        assert_eq!(snapshot(&store), expected);
    };
    fails(&|tx| tx.put_offer(&g(40), &offer(1, None, &[])));
    fails(&|tx| tx.renew_lease(&g(0), 1, 80));
    fails(&|tx| tx.renew_lease(&g(1), 2, 80));
}

fn offers_all<S: Store>(store: &S) -> Vec<Cre> {
    read(store, |tx| tx.offer_candidates(0, 100, None)).into_iter().map(|e| e.cre).collect()
}
