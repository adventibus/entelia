//! A Store that runs every transaction function twice: once in a transaction it then aborts, and
//! once for real (`verification.md` §4). SQLite runs a function exactly once, so without this the
//! Engine's safety under re-execution (`store.md` §3, guarantee 4) would never be exercised.

use entelia_engine::store::{Store, StoreFault, TxError};
use entelia_store_sqlite::{SqliteStore, SqliteTx};

pub struct Twice(pub SqliteStore);

impl Store for Twice {
    type Read<'a> = SqliteTx<'a>;
    type Write<'a> = SqliteTx<'a>;

    fn read<T, E: From<StoreFault>>(
        &self,
        mut f: impl FnMut(&Self::Read<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        let _ = self.0.read(|tx| {
            let _ = f(tx);
            Err::<(), E>(E::from(StoreFault::unavailable("rehearsal")))
        });
        self.0.read(f)
    }

    fn write<T, E: From<StoreFault>>(
        &self,
        mut f: impl FnMut(&mut Self::Write<'_>) -> Result<T, E>,
    ) -> Result<T, TxError<E>> {
        // The rehearsal's writes are discarded: the function's result is replaced by an error,
        // which aborts the transaction.
        let _ = self.0.write(|tx| {
            let _ = f(tx);
            Err::<(), E>(E::from(StoreFault::unavailable("rehearsal")))
        });
        self.0.write(f)
    }
}
