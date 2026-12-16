# Store fixtures

`pre-e02-v6.db` is a store written by `entelia-server` built at `49ce692` (schema 6, before E-02
gave checkpoints their index and digest), by `make-pre-e02.sh`:

```sh
make-pre-e02.sh <entelia-server at 49ce692> <empty dir> <repository> <python with the SDK's dependencies>
```

The counter example (`examples/python/counter.py`, three counters to 10), checkpoints every 10
records, a restore to 20 and a rerun (generation 1, 33 records), then `forget 12 1` and `verify`.
It holds the base checkpoint at the horizon 12 and checkpoints at 23 and 33, all in the old format;
the WAL was folded into the file afterwards. `tests/pre_e02.rs` opens copies of it.

`develop-v7.db` is a store written by `entelia-server` built at `72f87bd` (`develop` before E-10,
schema 7, no Worker credentials), by `make-develop-v7.sh`:

```sh
make-develop-v7.sh <entelia-server at 72f87bd> <empty dir> <repository> <python with the SDK's dependencies>
```

The counter example runs for about a second (its limit raised so the counters stay executable),
every right is revoked, and `gen:0` is acquired with the unrestricted token by the Worker `old`
with a lease of ten minutes; the server is killed and the WAL folded into the file. It holds
1 753 records and that one right. `tests/upgrade_8.rs` and `tests/credentials.rs` open copies
of it (`store-sqlite.md` §4.1, upgrade to versions 8 and 9).

`develop-v8.db` is a store written by `entelia-server` built at `b18ac76` (`develop` before Worker
credentials, schema 8: the row digests, no credentials), by the same script:

```sh
make-develop-v7.sh <entelia-server at b18ac76> <empty dir> <repository at b18ac76> <python with the SDK's dependencies>
```

It holds 545 records (a debug build, so fewer in its second) and the one right of `old`.
`tests/upgrade_9.rs` and `entelia-sqlite-faults/tests/operations.rs` open copies of it (upgrade to
version 9).

`to-version-8.sql` takes a store of this build back to version 8, for the tests that build an older
store from it.
