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
