# Engine kernel measurements

What the restructured Engine costs against the one before it (`plans/engine-sdk-sel.md` §2.11): the
Engine at `67efaef` ("before") and this one ("after"), by the same programs on the same machine
(AMD Ryzen 7 9700X, 8 cores, NVMe, ext4, Linux), December 2026.

```
cargo run --release -p entelia-store-sqlite --example measure -- 7 8 9
cargo run --release -p entelia-server --example commit_answers
```

Each figure is the median of three runs, taken in turn (before, between, after, before, …) with no
other heavy job. The load average was 3 to 4 at the start and end of each run, desktop and measurement
included. One cell of section 3 takes 1.5 s and the disk's syncs vary, so single cells differ by
10 to 20 % between runs of one build and now and then by half; only what holds along a whole group of
rows means something.

## 1. Offered acquire among n idle exposed executors

Store in memory; p50 / p99 in ms. "An executor": one plain executor can be offered. "Nothing": none.

| n, answer | before | after |
|---|---|---|
| 100, an executor | 0.60 / 0.87 | 0.04 / 0.07 |
| 100, nothing | 0.53 / 0.76 | 0.01 / 0.01 |
| 1000, an executor | 5.11 / 5.59 | 0.05 / 0.08 |
| 1000, nothing | 4.98 / 5.40 | 0.01 / 0.01 |
| 10000, an executor | 50.82 / 52.95 | 0.09 / 0.10 |
| 10000, nothing | 50.41 / 53.01 | 0.03 / 0.03 |

The time no longer grows with the exposed executors: an acquire reads one row of the index of those
whose time has come. The rest at 10,000 is the larger index.

## 2. n delays due at once

File store; the first acquire, which clears them all, and the next ones' p50, in ms.

| n | before | after |
|---|---|---|
| 100 | 1.5 / 1.3 | 1.3 / 1.1 |
| 1000 | 3.4 / 1.2 | 2.6 / 1.1 |
| 10000 | 12.6 / 1.4 | 13.1 / 1.2 |

Clearing 10,000 in one acquire holds the writer for about 13 ms, as long as a dozen syncs, as before. It
is kept. It happens once for each delay, not once for each acquire.

## 3. Commits

File store, `synchronous = FULL`, 1 000 executors in a ring; each commit reads what arrived, computes
and writes one message. "Between" is the Engine before with only the statement cache enlarged (below).

| Workers | Engines | commits per activation | commits/s before | between | after | CPU µs/commit before | between | after | p50 / p95 / p99 ms before | after | KiB written/commit before | after |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 1 | 1 | 277 | 288 | 290 | 721 | 556 | 531 | 1.2 / 1.3 / 2.5 | 1.2 / 1.3 / 2.4 | 177 | 177 |
| 1 | 1 | 4 | 554 | 574 | 568 | 349 | 301 | 305 | 1.2 / 1.3 / 2.5 | 1.2 / 1.3 / 2.4 | 100 | 100 |
| 1 | 1 | 16 | 762 | 762 | 750 | 217 | 217 | 238 | 1.1 / 1.3 / 2.4 | 1.1 / 1.3 / 2.4 | 82 | 81 |
| 1 | 1 | 64 | 835 | 825 | 815 | 203 | 203 | 227 | 1.1 / 1.2 / 2.4 | 1.1 / 1.3 / 2.4 | 77 | 77 |
| 4 | 1 | 1 | 780 | 855 | 886 | 640 | 553 | 481 | 1.7 / 2.0 / 2.8 | 1.6 / 2.0 / 2.9 | 51 | 51 |
| 4 | 1 | 4 | 1572 | 1703 | 1665 | 372 | 312 | 318 | 1.6 / 1.9 / 2.9 | 1.6 / 2.0 / 3.0 | 32 | 32 |
| 4 | 1 | 16 | 2182 | 1022 | 2333 | 276 | 286 | 227 | 1.6 / 1.8 / 2.8 | 1.5 / 1.8 / 2.8 | 26 | 26 |
| 4 | 1 | 64 | 2367 | 2351 | 2452 | 257 | 254 | 237 | 1.6 / 1.9 / 2.9 | 1.5 / 1.9 / 2.8 | 24 | 24 |
| 16 | 1 | 1 | 1240 | 1524 | 1643 | 771 | 632 | 558 | 4.2 / 6.2 / 9.1 | 3.7 / 4.5 / 5.2 | 22 | 22 |
| 16 | 1 | 4 | 2821 | 2847 | 2777 | 386 | 409 | 412 | 3.6 / 4.7 / 5.7 | 3.9 / 4.8 / 5.9 | 13 | 12 |
| 16 | 1 | 16 | 3438 | 3645 | 3373 | 305 | 353 | 377 | 4.0 / 5.0 / 6.2 | 4.1 / 5.0 / 7.6 | 10 | 10 |
| 16 | 1 | 64 | 4255 | 4576 | 3998 | 293 | 264 | 312 | 3.5 / 4.5 / 5.2 | 3.7 / 4.8 / 5.7 | 10 | 10 |
| 64 | 1 | 1 | 1478 | 1920 | 1908 | 717 | 590 | 585 | 16.8 / 26.4 / 32.1 | 13.2 / 20.6 / 25.7 | 15 | 15 |
| 64 | 1 | 4 | 3116 | 3280 | 3023 | 402 | 413 | 442 | 14.3 / 21.9 / 26.4 | 14.9 / 22.7 / 27.4 | 8 | 8 |
| 64 | 1 | 16 | 4554 | 4391 | 3858 | 302 | 335 | 374 | 12.0 / 19.2 / 23.4 | 14.7 / 22.3 / 27.0 | 7 | 7 |
| 64 | 1 | 64 | 4448 | 5093 | 5041 | 309 | 291 | 283 | 13.6 / 21.4 / 25.6 | 11.9 / 19.1 / 23.1 | 8 | 8 |
| 1 | 3 | 1 | 276 | 295 | 293 | 747 | 497 | 500 | 1.2 / 1.4 / 2.5 | 1.1 / 1.3 / 2.5 | 178 | 178 |
| 1 | 3 | 4 | 558 | 582 | 566 | 303 | 263 | 317 | 1.1 / 1.3 / 2.4 | 1.1 / 1.3 / 2.4 | 100 | 100 |
| 1 | 3 | 16 | 750 | 760 | 748 | 208 | 226 | 246 | 1.1 / 1.3 / 2.4 | 1.1 / 1.3 / 2.4 | 81 | 81 |
| 1 | 3 | 64 | 843 | 829 | 817 | 188 | 203 | 219 | 1.1 / 1.3 / 2.4 | 1.1 / 1.3 / 2.4 | 77 | 77 |
| 4 | 3 | 1 | 265 | 480 | 477 | 673 | 523 | 538 | 1.2 / 1.4 / 2.5 | 1.3 / 1.5 / 2.6 | 177 | 94 |
| 4 | 3 | 4 | 899 | 529 | 575 | 314 | 280 | 283 | 1.2 / 1.4 / 2.6 | 1.1 / 1.3 / 2.4 | 57 | 100 |
| 4 | 3 | 16 | 716 | 744 | 1146 | 217 | 252 | 231 | 1.1 / 1.4 / 2.5 | 1.2 / 1.5 / 2.5 | 80 | 55 |
| 4 | 3 | 64 | 953 | 936 | 885 | 195 | 213 | 213 | 1.2 / 1.4 / 2.5 | 1.2 / 2.1 / 4.3 | 61 | 65 |
| 16 | 3 | 1 | 930 | 1054 | 964 | 598 | 464 | 545 | 1.9 / 2.3 / 3.8 | 2.1 / 2.5 / 3.6 | 38 | 38 |
| 16 | 3 | 4 | 1904 | 1983 | 1774 | 323 | 313 | 340 | 1.8 / 2.6 / 6.1 | 1.8 / 2.3 / 3.5 | 26 | 26 |
| 16 | 3 | 16 | 2558 | 2605 | 2639 | 237 | 262 | 260 | 1.7 / 2.2 / 3.0 | 1.8 / 2.5 / 3.3 | 21 | 20 |
| 16 | 3 | 64 | 2694 | 2854 | 2694 | 220 | 242 | 257 | 1.7 / 2.1 / 3.0 | 1.8 / 2.3 / 3.4 | 19 | 20 |
| 64 | 3 | 1 | 1387 | 1753 | 1436 | 671 | 538 | 675 | 5.1 / 8.8 / 10.2 | 5.0 / 8.8 / 9.6 | 19 | 19 |
| 64 | 3 | 4 | 2923 | 3010 | 2690 | 380 | 391 | 440 | 4.3 / 6.7 / 11.3 | 5.0 / 8.7 / 9.9 | 11 | 11 |
| 64 | 3 | 16 | 3671 | 4045 | 3459 | 341 | 302 | 366 | 4.7 / 7.2 / 9.8 | 5.2 / 8.4 / 9.9 | 8 | 9 |
| 64 | 3 | 64 | 4047 | 4774 | 3765 | 333 | 265 | 352 | 4.8 / 6.7 / 9.2 | 5.2 / 8.5 / 22.1 | 9 | 9 |

- **The statement cache.** SQLite statements are prepared once and kept, 16 by default, and a commit
  used about that many. The first measurement of the new Engine, whose commit uses a few more, gave
  up to 40 % fewer commits/s with 64 Workers: every statement was prepared again every time. The
  cache now holds 128, more than the store has. The "between" column shows that gain alone.
- **Against "before"**: with one commit in each activation, up to a third more commits/s and a
  quarter less CPU; otherwise the same within the spread.
- **Against "between"**: the new Engine was 7 to 10 % slower, 10 to 30 µs more CPU a commit. For each
  executor a commit touches, the Scheduler's facts were read: its exposure, and the number of its
  pending inputs. The number matters only for an exposed executor and is now read only for one. With
  that alone the difference is gone (store in memory, 400 ms a cell, six rounds of all builds in turn;
  commits/s against "between", geometric mean over 1, 4, 16 and 64 Workers):

  | Engines | commits per activation | as in the table above | now | now against "before" |
  |---|---|---|---|---|
  | 1 | 1 | 0.92 | 1.03 | 1.50 |
  | 1 | 4 | 0.94 | 1.01 | 1.23 |
  | 1 | 16 | 0.93 | 1.01 | 1.07 |
  | 1 | 64 | 0.91 | 1.00 | 1.03 |
  | 3 | 1 | 0.91 | 0.98 | 1.54 |
  | 3 | 4 | 0.93 | 1.02 | 1.32 |
  | 3 | 16 | 0.91 | 0.96 | 1.02 |
  | 3 | 64 | 0.93 | 1.00 | 1.00 |

- **Bytes written** are the same.
- Rows with 4 Workers on 3 Engines, and some others on 3 Engines, vary by a factor of two in every
  build; probably because writers of different Engines wait for SQLite's lock by sleeping.

## 4. The view in a commit's answer

Store in memory, so no sync is in the commit; p50. The execution is one `comp` with the same data. The
answer is the JSON of `api.md` §3.2, and its encoding is outside every transaction.

| where the view is large | view | answer KiB | view's share | commit ms | encoding ms |
|---|---|---|---|---|---|
| data | 0.1 KiB | 0.3 | 79 % | 0.03 | 0.00 |
| data | 1 KiB | 1.5 | 96 % | 0.04 | 0.00 |
| data | 10 KiB | 13.7 | 100 % | 0.08 | 0.01 |
| data | 100 KiB | 135.8 | 100 % | 0.56 | 0.12 |
| data | 1024 KiB | 1389.1 | 100 % | 6.40 | 1.26 |
| messages not read | 0.1 KiB | 0.3 | 79 % | 0.04 | 0.00 |
| messages not read | 1 KiB | 1.5 | 96 % | 0.04 | 0.00 |
| messages not read | 10 KiB | 13.7 | 100 % | 0.06 | 0.01 |
| messages not read | 100 KiB | 135.8 | 100 % | 0.26 | 0.13 |
| messages not read | 1024 KiB | 1389.1 | 100 % | 2.32 | 1.34 |

The view is nearly the whole answer from 1 KiB on, and base64 adds a third. Up to 10 KiB it costs
about 0.01 ms against a sync of 1 ms or more. At 1 MiB the encoding is 1.3 ms and 1.4 MiB go over the
network with each commit, whatever little the commit changed. The API is as it was; these are the
figures for deciding whether large views deserve another form.

## The limit for 16 Workers and one Engine (2026-12-18)

Builds between the one the limits were first checked with (`e0b593a`) and this branch, 16 Workers, one Engine, median of five
runs, in activations/s (limit 1 701):

| Build | Rate |
|---|---|
| `e0b593a` | 1 890 |
| `7b69c30` | 1 860 |
| `d797064` (schema 9: the integrity of the rows that decide access) | **1 149** |
| `67efaef` (before the kernel) | 1 154 |
| `8e9be46` (the kernel) | 1 495 |
| `25938f6` (a kept statement is compiled once) | **2 090 to 2 100** |

**Cause.** SQLite compiled three kept statements again for nearly every new bound value. `d797064` made one of them so: the right is
read with its executor's row, 1 999 of 2 000 times compiled again. The other two, an executor's channels and the offered page, were so
before. Samples of the CPU: 32 % in `sqlite3Reprepare`, against 11 % in `7b69c30`. The disk was not the limit.

**Fix.** `SQLITE_DBCONFIG_ENABLE_QPSG` on each connection (`store-sqlite.md` §2). No check, digest or query changed.

**One Worker is at the disk's noise.** An activation waits for three syncs, one after another. Three whole checks of the fixed build gave 313, 292
and **271** (limit 273: that check failed); the original build gave 253 and 300. In eight longer runs in turn the fixed build gave 314 to
316 and `7b69c30` 300 or 301. A probe that only writes and syncs, with no Engine, has the same two levels (p95 0.98 ms, or 2.2 ms and
more). The limit stays; the final check needs a quiet disk.
