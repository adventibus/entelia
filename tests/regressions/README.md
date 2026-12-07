# Regressions

Failing histories of the differential suite (`crates/entelia-store-sqlite/tests/differential`),
shrunk by proptest and saved in `differential.txt` (`verification.md` §4). Later runs replay every
saved history before new ones. Commit the file together with the fix.

A mutation run that fails also writes here; delete the file after such experiments.
