-- Takes a version-9 store back to version 8 (store-sqlite.md §4.8): what version 9 added is dropped.
DROP INDEX right_credential;
ALTER TABLE "right" DROP COLUMN credential;
DROP TABLE worker_credential_class;
DROP TABLE worker_credential;
PRAGMA user_version = 8;
