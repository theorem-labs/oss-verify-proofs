"""The archives of fixed commits that the tool tests read, for the rule, which reads no table: ARCHIVES holds the
size of each archive by its SHA-256, and ARCHIVE_SETS the archives of each set by its name, each archive named by its
SHA-256 and never by a commit. A test declares a set, never its members. A script beside the CI command writes this
file from this repository's table of fixed commits. Each entry is inside a marked block, which the release cut
removes, so every release ships the frame alone, which names no archive: this file is read by Starlark and by
Python's exec alike."""

ARCHIVES = {
}

ARCHIVE_SETS = {
}
