# Statement re-render fixtures

Captured from the repository with these commands, from its root. `<before>` is the commit of `main` that
`git log -1 --first-parent --format=%H --until=2026-11-27T15:09:16Z origin/main` prints, and `<after>` is the head of
pull request 2680 on 2026-11-27, its merge of `main` of that day, which renders every `Statements.v` again:

```sh
git show <before>:projects/zlib/checksum_fuzzer/Statements.v > tools/oft/tests/fixtures/statement-code/zlib-checksum_fuzzer-before.v
git show <after>:projects/zlib/checksum_fuzzer/Statements.v > tools/oft/tests/fixtures/statement-code/zlib-checksum_fuzzer-after.v
```

The Rust pair is the `Statements.v` of a Rust fuzz target at the same two commits, one of those that `git grep -l
'exits with status 79' <after> -- 'projects/*/*/Statements.v'` lists, with the names of its project and its fuzz
target replaced by `example_rs` and `example_target` (`sed -e 's/<project>/example_rs/g' -e
's/<fuzz target>/example_target/g'`), and with its version, its upstream commit and the words that say what its
harness reads taken out of the header comment, the same in both files: its project is held back from the release, so
nothing that names it stays in `tools/`.
The pair holds the Rust-specific `asan_ubsan_agrees` wording. Each pair has different Git blob ids and the same
`oft.rocq.code`. No committed `Statements.v` at `<before>` has a Python entry, so there is no Python pair.
