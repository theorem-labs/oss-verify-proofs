# The record-form fixture of test_generate.py

Three `Distribution.v` files in the record form, the second form `tools/oft/claims.py` reads (`claims.distribution_form`
with `record=True`, for a model whose `Fs.Fs` is a record), each with the distribution block of its fuzz target's
`harness.yaml`. `DistributionBody.test_the_record_form_files_pass` in `test_generate.py` passes each pair to
`claims.distribution_body_error`, which must accept it.

`<unit>/Distribution.v` is `projects/<unit>/Distribution.v` as `main` held it when these fixtures were made
(2026-11-26), with the same four changes in each of the three units, and no other:

- the line `Definition fs0 : Fs.Fs := [(path, [])].` becomes three lines: the comment
  `(** argv[1] stays relative; file_core writes the corresponding absolute key. *)`,
  `Definition fs0 := fst (Fs.migrate_image Fs.default_cwd []).` and
  `Definition input_key := Fs.legacy_abs Fs.default_cwd path.`;
- the payload `file_geometric_prefix_argv1 hdr p prog envp0 fs0 path stdin0 p_nonneg p_le_1` becomes
  `file_geometric_prefix hdr p (path_argv prog path) envp0 fs0 input_key stdin0 p_nonneg p_le_1`;
- in both argv-arity entries, `file_core [prog] ...` and `file_core [prog; path; [Z_to_bv 8 120]] ...`,
  `envp0 fs0 path stdin0 []` becomes `envp0 fs0 input_key stdin0 []`;
- the missing-file entry `(mkFinCore (path_argv prog path) envp0 [] stdin0, m_missing_file)` becomes
  `(mkFinCore (path_argv prog path) envp0 fs0 stdin0, m_missing_file)`.

`<unit>/distribution.yaml` is the `distribution:` block of `projects/<unit>/harness.yaml` as `main` held it then,
alone, under its key `distribution`, written with `yamlio.dump`; `yamlio.load_file` reads it back as that block.

| file | bytes | sha256 |
|---|---|---|
| `openssl/client/Distribution.v` | 5524 | `cd46821024c7eee47e29824049f2d0772d1bb025464eab0de76a1ddf8e895db9` |
| `openssl/client/distribution.yaml` | 323 | `a27e811124ee6c297034da311f51923692ee519a38b4a71fff5ceef64ae2f655` |
| `zlib/compress_roundtrip_full_fuzzer/Distribution.v` | 5754 | `a08687ed59d50f09244b11aec1d869e3280e464d01c09b6ea386b1db69e6d01d` |
| `zlib/compress_roundtrip_full_fuzzer/distribution.yaml` | 329 | `c0e755c26e2321461d9839dcdd05025671fbac7fc94f9d39f9b52d96e8784df3` |
| `zlib/minigzip_fuzzer/Distribution.v` | 5479 | `cb83164021347fed2617ad3f6c1166e19b91206397ee828243b108306122d2e0` |
| `zlib/minigzip_fuzzer/distribution.yaml` | 314 | `8b78eeb2a1064f2a025fcd60a25d767849598b4d0c93d528fe6c61ce35d1f3af` |
