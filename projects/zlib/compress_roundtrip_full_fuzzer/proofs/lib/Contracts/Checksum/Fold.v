(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateLz.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: isolate the checksum folds from the compressor state. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZChecksum.
Import ListNotations.
Local Open Scope Z_scope.

Definition adler_csub (x : Z) : Z := if 65520 <? x then x - 65521 else x.
Definition adler32_len1 (adler c : Z) : Z :=
  let a := adler_csub (adler mod 2 ^ 16 + c) in
  let b := adler_csub (a + (adler mod 2 ^ 32) / 2 ^ 16) in
  Z.lor (b * 2 ^ 16) a.
Definition adler32_upd (adler : Z) (buf : list Z) : Z :=
  match buf with
  | [c] => adler32_len1 adler c
  | _ => adler32_model adler buf
  end.

Definition crc32_upd (crc : Z) (buf : list Z) : Z :=
  crc32_model (Z.land crc 4294967295) buf.
