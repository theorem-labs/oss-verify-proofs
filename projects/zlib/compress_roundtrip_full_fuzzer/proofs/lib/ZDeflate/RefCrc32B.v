(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module names for the proof library of zlib/compress_roundtrip_full_fuzzer. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZChkCrc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ListFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import CrcBraid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import CrcRod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefCrcRod.
Import ListNotations.
Local Open Scope Z_scope.
Local Set Warnings "-abstract-large-number".
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ZDeflate Require Import RefCrc32Base.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section W.
Variable P : Z.
Hypothesis HP0 : 0 < P.

Local Ltac idx_range :=
  lazymatch goal with
  | |- 0 <= ?x mod 2 ^ 8 < 256 => pose proof (Z.mod_pos_bound x (2 ^ 8) ltac:(lia)); lia
  | |- 0 <= (?x mod 2 ^ 32) / ?m < 256 =>
      pose proof (Z.mod_pos_bound x (2 ^ 32) ltac:(lia));
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]
  end.

End W.
