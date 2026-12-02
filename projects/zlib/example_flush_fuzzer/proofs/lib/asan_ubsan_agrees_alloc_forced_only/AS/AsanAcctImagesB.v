(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_example_flush_fuzzer_both.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition Asan_top : Z := 0x61c000%Z.
Lemma Asan_wx_nowrap : wx_segs_nowrap Tgt_example_flush_fuzzer_both_loaded_segments.
Proof. apply wx_segs_nowrap_of_b. vm_compute. reflexivity. Qed.

