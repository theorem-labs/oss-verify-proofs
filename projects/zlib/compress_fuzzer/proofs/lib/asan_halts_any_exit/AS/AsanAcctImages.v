                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_compress_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition Asan_top : Z := 0x61a000%Z.
Lemma Asan_wx_nowrap : wx_segs_nowrap Tgt_compress_fuzzer_asan_loaded_segments.
Proof. apply wx_segs_nowrap_of_b. vm_compute. reflexivity. Qed.

