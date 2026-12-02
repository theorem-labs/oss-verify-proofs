(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchResolvedA GzipGetsNativeFetchA.
Local Open Scope Z_scope.

Lemma depth : GzipFetchResolvedA.depth_ok (ARM_STACK_A-SA_DS_FRAME-GzipGetsNativeFetchA.frame_size).
Proof. vm_compute;repeat split;congruence. Qed.
