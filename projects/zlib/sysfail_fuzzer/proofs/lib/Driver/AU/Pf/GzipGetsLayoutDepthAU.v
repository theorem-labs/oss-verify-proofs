(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchResolvedAU GzipGetsNativeFetchAU.
Local Open Scope Z_scope.

Lemma depth : GzipFetchResolvedAU.depth_ok (ARM_STACK_A-SAU_DS_FRAME-GzipGetsNativeFetchAU.frame_size-144).
Proof. vm_compute;repeat split;congruence. Qed.
