(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchResolvedAU GzipFetchIndexedAU
  GzipFetchCopyAU GzipDecompTraceAU.
Local Open Scope Z_scope.

Theorem call {rc:runConstT} resv D :
  GzipFetchResolvedAU.depth_ok D -> GzipFetchIndexedAU.specification resv D.
Proof.
  intros enough. apply GzipFetchResolvedAU.assemble;[exact enough|apply GzipDecompTraceAU.listed|].
  apply GzipFetchCopyAU.call. destruct enough as (_ & _ & deep & _).
  unfold GzStackDepthsSA.GZERROR_STACK_SA in *;lia.
Qed.
