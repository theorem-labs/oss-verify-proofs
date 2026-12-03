(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchResolvedA GzipFetchIndexedA
  GzipFetchCopyA GzipDecompTraceA.
Local Open Scope Z_scope.

Theorem call {rc:runConstT} resv D :
  GzipFetchResolvedA.depth_ok D -> GzipFetchIndexedA.specification resv D.
Proof.
  intros enough. apply GzipFetchResolvedA.assemble;[exact enough|apply GzipDecompTraceA.listed|].
  apply GzipFetchCopyA.call. destruct enough as (_ & _ & deep & _).
  unfold GzStackDepthsSA.GZERROR_STACK_SA in *;lia.
Qed.
