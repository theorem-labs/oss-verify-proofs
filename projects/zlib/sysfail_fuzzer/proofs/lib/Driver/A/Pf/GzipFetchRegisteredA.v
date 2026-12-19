(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Spec Asan.
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchResolvedA GzipFetchIndexedA
  GzipFetchCopyA GzipDecompTraceA.
Local Open Scope Z_scope.

Theorem machine {rc:runConstT} resv D :
  GzipFetchResolvedA.depth_ok D -> GzipFetchIndexedA.specification resv D.
Proof.
  intros enough. apply GzipFetchResolvedA.assemble;[exact enough|apply GzipDecompTraceA.listed|].
  apply GzipFetchCopyA.call. destruct enough as (_ & _ & deep & _).
  unfold GzStackDepthsSA.GZERROR_STACK_SA in *;lia.
Qed.

Section Driver.
Context {rc : runConstT} (resv : list (Z * Z)) (D : Z).
Definition fetch_contract (enough : GzipFetchResolvedA.depth_ok D) :=
  GzipStage.Asan.lift_fetch resv D (fun _ => True) GzipFetchLayoutA.required (machine resv D enough).

Theorem call : GzipFetchResolvedA.depth_ok D -> GzipFetchIndexedA.specification resv D.
Proof.
  intro enough. exact (GzipStage.Asan.lower_fetch resv D (fun _ => True)
    GzipFetchLayoutA.required (fetch_contract enough)).
Qed.
End Driver.
