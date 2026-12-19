(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Spec Combined.
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchResolvedAU GzipFetchIndexedAU
  GzipFetchCopyAU GzipDecompTraceAU.
Local Open Scope Z_scope.

Theorem machine {rc:runConstT} resv D :
  GzipFetchResolvedAU.depth_ok D -> GzipFetchIndexedAU.specification resv D.
Proof.
  intros enough. apply GzipFetchResolvedAU.assemble;[exact enough|apply GzipDecompTraceAU.listed|].
  apply GzipFetchCopyAU.call. destruct enough as (_ & _ & deep & _).
  unfold GzStackDepthsSA.GZERROR_STACK_SA in *;lia.
Qed.

Section Driver.
Context {rc : runConstT} (resv : list (Z * Z)) (D : Z).
Definition fetch_contract (enough : GzipFetchResolvedAU.depth_ok D) :=
  GzipStage.Combined.lift_fetch resv D (fun _ => True) GzipFetchLayoutAU.required (machine resv D enough).

Theorem call : GzipFetchResolvedAU.depth_ok D -> GzipFetchIndexedAU.specification resv D.
Proof.
  intro enough. exact (GzipStage.Combined.lower_fetch resv D (fun _ => True)
    GzipFetchLayoutAU.required (fetch_contract enough)).
Qed.
End Driver.
