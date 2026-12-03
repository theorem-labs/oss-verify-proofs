(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzBmapLawsP GzGrantLaws.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzLoopNew.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.

  Hypothesis UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.

  Lemma acc_new : forall (st2 : PState) (LB LBL1 LBL2 : list block) (m2 : mem) (d1 d2 : DS) (g1 g2 : gzst),
    RHEAP st2 (LB ++ LBL2) m2 ->
    lbl_relS (DState.d_blocks d1) LBL1 -> lbl_relS (DState.d_blocks d2) LBL2 ->
    List.NoDup (map fst (DState.d_blocks d1)) -> List.NoDup (map fst (DState.d_blocks d2)) ->
    GzCallP.gz_ids_ok (DState.d_blocks d1) (DState.d_alloc_n d1) ->
     
    (forall b, In b (gz_blks g2) -> ~ In b (gz_blks g1) -> DState.d_alloc_n d1 <= Z.of_N b) ->
     
    (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e \/ (In x (gz_blks g1) /\ x <> gz_self g1)) ->
    forall (b : N) (k : block), In b (gz_blks g2) -> ~ In b (gz_blks g1) ->
      bmapS (DState.d_blocks d2) LBL2 b = Some k -> In k (LB ++ LBL1) ->
      exists x, In x (gz_blks g1) /\ x <> gz_self g1 /\ bmapS (DState.d_blocks d1) LBL1 x = Some k.
  Proof using LOOKUP NAMED UNKEPT.
    intros st2 LB LBL1 LBL2 m2 d1 d2 g1 g2 RH2 R1 R2 ND1 ND2 IDS FRESH DROPPED b k Ib Nb Lb Ik.
    destruct (UNKEPT st2 LB LBL1 LBL2 m2 d1 d2 b k RH2 R1 R2 ND2 IDS (FRESH b Ib Nb) Lb) as [NLB NK].
    apply in_app_or in Ik. destruct Ik as [Ik|Ik]; [exfalso; exact (NLB Ik)|].
    destruct (NAMED (DState.d_blocks d1) LBL1 k R1 ND1 Ik) as [y Ly].
    pose proof (LOOKUP (DState.d_blocks d1) LBL1 y k R1 Ly) as E.
    destruct (DROPPED y _ E) as [KEPT|[Iy Ny]].
    - exfalso. exact (NK y _ E KEPT Ly).
    - exists y. split; [exact Iy|]. split; [exact Ny| exact Ly].
  Qed.
End GzLoopNew.
