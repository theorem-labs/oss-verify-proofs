(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzBmapLawsP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section LkeepSeq.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

  Lemma gz_lkeep_trans : forall (d d1 d3 : DS) (LB1 LBL LBL1 LBL3 : list block) (st1 : PState) (m1 : mem),
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d1) LBL1 -> RHEAP st1 (LB1 ++ LBL1) m1 ->
    GzCallP.gz_lkeep bmapS d d1 LBL LBL1 -> GzCallP.gz_lkeep bmapS d1 d3 LBL1 LBL3 ->
    (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d3) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e) ->
    GzCallP.gz_lkeep bmapS d d3 LBL LBL3.
  Proof using BKEEP NODUP.
    intros d d1 d3 LB1 LBL LBL1 LBL3 st1 m1 R0 R1 RH LK1 LK2 MID x e k E0 E3 Lx.
    pose proof (MID x e E0 E3) as E1.
    pose proof (LK1 x e k E0 E1 Lx) as I1.
    pose proof (NODUP _ _ _ RH) as NDH. rewrite map_app in NDH. apply NoDup_app_remove_l in NDH.
    assert (EQ : ZHooksD.blk_lookup x (DState.d_blocks d1) = ZHooksD.blk_lookup x (DState.d_blocks d))
      by (rewrite E0, E1; reflexivity).
    pose proof (BKEEP _ _ _ _ x k R0 R1 NDH Lx EQ I1) as L1x.
    exact (LK2 x e k E1 E3 L1x).
  Qed.
End LkeepSeq.
