(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzStateP GzFpResultP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzFpKeepS.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.

   
  Definition GZ_FP_KEEP_S : Prop :=
    forall (st' : PState) (d d' : DS) (LB LBL LBL' : list block) (m' : mem) (p : Z) (gc g2 : gzst) (X : Z -> Prop),
      RHEAP st' (LB ++ LBL') m' ->
      lbl_relS (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
      lbl_relS (DState.d_blocks d') LBL' -> List.NoDup (map fst (DState.d_blocks d')) ->
      (forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
      GzCallP.gz_bkeep d d' LBL X ->
      GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
      gz_self g2 = gz_self gc ->
      (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
      forall a, GzStateP.gzfp (bmapS (DState.d_blocks d') LBL') p g2 a ->
        GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p gc a \/ X a
        \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a.
End GzFpKeepS.

 
Lemma gz_fp_keep_S_of : forall RHEAP, GzFpResultP.GZ_FP_KEEP RHEAP -> GZ_FP_KEEP_S RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap.
Proof. intros RHEAP H. exact H. Qed.
