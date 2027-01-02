(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
Import ListNotations.

Section GzBmapLaws2.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.

   
  Definition GZ_BMAP_INJ : Prop :=
    forall (bl : list (N * (bptr * Z))) (LBL : list block) (x y : N) (k : block),
      lbl_relS bl LBL -> List.NoDup (map fst bl) -> List.NoDup (map blk_id LBL) ->
      bmapS bl LBL x = Some k -> bmapS bl LBL y = Some k -> x = y.
End GzBmapLaws2.



Lemma bmap_inj_inst : GZ_BMAP_INJ LibBlkMap.lbl_rel LibBlkMap.bmap.
Proof.
  unfold GZ_BMAP_INJ.
  induction bl as [|[b' [q n]] bl IH]; intros LBL x y k R ND NDL Hx Hy; [destruct LBL; discriminate Hx |].
  destruct LBL as [|blk LBL]; [destruct R|].
  destruct R as (_ & _ & R').
  inversion ND as [|? ? _ ND']; subst. inversion NDL as [|? ? NIL NDL']; subst.
  revert Hx Hy. cbn [LibBlkMap.bmap].
  destruct (N.eqb b' x) eqn:Ex; destruct (N.eqb b' y) eqn:Ey; intros Hx Hy.
  - apply N.eqb_eq in Ex, Ey. congruence.
  - injection Hx as <-. exfalso. apply NIL. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ Hy).
  - injection Hy as <-. exfalso. apply NIL. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ Hx).
  - exact (IH LBL x y k R' ND' NDL' Hx Hy).
Qed.
