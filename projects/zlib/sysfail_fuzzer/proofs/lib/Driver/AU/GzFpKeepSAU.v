(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA LibBlkMapKeepA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 

 
Definition FPK_A_core : Prop :=
  forall (d d' : DSA) (LB LBL LBL' : list ablk3) (p : Z) (gc g2 : gzst) (X : Z -> Prop),
    (forall (k1 k2 : ablk3) (a : Z), In k1 (LB ++ LBL') -> In k2 (LB ++ LBL') ->
       LibBlkMapA.ab3_addr k1 <= a < LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 ->
       LibBlkMapA.ab3_addr k2 <= a < LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2 -> k1 = k2) ->
    List.NoDup (map (fun k : ablk3 => fst (fst k)) (LB ++ LBL')) ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    LibBlkMapA.lbl_relA (DState.d_blocks d') LBL' -> List.NoDup (map fst (DState.d_blocks d')) ->
    (forall k, In k LBL -> In k LBL'
       \/ (forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> X a)) ->
    GzCallAU.gz_bkeepA d d' LBL X -> GzCallAU.gz_ids_okA (DState.d_blocks d) (DState.d_alloc_n d) ->
    gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    forall a, GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d') LBL') p g2 a ->
      GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p gc a \/ X a
      \/ ~ LibBlkMapA.in_ablk3 (LB ++ LBL) a.

Section FpKeepA.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.

   
  Definition GZA_AHEAP_PTR_NODUP : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem),
      AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> List.NoDup (map (fun k : ablk3 => fst (fst k)) (LB ++ LBL)).

   
  Definition FPK_A : Prop :=
    forall (L : alayout) (RNG' : footprint) (s' : astateA) (d d' : DSA) (LB LBL LBL' : list ablk3) (FK : list ablock)
      (m' : mem) (p : Z) (gc g2 : gzst) (X : Z -> Prop),
      AHEAPS L RNG' s' (GzCallAU.gz_blocksA LB LBL' FK) m' ->
      LibBlkMapA.lbl_relA (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
      LibBlkMapA.lbl_relA (DState.d_blocks d') LBL' -> List.NoDup (map fst (DState.d_blocks d')) ->
      (forall k, In k LBL -> In k LBL'
         \/ (forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> X a)) ->
      GzCallAU.gz_bkeepA d d' LBL X -> GzCallAU.gz_ids_okA (DState.d_blocks d) (DState.d_alloc_n d) ->
      gz_self g2 = gz_self gc ->
      (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
      forall a, GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d') LBL') p g2 a ->
        GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p gc a \/ X a
        \/ ~ LibBlkMapA.in_ablk3 (LB ++ LBL) a.
End FpKeepA.

 

Lemma in_ablk3_dec : forall (L : list ablk3) (a : Z), {LibBlkMapA.in_ablk3 L a} + {~ LibBlkMapA.in_ablk3 L a}.
Proof.
  induction L as [|k L IH]; intros a.
  - right. intros (k & [] & _).
  - destruct (IH a) as [H|H].
    + left. destruct H as (k' & Hk & Hr). exists k'. split; [right; exact Hk| exact Hr].
    + destruct (Z_le_dec (LibBlkMapA.ab3_addr k) a) as [H1|H1];
        [destruct (Z_lt_dec a (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)) as [H2|H2]|].
      * left. exists k. split; [left; reflexivity| lia].
      * right. intros (k' & [<-|Hk] & Hr); [lia| exact (H (ex_intro _ k' (conj Hk Hr)))].
      * right. intros (k' & [<-|Hk] & Hr); [lia| exact (H (ex_intro _ k' (conj Hk Hr)))].
Qed.

Lemma nodup_map_app_neqA : forall {A B} (f : A -> B) (L1 L2 : list A) x y,
  List.NoDup (map f (L1 ++ L2)) -> In x L1 -> In y L2 -> f x <> f y.
Proof.
  intros A B f L1 L2 x y ND Hx Hy E. rewrite map_app in ND.
  induction L1 as [|z L1 IH]; [contradiction|].
  cbn [map app] in ND. inversion ND as [|w l Hn ND1 Ew]; subst.
  destruct Hx as [<-|Hx].
  - apply Hn. apply in_or_app. right. rewrite E. apply in_map. exact Hy.
  - exact (IH ND1 Hx).
Qed.

Lemma bmapA_key : forall bl (LBL : list ablk3) x k, LibBlkMapA.bmapA bl LBL x = Some k -> In x (map fst bl).
Proof.
  induction bl as [|[b' e] bl IH]; intros LBL x k H; [discriminate|].
  cbn [LibBlkMapA.bmapA] in H. destruct LBL as [|blk LBL']; [discriminate|].
  destruct (N.eqb_spec b' x) as [E|E]; [left; exact E| right; exact (IH LBL' x k H)].
Qed.

Lemma bmapA_named : forall bl (LBL : list ablk3) k, LibBlkMapA.lbl_relA bl LBL -> List.NoDup (map fst bl) -> In k LBL ->
  exists x, LibBlkMapA.bmapA bl LBL x = Some k.
Proof.
  induction bl as [|[b' [q n]] bl IH]; intros LBL k HR ND Hk.
  - cbn in HR. destruct LBL; [contradiction| contradiction].
  - destruct LBL as [|blk LBL']; [contradiction|]. cbn in HR. destruct HR as (_ & _ & HR).
    cbn [map fst] in ND. inversion ND as [|w l Hn ND1 Ew]; subst.
    destruct Hk as [<-|Hk].
    + exists b'. cbn [LibBlkMapA.bmapA]. rewrite N.eqb_refl. reflexivity.
    + destruct (IH LBL' k HR ND1 Hk) as (x & Ex). exists x. cbn [LibBlkMapA.bmapA].
      destruct (N.eqb_spec b' x) as [E|E]; [| exact Ex].
      exfalso. apply Hn. subst x. exact (bmapA_key bl LBL' b' k Ex).
Qed.

Lemma bmapA_inj : forall bl (LBL : list ablk3) x y k, LibBlkMapA.lbl_relA bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map (fun b : ablk3 => fst (fst b)) LBL) ->
  LibBlkMapA.bmapA bl LBL x = Some k -> LibBlkMapA.bmapA bl LBL y = Some k -> x = y.
Proof.
  induction bl as [|[b' [q n]] bl IH]; intros LBL x y k HR ND NDL Hx Hy; [discriminate|].
  destruct LBL as [|blk LBL']; [contradiction|]. cbn in HR. destruct HR as (_ & _ & HR).
  cbn [map fst] in ND. inversion ND as [|w l Hn ND1 Ew]; subst.
  cbn [map] in NDL. inversion NDL as [|w l Hn2 NDL1 Ew2]; subst.
  cbn [LibBlkMapA.bmapA] in Hx, Hy.
  destruct (N.eqb_spec b' x) as [Ex|Ex]; destruct (N.eqb_spec b' y) as [Ey|Ey].
  - congruence.
  - injection Hx as <-. exfalso. apply Hn2. apply (in_map (fun b : ablk3 => fst (fst b))).
    exact (LibBlkMapA.bmapA_In bl LBL' y blk Hy).
  - injection Hy as <-. exfalso. apply Hn2. apply (in_map (fun b : ablk3 => fst (fst b))).
    exact (LibBlkMapA.bmapA_In bl LBL' x blk Hx).
  - exact (IH LBL' x y k HR ND1 NDL1 Hx Hy).
Qed.

 
Lemma fpk_a_core : FPK_A_core.
Proof.
  intros d d' LB LBL LBL' p gc g2 X EQ ND HR NDd HR' NDd' LV BK IDS Eself RR a
    [Hpa|(b & k' & Hb & Hns & Ek' & Hak')]; [left; left; exact Hpa|].
  destruct (in_ablk3_dec (LB ++ LBL) a) as [(k0 & Hk0 & Ha0)|Hn]; [|right; right; exact Hn].
  pose proof (LibBlkMapA.bmapA_In _ _ _ _ Ek') as Ik'.
  assert (NDL' : List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL'))
    by (rewrite map_app in ND; exact (NoDup_app_remove_l _ _ ND)).
  assert (SAME : forall k1, In k1 (LB ++ LBL') ->
                 LibBlkMapA.ab3_addr k1 <= a < LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 -> k1 = k').
  { intros k1 Hk1 Ha1. exact (EQ k1 k' a Hk1 ltac:(apply in_or_app; right; exact Ik') Ha1 Hak'). }
  apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
  - exfalso. assert (E0 : k0 = k') by exact (SAME k0 ltac:(apply in_or_app; left; exact Hk0) Ha0).
    apply (nodup_map_app_neqA (fun k : ablk3 => fst (fst k)) LB LBL' k0 k' ND Hk0 Ik'). rewrite E0. reflexivity.
  - destruct (LV k0 Hk0) as [Hk0'|HX]; [| right; left; exact (HX a Ha0)].
    assert (E0 : k0 = k') by exact (SAME k0 ltac:(apply in_or_app; right; exact Hk0') Ha0).
    subst k0.
    destruct (bmapA_named _ _ k' HR NDd Hk0) as (x & Ex).
    pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ HR Ex) as Lx.
    destruct (BK x _ Lx) as [Lx'|HXk]; [| right; left; exact (HXk k' Hk0 eq_refl a Ha0)].
    assert (Ex' : LibBlkMapA.bmapA (DState.d_blocks d') LBL' x = Some k').
    { apply (LibBlkMapKeepA.bmapA_keep _ _ _ _ x k' HR HR' NDL' Ex); [rewrite Lx', Lx; reflexivity| exact Ik']. }
    assert (Exb : x = b) by exact (bmapA_inj _ _ x b k' HR' NDd' NDL' Ex' Ek').
    subst x.
    destruct (RR b Hb) as [Hbc|Hfresh].
    + left. right. exists b, k'. split; [exact Hbc|]. split; [rewrite <- Eself; exact Hns|].
      split; [exact Ex| exact Hak'].
    + exfalso. destruct IDS as [IDF _]. pose proof (bmapA_key _ _ _ _ Ex) as Kb.
      apply in_map_iff in Kb. destruct Kb as ([b0 e0] & Eb0 & Ib0). cbn [fst] in Eb0. subst b0.
      rewrite Forall_forall in IDF. pose proof (IDF _ Ib0) as Hlt. cbn [fst] in Hlt. lia.
Qed.

 
Lemma in_gz_blocksA : forall (LB LBL : list ablk3) (FK : list ablock) (k : ablk3),
  In k (LB ++ LBL) -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK).
Proof. intros LB LBL FK k H. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact H. Qed.

 
Lemma fpk_a_of : forall AHEAPS, GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS -> GZA_AHEAP_PTR_NODUP AHEAPS -> FPK_A AHEAPS.
Proof.
  intros AHEAPS BEQ PND L RNG' s' d d' LB LBL LBL' FK m' p gc g2 X RH.
  apply (fpk_a_core d d' LB LBL LBL' p gc g2 X).
  - intros k1 k2 a I1 I2 R1 R2.
    exact (BEQ L RNG' s' (GzCallAU.gz_blocksA LB LBL' FK) m' k1 k2 a RH
             (in_gz_blocksA LB LBL' FK k1 I1) (in_gz_blocksA LB LBL' FK k2 I2) R1 R2).
  - exact (PND L RNG' s' LB LBL' FK m' RH).
Qed.
