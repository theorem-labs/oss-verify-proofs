(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS LibBlkMap.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP ZliftSRefileP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation BL := (list (N * (bptr * Z))).

 
Lemma bmap_ids_apartF : forall (bl : BL) (L : list block) x y k1 k2,
  List.NoDup (map fst bl) -> List.NoDup (map blk_id L) ->
  LibBlkMap.bmap bl L x = Some k1 -> LibBlkMap.bmap bl L y = Some k2 -> x <> y -> blk_id k1 <> blk_id k2.
Proof.
  induction bl as [|[b e] bl IH]; intros [|k L] x y k1 k2 NDb NDL H1 H2 NE; cbn in H1, H2; try discriminate H1.
  cbn [map fst] in NDb, NDL. inversion NDb as [|b0 l0 NIb NDb']; subst. inversion NDL as [|k0 l1 NIk NDL']; subst.
  destruct (N.eqb_spec b x) as [Ex|Ex]; destruct (N.eqb_spec b y) as [Ey|Ey].
  - exfalso. apply NE. congruence.
  - injection H1 as <-. intros E. apply NIk. rewrite E. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ H2).
  - injection H2 as <-. intros E. apply NIk. rewrite <- E. apply in_map. exact (LibBlkMap.bmap_In _ _ _ _ H1).
  - exact (IH L x y k1 k2 NDb' NDL' H1 H2 NE).
Qed.

Lemma bmap_some_inF : forall (bl : BL) (L : list block) x k, LibBlkMap.bmap bl L x = Some k -> In x (map fst bl).
Proof.
  induction bl as [|[b e] bl IH]; intros [|k0 L] x k H; cbn in H |- *; try discriminate H.
  destruct (N.eqb_spec b x) as [->|_]; [left; reflexivity| right; exact (IH L x k H)].
Qed.

Lemma brems_notinF : forall F x (bl : BL), List.NoDup (map fst bl) -> In x (map fst (LibBlkMap.brems F bl)) -> ~ In x F.
Proof.
  induction F as [|b F IH]; intros x bl ND H; [intros []|].
  cbn [LibBlkMap.brems] in H. intros [E|Hin].
  - subst b. apply ZliftSRefileP.rf_brems_in in H. rewrite LibBlkMap.brem_remove in H.
    destruct (in_dec N.eq_dec x (map fst bl)) as [Hb|Hb].
    + pose proof (Permutation_NoDup (ZliftSRefileP.rf_remove_perm x bl Hb) ND) as ND2.
      inversion ND2 as [|y ys NI _]; subst. exact (NI H).
    + exact (Hb (ZliftSRefileP.rf_remove_in x x bl H)).
  - exact (IH x (LibBlkMap.brem b bl) (LibBlkMap.NoDup_brem b bl ND) H Hin).
Qed.

Lemma lrems_bmapF : forall F (bl : BL) LBL k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
  In k (LibBlkMap.lrems F bl LBL) -> exists x, ~ In x F /\ LibBlkMap.bmap bl LBL x = Some k.
Proof.
  intros F bl LBL k Hr ND Hk.
  pose proof (LibBlkMap.lbl_rel_rems F bl LBL Hr) as Hr'.
  pose proof (LibBlkMap.lbl_rel_length _ _ Hr') as Ln.
  destruct (ZliftSRefileP.rf_in_combine_r_ex (LibBlkMap.brems F bl) _ k (eq_sym Ln) Hk) as ([x e] & Hc).
  pose proof (ZliftSRefileP.rf_combine_rems_incl F bl LBL Hr _ Hc) as Hc0.
  destruct (ZliftSRefileP.rf_bmap_lookup_of_in bl LBL x e k Hr ND Hc0) as [Hm _].
  exists x. split; [| exact Hm].
  apply (brems_notinF F x bl ND). apply in_combine_l in Hc. apply (in_map fst) in Hc. exact Hc.
Qed.

Section PostFootS.
  Context {rc : runConstT}.

   
  Definition RPRES_MONO (rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop) : Prop :=
    forall (LB : list block) (sp : Z) (X1 X2 : Z -> Prop) (m m' : mem),
      rpresS LB sp X1 m m' -> (forall a, X1 a -> X2 a) -> rpresS LB sp X2 m m'.

   
  Lemma gz_call_post_monoS : forall (psegsS : list Segment) (SYS_B : Z) (RHEAP : PState -> list block -> mem -> Prop)
      (rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop) (lbl_relS : BL -> list block -> Prop)
      (sched_rep : mem -> DS -> Prop) (sched_fp : Z -> Prop) (rauxv_okS : mem -> Z -> Prop),
    RPRES_MONO rpresS ->
    forall (sp tp : word) (LB LBL : list block) (X1 X2 : Z -> Prop) (lo : Z) (m : mem) (st' : PState) (d' : DS) (m' : mem)
           (LBL' : list block) (fc' : bv 32) (B : Z),
      (forall a, X1 a -> X2 a) ->
      GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X1 lo m st' d' m'
        LBL' fc' B ->
      GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X2 lo m st' d' m'
        LBL' fc' B.
  Proof.
    intros psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RM sp tp LB LBL X1 X2 lo m st' d' m' LBL' fc' B HX
           ((MI & STK & AUX & RH & LR & RP & SC & EC & SR & KB) & XP & NDD & IDS).
    split; [| exact (conj XP (conj NDD IDS))].
    split; [exact MI|]. split; [exact STK|]. split; [exact AUX|]. split; [exact RH|]. split; [exact LR|].
    split.
    { apply (RM _ _ _ _ _ _ RP). intros a [Y|S]; [left; exact (HX a Y)| right; exact S]. }
    split; [exact SC|]. split; [exact EC|]. split; [exact SR|].
    intros k Hk. destruct (KB k Hk) as [H|H]; [left; exact H| right].
    intros a Ha. exact (HX a (H a Ha)).
  Qed.

   
  Lemma gzfp_narrow_entryS : forall (d d' : DS) (LBL LBL' : list block) (i : N) (g g' : GzStateS.gzst) (n p : Z),
      List.NoDup (map fst (d_blocks d)) -> LibBlkMap.lbl_rel (d_blocks d) LBL ->
      Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
      Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) ->
      (N.to_nat i < length (d_h d))%nat -> h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) ->
      GzStateP.blk_is (LibBlkMap.bmap (d_blocks d) LBL) (GzStateS.gz_self g) p 248 ->
      ZliftSRefileP.gz_refile_facts d d' i g g' n ->
      LibBlkMap.lbl_rel (d_blocks d') LBL' -> List.NoDup (map blk_id LBL') ->
      ZliftSRefileP.gz_lkeep d d' LBL LBL' ->
      GzStateP.blk_is (LibBlkMap.bmap (d_blocks d') LBL') (GzStateS.gz_self g') p 248 ->
      GzStateS.gz_self g' = GzStateS.gz_self g ->
      (forall k1 k2, In k1 LBL' -> In k2 LBL' -> blk_id k1 <> blk_id k2 ->
         blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1) ->
      forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a
                \/ (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d') LBL') p g' a /\ in_block LBL a) ->
      GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a.
  Proof.
    intros d d' LBL LBL' i g g' n p ND LR LT PERM HLEN HPG BI RF LR' NDL' LK BI' SELFEQ DJ a.
    pose proof RF as (FB & nb & INCF & EB & DH & PERM' & ND' & FRESH).
    destruct (ZliftSRefileP.refile_lbl d d' FB nb LBL LBL' EB LR LR' ND ND' NDL' LK) as (NL & EL & LRNB).
     
    assert (BX : forall b x, In b (GzStateS.gz_blks g') -> In x (map fst (d_blocks d)) ->
                   ~ In x (GzStateS.gz_blks g) -> b <> x).
    { intros b x Hb Hx Hn E. subst b.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_set_nthN (d_h d) i
                    {| h_kind := K_GZ; h_p := Some (DslZlibS.ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |} HLEN) as PS.
      rewrite HPG in PS.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some (DslZlibS.ZO_gz g))) with (GzStateS.gz_blks g) in PS.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (h_p {| h_kind := K_GZ; h_p := Some (DslZlibS.ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |}))
        with (GzStateS.gz_blks g') in PS.
      set (H6 := set_nthN i (d_h d) {| h_kind := K_GZ; h_p := Some (DslZlibS.ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |})
        in *.
      pose proof (proj1 (Permutation_count_occ N.eq_dec _ _) PS x) as C.
      pose proof (count_occ_app N.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks H6) (GzStateS.gz_blks g) x) as A1.
      pose proof (count_occ_app N.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) (GzStateS.gz_blks g') x) as A2.
      assert (C1 : (count_occ N.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) x > 0)%nat)
        by (apply count_occ_In; exact (Permutation_in _ PERM Hx)).
      assert (C2 : (count_occ N.eq_dec (GzStateS.gz_blks g') x > 0)%nat) by (apply count_occ_In; exact Hb).
      assert (C3 : (count_occ N.eq_dec (GzStateS.gz_blks g) x = 0)%nat) by (apply count_occ_not_In; exact Hn).
      pose proof PERM' as PRM. unfold ZliftSRefileP.gz_refile_h in PRM. fold H6 in PRM.
      pose proof (Permutation_NoDup PRM ND') as NDS.
      pose proof (proj1 (NoDup_count_occ N.eq_dec _) NDS x) as C4. lia. }
    intros [Ha|[Ha (kq & Hk & Hr)]]; [exact Ha|].
    destruct Ha as [Hp|(b & kb & Hb & Hbs & Lb & Hrb)]; [left; exact Hp|].
     
    assert (FRN : forall y, In y (map fst (d_blocks d)) -> ~ In y (map fst nb)).
    { intros y Yin I. pose proof (FRESH y I) as (FR1 & _).
      pose proof LT as LT'. rewrite Forall_forall in LT'.
      apply in_map_iff in Yin. destruct Yin as ([y' v] & Ey & Iv). cbn in Ey. subst y'.
      pose proof (LT' _ Iv) as LTy. cbn in LTy. lia. }
     
    assert (KEPT : forall y ky, ~ In y FB -> LibBlkMap.bmap (d_blocks d) LBL y = Some ky ->
                     LibBlkMap.bmap (d_blocks d') LBL' y = Some ky).
    { intros y ky YF Ly. pose proof (FRN y (bmap_some_inF _ _ _ _ Ly)) as YN.
      rewrite EB, EL, (LibBlkMap.bmap_app_new _ _ _ _ _ LRNB YN).
      rewrite (LibBlkMap.bmap_rems FB (d_blocks d) LBL y ND YF LR). exact Ly. }
     
    assert (MEET : forall y ky, LibBlkMap.bmap (d_blocks d') LBL' y = Some ky -> b <> y ->
                     blk_addr ky <= a < blk_addr ky + blk_size ky -> False).
    { intros y ky Ly NE0 Ry.
      pose proof (bmap_ids_apartF _ _ b y kb ky ND' NDL' Lb Ly NE0) as NE.
      destruct (DJ kb ky (LibBlkMap.bmap_In _ _ _ _ Lb) (LibBlkMap.bmap_In _ _ _ _ Ly) NE) as [D1|D1];
        clear - D1 Ry Hrb; lia. }
     
    destruct (lrems_bmapF [] (d_blocks d) LBL kq LR ND Hk) as (x & _ & Lx).
    destruct (in_dec N.eq_dec x (GzStateS.gz_blks g)) as [Hxg|Hxg].
    -  
      destruct (N.eq_dec x (GzStateS.gz_self g)) as [Exs|Exs].
      +  
        subst x. pose proof BI as (k0 & K0 & A0 & S0). rewrite K0 in Lx. injection Lx as EK. subst kq.
        destruct (Z.lt_ge_cases a (p + 248)) as [LTa|GEa]; [left; lia|].
        exfalso.
        assert (SF : ~ In (GzStateS.gz_self g) FB).
        { intros I. destruct BI' as (k9 & K9 & _ & _). rewrite SELFEQ in K9.
          pose proof (bmap_some_inF _ _ _ _ K9) as S9.
          rewrite EB, map_app in S9. apply in_app_or in S9. destruct S9 as [S9|S9].
          - exact (FRN _ (bmap_some_inF _ _ _ _ K0) S9).
          - exact (brems_notinF _ _ _ ND S9 I). }
        refine (MEET _ k0 (KEPT _ _ SF K0) _ Hr).
        intros E. apply Hbs. rewrite SELFEQ. exact E.
      + right. exists x, kq. split; [exact Hxg|]. split; [exact Exs|]. split; [exact Lx| exact Hr].
    -  
      exfalso.
      assert (Xin : In x (map fst (d_blocks d))) by exact (bmap_some_inF _ _ _ _ Lx).
      assert (XF : ~ In x FB) by (intros I; exact (Hxg (INCF x I))).
      exact (MEET x kq (KEPT x kq XF Lx) (BX b x Hb Xin Hxg) Hr).
  Qed.
End PostFootS.
