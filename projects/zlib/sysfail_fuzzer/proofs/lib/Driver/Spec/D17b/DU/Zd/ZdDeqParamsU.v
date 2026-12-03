(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateParams DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqBaseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdHzDefl0U ZdHzSwitchU.
Import ListNotations.

#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.

Local Open Scope Z_scope.

Definition dshape0 (s : deflate_state) : Prop :=
  arr_len (ds_head s) = ds_hash_size s /\ arr_len (ds_prev s) = ds_w_size s /\ 0 < ds_w_size s /\ 0 <= ds_hash_size s
  /\ 0 <= ds_strstart s <= 65536.

Ltac tune_relh := apply set_strategy_relh, set_max_chain_length_relh, set_nice_match_relh, set_good_match_relh,
                    set_max_lazy_match_relh.

Lemma switch_rel14 : forall s1 s2 level strategy, DREL s1 s2 -> HZ14 s1 s2 -> dshape0 s1 ->
  (ds_level s1 = 0 -> ds_level s1 <> level -> ds_lookahead s1 = 0) ->
  DREL (deflateParams_switch s1 level strategy) (deflateParams_switch s2 level strategy)
  /\ HZ14 (deflateParams_switch s1 level strategy) (deflateParams_switch s2 level strategy).
Proof.
  intros s1 s2 level strategy DR (HN & HP & HM & HQ) (Lh & Lp & Wp & Hs0 & Ss) LK0.
  destruct (core_eqs _ _ _ DR) as (Lv & Mt & Hs & Ws & St).
  assert (Lp2 : arr_len (ds_prev s2) = ds_w_size s1) by (destruct DR as (_ & _ & _ & (_ & L & _) & _); lia).
  unfold deflateParams_switch. rewrite Lv, Mt.
  destruct (Z.eqb (ds_level s1) level) eqn:EL; cbn [negb].
  { split; [apply set_strategy_relh; exact DR |].
    apply (HZ14_by s1 s2); [exact (conj HN (conj HP (conj HM HQ))) | reflexivity | reflexivity]. }
  apply Z.eqb_neq in EL.
   
  assert (FQ : FWQ14 s1).
  { destruct (Z.eq_dec (ds_level s1) 0) as [E0 | N0]; [exact (FWQ14_look0 s1 (LK0 E0 EL)) | exact (HQ N0)]. }
  destruct (configuration_table level) as [[[g l] n] c].
  destruct (Z.eqb (ds_level s1) 0 && negb (Z.eqb (ds_matches s1) 0)) eqn:EM.
  - apply andb_true_iff in EM. destruct EM as [E0 EM]. apply Z.eqb_eq in E0. apply negb_true_iff, Z.eqb_neq in EM.
    destruct (Z.eqb (ds_matches s1) 1) eqn:E1.
    +  
      apply Z.eqb_eq in E1.
      destruct (HZn_m1_slid s1 s2 HN E0 E1 Wp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (Ins & HC & HB & HE & PA).
      split.
      * tune_relh. apply set_level_relh; [apply set_matches_relh, slide_hash_relh0; [exact DR | exact E0 | lia] |].
        intros _. rewrite !slide_hash_eq. pj. rewrite Z.add_0_r, Ws.
        exists Ins. split; [exact HC | exact PA].
      * apply HZ14_nz.
        -- pj. lia.
        -- rewrite !slide_hash_eq. pj. exists Ins. split; [exact HC | split; [exact HB | exact HE]].
        -- pj. reflexivity.
        -- apply (FWQ14_by s1); [rewrite !slide_hash_eq; pj; reflexivity | rewrite !slide_hash_eq; pj; reflexivity
                                | exact FQ].
    +  
      destruct (clear_hash_relh 0 s1 s2 DR Lh) as (DRc & Zc).
      split.
      * tune_relh. apply set_level_relh; [apply set_matches_relh; exact DRc |].
        intros _. exists (fun _ => False). split; [| intros p []].
        apply hc_inv_empty. intros h Hh. exact (Zc h Hh).
      * apply HZ14_nz.
        -- pj. lia.
        -- exists (fun _ : Z => False). split; [| split; intros p []].
           apply hc_inv_empty. intros h Hh. exact (Zc h Hh).
        -- pj. reflexivity.
        -- apply (FWQ14_by s1); [reflexivity | reflexivity | exact FQ].
  -  
    assert (M0 : ds_level s1 = 0 -> ds_matches s1 = 0).
    { intros E0. rewrite E0 in EM. cbn [Z.eqb andb] in EM. apply negb_false_iff, Z.eqb_eq in EM. exact EM. }
    split.
    + tune_relh. apply set_level_relh; [exact DR |]. intros _.
      destruct (Z.eq_dec (ds_level s1) 0) as [E0 | N0].
      * destruct (HN E0 ltac:(rewrite (M0 E0); lia)) as (Ins & HC & HB & HE & PA).
        rewrite (M0 E0), !pend_view_0 in HC. rewrite Z.add_0_r.
        exists Ins. split; [exact HC | exact PA].
      * destruct DR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PR). exact (PR N0).
    + destruct (Z.eq_dec level 0) as [Z0 | NZ].
      *  
        assert (N0 : ds_level s1 <> 0) by lia.
        pose proof (HM N0) as M1.
        apply HZ14_z; [pj; exact Z0 |].
        apply HZn_m0; [pj; exact M1 |]. intros _. pj.
        destruct (HP N0) as (I1 & HC1 & HB1 & HE1).
        destruct DR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PR).
        destruct (PR N0) as (I2 & HC2 & PA2). rewrite Z.add_0_r in HC2, PA2.
        exists (fun p => I1 p /\ I2 p). split; [| split; [| split]].
        -- exact (hc_inv_inter' _ _ _ _ _ _ _ HC1 HC2).
        -- intros p [P1 _]. exact (HB1 p P1).
        -- intros p [P1 _]. exact (HE1 p P1).
        -- intros p [_ P2] W. exact (PA2 p P2 W).
      *  
        apply HZ14_nz.
        -- pj. exact NZ.
        -- pj. destruct (Z.eq_dec (ds_level s1) 0) as [E0 | N0].
           ++ destruct (HN E0 ltac:(rewrite (M0 E0); lia)) as (Ins & HC & HB & HE & PA).
              rewrite (M0 E0), !pend_view_0 in HC. exists Ins. split; [exact HC | split; [exact HB | exact HE]].
           ++ exact (HP N0).
        -- pj. destruct (Z.eq_dec (ds_level s1) 0) as [E0 | N0]; [exact (M0 E0) | exact (HM N0)].
        -- apply (FWQ14_by s1); [reflexivity | reflexivity | exact FQ].
Qed.

Lemma switch_fields : forall s level strategy,
  ds_level (deflateParams_switch s level strategy) = level
  /\ ds_strstart (deflateParams_switch s level strategy) = ds_strstart s
  /\ ds_lookahead (deflateParams_switch s level strategy) = ds_lookahead s
  /\ ds_high_water (deflateParams_switch s level strategy) = ds_high_water s
  /\ ds_window_size (deflateParams_switch s level strategy) = ds_window_size s
  /\ ds_pending (deflateParams_switch s level strategy) = ds_pending s
  /\ ds_pending_out (deflateParams_switch s level strategy) = ds_pending_out s
  /\ ds_block_start (deflateParams_switch s level strategy) = ds_block_start s
  /\ ds_last_flush (deflateParams_switch s level strategy) = ds_last_flush s.
Proof.
  intros s level strategy. unfold deflateParams_switch.
  destruct (Z.eqb (ds_level s) level) eqn:EL; cbn [negb].
  - apply Z.eqb_eq in EL. pj. split; [exact EL|]. repeat split; reflexivity.
  - destruct (configuration_table level) as [[[g l] n] c].
    destruct (Z.eqb (ds_level s) 0 && negb (Z.eqb (ds_matches s) 0));
      [destruct (Z.eqb (ds_matches s) 1); [rewrite slide_hash_eq | unfold clear_hash; cbv zeta] |]; pj;
      repeat split; reflexivity.
Qed.

Lemma switch_sgz : forall s level strategy,
  ds_status (deflateParams_switch s level strategy) = ds_status s
  /\ ds_gzindex (deflateParams_switch s level strategy) = ds_gzindex s.
Proof.
  intros s level strategy. unfold deflateParams_switch.
  destruct (Z.eqb (ds_level s) level) eqn:EL; cbn [negb].
  - pj. split; reflexivity.
  - destruct (configuration_table level) as [[[g l] n] c].
    destruct (Z.eqb (ds_level s) 0 && negb (Z.eqb (ds_matches s) 0));
      [destruct (Z.eqb (ds_matches s) 1); [rewrite slide_hash_eq | unfold clear_hash; cbv zeta] |]; pj;
      split; reflexivity.
Qed.

Lemma dcells_sw : forall Y a b c d e f g, dcells Y ->
  dcells (set_strategy (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match
            (set_level (set_matches Y a) b) c) d) e) f) g).
Proof. intros Y a b c d e f g H. exact H. Qed.

Lemma switch_dcells : forall s level strategy, dcells s -> dshape0 s -> dcells (deflateParams_switch s level strategy).
Proof.
  intros s level strategy DC (Lh & Lp & Wp & Hs0 & Ss). unfold deflateParams_switch.
  destruct (Z.eqb (ds_level s) level); cbn [negb]; [exact DC|].
  destruct (configuration_table level) as [[[g l] n] c].
  destruct (Z.eqb (ds_level s) 0 && negb (Z.eqb (ds_matches s) 0)); [destruct (Z.eqb (ds_matches s) 1)|].
  - apply dcells_sw. exact (slide_hash_dcells s DC ltac:(lia) ltac:(lia)).
  - apply dcells_sw. exact (clear_hash_dcells s DC Lh).
  - exact DC.
Qed.

Lemma switch_deqs : forall s1 s2 level strategy, DEQs s1 s2 -> dshape0 s1 ->
  (ds_level s1 = 0 -> ds_level s1 <> level -> ds_lookahead s1 = 0) ->
  DEQs (deflateParams_switch s1 level strategy) (deflateParams_switch s2 level strategy).
Proof.
  intros s1 s2 level strategy (DR & HZ0 & PZ & BS & LA & DC & SH & GZ) SH0 LK0.
  destruct (switch_rel14 s1 s2 level strategy DR HZ0 SH0 LK0) as (DR' & HZ').
  destruct (switch_fields s1 level strategy) as (Lv & e3 & e8 & e11 & e12 & e9 & e10 & e13 & e14).
  split; [exact DR'|]. split; [exact HZ' | split; [| split; [| split; [| split]]]].
  - rewrite e9, e10. exact PZ.
  - rewrite e13, e3. exact BS.
  - rewrite e8. exact LA.
  - exact (switch_dcells s1 level strategy DC SH0).
  - split; [rewrite e3, e11; exact SH|].
    destruct (switch_sgz s1 level strategy) as (S1 & G1). destruct (switch_sgz s2 level strategy) as (_ & G2).
    exact (deq_gze_keep _ _ _ _ GZ S1 G1 G2).
Qed.

Lemma deflate_gm_eq : forall gzh ds zc f, deflate_gm gzh ds zc f =
  (fst (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f),
   zret_of_cs (ds_strm (fst (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f)))
              (snd (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f))).
Proof. intros. unfold deflate_gm. cbv zeta. destruct (deflate_core_g _ _ _); reflexivity. Qed.
