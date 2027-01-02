(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import LmatchModel FillWinModel FlushBlockModel TreeModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeE1 RefDeflSafeL1 RefDeflSafeG RefDeflFast6 RefDeflSafeF RefDeflSafeFB.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeLF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintTrees DeflateTaintRel DeflateTaintBits DeflateTaintLz DeflateTaintTally DeflateTaintBlk.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintCall DeflateTaintCore DeflateTaintHuff.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Scan.
  Variable w1 : arr.
  Variable w2 : arr.
  Variable lim : Z.
  Hypothesis WEQ : forall i, 0 <= i <= lim -> arr_get w2 i = arr_get w1 i.

  Lemma rle_cmpk_cong k : forall prev scan, 0 <= scan -> scan + Z.of_nat k <= lim ->
    rle_cmpk k w2 prev scan = rle_cmpk k w1 prev scan.
  Proof.
    induction k as [|k IH]; intros prev scan Hs Hl; cbn [rle_cmpk]; [reflexivity|].
    rewrite Nat2Z.inj_succ in Hl. rewrite WEQ by lia. destruct (prev =? _); [|reflexivity]. apply IH; lia.
  Qed.

  Lemma rle_cmp_loop_cong f : forall prev scan strend, 0 <= scan -> scan < strend -> (exists q, strend - scan = 8 * q) -> strend <= lim ->
    rle_cmp_loop f w2 prev scan strend = rle_cmp_loop f w1 prev scan strend.
  Proof.
    induction f as [|f IH]; intros prev scan strend Hs Hlt [q Hq] Hl; cbn [rle_cmp_loop]; [reflexivity|].
    rewrite rle_cmpk_cong by (cbn; lia).
    pose proof (rle_cmpk_range 8 w1 prev scan) as R. cbv zeta in R. destruct (rle_cmpk 8 w1 prev scan) as [sc ok]. cbn [fst snd] in R.
    destruct R as [R1 R2]. change (Z.of_nat 8) with 8 in R1, R2.
    destruct ok; cbn [andb]; [|reflexivity]. specialize (R2 eq_refl).
    destruct (Z.ltb_spec sc strend) as [L|L]; [|reflexivity]. apply IH; [lia|exact L|exists (q - 1); lia|exact Hl].
  Qed.
End Scan.

Section TaintD1.
Context {CF : dcfg} {CFOK : dcfg_ok}.

Lemma rdmode2_level s : dmode s = 2 -> ds_level s <> 0.
Proof. unfold dmode. destruct (Z.eqb_spec (ds_level s) 0); [intros X; discriminate X|intros _; assumption]. Qed.

Lemma tr_tally_dist_sml s v d l :
  tr_tally_dist (set_match_length s v) d l = (set_match_length (fst (tr_tally_dist s d l)) v, snd (tr_tally_dist s d l)).
Proof. destruct s; reflexivity. Qed.

Lemma sml_absorb s v a b c :
  set_match_length (set_strstart (set_lookahead (set_match_length s v) a) b) c = set_match_length (set_strstart (set_lookahead s a) b) c.
Proof. destruct s; reflexivity. Qed.

Section RleRel.
  Variable c0 : cstrm.
  Variable s01 : deflate_state.
  Variable s02 : deflate_state.
  Variable flush : Z.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis HFB : FB_CALL.
  Hypothesis HFBR : FLUSH_BLOCK_REL.

  Lemma rl_fill_rel s1 s2 :
    FREL s1 s2 -> INV s1 -> INV s2 -> ds_level s1 <> 0 ->
    snd (rl_fill s1 flush) = snd (rl_fill s2 flush)
    /\ FREL (fst (rl_fill s1 flush)) (fst (rl_fill s2 flush))
    /\ INV (fst (rl_fill s1 flush)) /\ INV (fst (rl_fill s2 flush)).
  Proof.
    intros FR I1 I2 Hlv. pose proof FR as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
    unfold rl_fill. rel_fields R.
    destruct (Z.leb_spec (ds_lookahead s1) MAX_MATCH) as [L|L].
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact FR|]. split; [exact I1|exact I2]. }
    pose proof (fill_window_rel _ _ _ _ _ _ _ _ R I1 I2 HW Hb) as (W' & C' & bnd' & HC' & HW' & Hb' & R').
    pose proof (fill_window_facts s1 I1) as (I1' & Elv & Ebs & Hhw & Hmin).
    pose proof (fill_window_facts s2 I2) as (I2' & _).
    pose proof (fwk_fill_window s1 (iv_wsize s1 I1)) as EK.
    pose proof (PBC_SYMB_transfer B _ _ EK HP HS) as [HP' HS'].
    set (t1 := fill_window s1) in *. clearbody t1. set (t2 := fill_window s2) in *. clearbody t2.
    assert (FR' : FREL t1 t2).
    { exists W', C', B, bnd', ms, pm. split; [exact R'|]. split; [exact HW'|]. split; [exact Hb'|]. split; [exact HP'|]. split; [exact HS'|].
      unfold HWI. apply HWI4_hw. exact Hmin. }
    rel_fields R'.
    destruct ((ds_lookahead t1 <=? MAX_MATCH) && (flush =? Z_NO_FLUSH)); [|destruct (Z.eqb_spec (ds_lookahead t1) 0)]; cbn [fst snd];
      (split; [reflexivity|]); (split; [exact FR'|]); split; assumption.
  Qed.

  Lemma rl_run_rel s1 s2 :
    FREL s1 s2 -> INV s1 -> INV s2 -> ds_level s1 <> 0 -> 1 <= ds_lookahead s1 -> ds_strstart s1 + MAX_MATCH < 2 * c_ws ->
    exists v, rl_run s1 = set_match_length s1 v /\ rl_run s2 = set_match_length s2 v /\ 0 <= v <= ds_lookahead s1 /\ v <= MAX_MATCH.
  Proof.
    intros FR I1 I2 Hlv Hlk Hss. pose proof FR as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
    pose proof (iv_ss s1 I1) as SS0. unfold MAX_MATCH in Hss.
    assert (HW2 : forall i, 0 <= i <= ds_strstart s1 + 258 -> W i).
    { intros i Hi. apply HW. unfold WHI. eapply HWI4_use; [exact HH|exact Hlv|lia|lia|lia]. }
    pose proof (window_eq_upto _ _ _ _ _ _ _ _ (ds_strstart s1 + 258) R I1 HW2 Hss) as WE.
    unfold rl_run. unfold MAX_MATCH, MIN_MATCH.
    change (ds_lookahead (set_match_length s1 0)) with (ds_lookahead s1). change (ds_lookahead (set_match_length s2 0)) with (ds_lookahead s2).
    change (ds_strstart (set_match_length s1 0)) with (ds_strstart s1). change (ds_strstart (set_match_length s2 0)) with (ds_strstart s2).
    change (ds_window (set_match_length s1 0)) with (ds_window s1). change (ds_window (set_match_length s2 0)) with (ds_window s2).
    rel_fields R.
    destruct (Z.leb_spec 3 (ds_lookahead s1)) as [H3|H3]; [destruct (Z.ltb_spec 0 (ds_strstart s1)) as [H0|H0]|]; cbn [andb].
    2:{ exists 0. split; [reflexivity|]. split; [reflexivity|]. lia. }
    2:{ exists 0. split; [reflexivity|]. split; [reflexivity|]. lia. }
    rewrite (WE (ds_strstart s1 - 1)) by lia.
    set (prev := arr_get (ds_window s1) (ds_strstart s1 - 1)).
    rewrite (rle_cmpk_cong (ds_window s1) (ds_window s2) (ds_strstart s1 + 258) WE 3 prev (ds_strstart s1 - 1)) by (cbn; lia).
    pose proof (rle_cmpk_range 3 (ds_window s1) prev (ds_strstart s1 - 1)) as RG. cbv zeta in RG.
    destruct (rle_cmpk 3 (ds_window s1) prev (ds_strstart s1 - 1)) as [sc ok]. cbn [fst snd] in RG. destruct RG as [RG1 RG2]. change (Z.of_nat 3) with 3 in RG1, RG2.
    destruct ok.
    2:{ exists 0. split; [reflexivity|]. split; [reflexivity|]. lia. }
    specialize (RG2 eq_refl).
    rewrite (rle_cmp_loop_cong (ds_window s1) (ds_window s2) (ds_strstart s1 + 258) WE 33 prev sc (ds_strstart s1 + 258)) by (first [lia | exists 32; lia]).
    pose proof (rle_cmp_loop_range 33 (ds_window s1) prev sc (ds_strstart s1 + 258) ltac:(lia) ltac:(exists 32; lia)) as LR.
    set (sc' := rle_cmp_loop 33 (ds_window s1) prev sc (ds_strstart s1 + 258)) in *. clearbody sc'.
    cbv zeta.
    change (ds_lookahead (set_match_length (set_match_length s1 0) (258 - (ds_strstart s1 + 258 - sc')))) with (ds_lookahead s1).
    change (ds_lookahead (set_match_length (set_match_length s2 0) (258 - (ds_strstart s1 + 258 - sc')))) with (ds_lookahead s2).
    change (ds_match_length (set_match_length (set_match_length s1 0) (258 - (ds_strstart s1 + 258 - sc')))) with (258 - (ds_strstart s1 + 258 - sc')).
    change (ds_match_length (set_match_length (set_match_length s2 0) (258 - (ds_strstart s1 + 258 - sc')))) with (258 - (ds_strstart s1 + 258 - sc')).
    rel_fields R.
    destruct (Z.ltb_spec (ds_lookahead s1) (258 - (ds_strstart s1 + 258 - sc'))).
    - exists (ds_lookahead s1). split; [destruct s1; reflexivity|]. split; [rel_fields R; destruct s2; cbn; rel_fields R; reflexivity|]. lia.
    - exists (258 - (ds_strstart s1 + 258 - sc')). split; [destruct s1; reflexivity|]. split; [destruct s2; reflexivity|]. lia.
  Qed.

  Lemma rl_tally_rel s1 s2 v :
    FREL s1 s2 -> INV s1 -> INV s2 -> ds_level s1 <> 0 -> 1 <= ds_lookahead s1 -> 0 <= ds_sym_next s1 ->
    0 <= v <= ds_lookahead s1 -> v <= MAX_MATCH ->
    let r1 := rl_tally (set_match_length s1 v) in let r2 := rl_tally (set_match_length s2 v) in
    snd r1 = snd r2 /\ FREL (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2).
  Proof.
    intros FR I1 I2 Hlv Hlk Hsn Hv Hv2. cbv zeta. pose proof FR as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
    pose proof (iv_ss s1 I1). pose proof (iv_sl s1 I1). pose proof (iv_ins s1 I1). pose proof (iv_look s1 I1). unfold MAX_MATCH in Hv2.
    unfold rl_tally. change (ds_match_length (set_match_length s1 v)) with v. change (ds_match_length (set_match_length s2 v)) with v.
    destruct (Z.leb_spec MIN_MATCH v) as [H3|H3].
    -
      rewrite !tr_tally_dist_sml.
      pose proof (tr_tally_dist_rel _ _ _ _ _ _ _ _ 1 (v - MIN_MATCH) R I1 I2) as [Eb R1].
      pose proof (INV_tr_tally_dist s1 1 (v - MIN_MATCH) I1) as J1. pose proof (INV_tr_tally_dist s2 1 (v - MIN_MATCH) I2) as J2.
      pose proof (tr_tally_dist_shape s1 1 (v - MIN_MATCH)) as [Sh1 Sb1]. pose proof (tr_tally_dist_shape s2 1 (v - MIN_MATCH)) as [Sh2 Sb2].
      destruct (tr_tally_dist s1 1 (v - MIN_MATCH)) as [t1 b1]. destruct (tr_tally_dist s2 1 (v - MIN_MATCH)) as [t2 b2]. cbn [fst snd] in *. subst t1 t2 b1 b2.
      split; [rel_fields R; reflexivity|]. dsr. rel_fields R.
      pose proof (td_pb_len s1 1 (v - MIN_MATCH)) as L1.
      rewrite !sml_absorb.
      split; [|split].
      + exists W, C, (Bx B (ds_lit_bufsize s1 + ds_sym_next s1) (ds_lit_bufsize s1 + ds_sym_next s1 + 3)), bnd, ms, pm.
        split; [apply rel_set_match_length; [apply rel_set_strstart, rel_set_lookahead; exact R1 | unfold MIN_MATCH; intros X; exfalso; lia]|].
        unfold WHI, PBC, SYMB, HWI, Bx in *. dsr. split; [intros i Hi; apply HW; dlia|]. split; [dlia|].
        split; [destruct HP as [[P1 P2]|[P1 P2]]; [left|right]; split; auto|].
        split; [intros i Hi; destruct (Z_lt_le_dec i (ds_lit_bufsize s1 + ds_sym_next s1)); [left; apply HS; dlia|right; dlia]|].
        eapply HWI4_shift; [exact HH|dlia|dlia|dlia].
      + apply INV_set_match_length; [dlia|]. apply INV_set_strstart; dsr; try dlia. apply INV_set_lookahead; dsr; try dlia. exact J1.
      + pose proof (iv_ins s2 I2). pose proof (iv_sl s2 I2). pose proof (iv_look s2 I2). pose proof (iv_ss s2 I2).
        pose proof (rel_strstart _ _ _ _ _ _ _ _ R). pose proof (rel_lookahead _ _ _ _ _ _ _ _ R). pose proof (rel_insert _ _ _ _ _ _ _ _ R).
        apply INV_set_match_length; [dlia|]. apply INV_set_strstart; dsr; try dlia. apply INV_set_lookahead; dsr; try dlia. exact J2.
    -
      pose proof (rel_set_match_length _ _ _ _ _ _ _ _ v R ltac:(intros X; exfalso; lia)) as Rv.
      pose proof (INV_set_match_length s1 v ltac:(lia) I1) as Iv1. pose proof (INV_set_match_length s2 v ltac:(lia) I2) as Iv2.
      pose proof (st_lit_rel W C B bnd ms pm (set_match_length s1 v) (set_match_length s2 v) Rv Iv1 Iv2 HW Hb HP HS HH ltac:(dsr; exact Hlk) ltac:(dsr; exact Hsn))
        as (Eb & FRe & Ie1 & Ie2 & _).
      unfold st_lit in Eb, FRe, Ie1, Ie2.
      change (ds_window (set_match_length s1 v)) with (ds_window s1) in *. change (ds_window (set_match_length s2 v)) with (ds_window s2) in *.
      change (ds_strstart (set_match_length s1 v)) with (ds_strstart s1) in *. change (ds_strstart (set_match_length s2 v)) with (ds_strstart s2) in *.
      destruct (tr_tally_lit (set_match_length s1 v) _) as [t1 b1]. destruct (tr_tally_lit (set_match_length s2 v) _) as [t2 b2]. cbn [fst snd] in *.
      split; [exact Eb|]. split; [exact FRe|]. split; [exact Ie1|exact Ie2].
  Qed.

  Lemma rle_step_rel s1 s2 :
    RTI c0 s01 s1 -> RTI c0 s02 s2 -> FREL s1 s2 -> INV s1 -> INV s2 ->
    snd (rl_body s1 flush) = snd (rl_body s2 flush)
    /\ FREL (fst (rl_body s1 flush)) (fst (rl_body s2 flush))
    /\ INV (fst (rl_body s1 flush)) /\ INV (fst (rl_body s2 flush)).
  Proof.
    intros F1 F2 FR I1 I2.
    pose proof F1 as (HDC1 & HK1 & Hp1 & Hm1 & Hst1 & Ho1). pose proof F2 as (HDC2 & HK2 & Hp2 & Hm2 & Hst2 & Ho2).
    pose proof (rdmode2_level _ Hm1) as Hlv.
    unfold rl_body.

    pose proof (rl_fill_rel s1 s2 FR I1 I2 Hlv) as (Ee & FRa & Ia1 & Ia2).
    pose proof (rfill_stage c0 s01 flush HC0 s1 F1) as FS1. cbv zeta in FS1. destruct FS1 as (Fa1 & _ & _ & _ & Hnone1 & _ & _ & _ & SS1).
    pose proof (rfill_stage c0 s02 flush HC0 s2 F2) as FS2. cbv zeta in FS2. destruct FS2 as (Fa2 & _ & _ & _ & Hnone2 & _).
    rewrite (iv_wsize s1 I1) in SS1.
    destruct (rl_fill s1 flush) as [a1 e1]. destruct (rl_fill s2 flush) as [a2 e2]. cbn [fst snd] in *. subst e2.
    destruct e1 as [o|].
    { cbn [fst snd]. split; [reflexivity|]. split; [exact FRa|]. split; assumption. }
    pose proof (Hnone1 eq_refl) as Hlk1. pose proof (Hnone2 eq_refl) as Hlk2.
    pose proof (RTI_facts _ _ _ Fa1) as (Da1 & Xa1 & Va1 & Sw1 & _ & _ & _ & Hn1 & Hsn1 & _).
    assert (Hlva : ds_level a1 <> 0) by (apply rdmode2_level; exact (proj1 (proj2 (proj2 (proj2 Fa1))))).

    destruct (rl_run_rel a1 a2 FRa Ia1 Ia2 Hlva Hlk1 SS1) as (v & Er1 & Er2 & Hv & Hv2).
    pose proof (rtally_stage c0 s01 a1 Fa1 Hlk1) as RS1. cbv zeta in RS1. destruct RS1 as ((adv1 & TR1 & Had1 & Had1') & _).
    pose proof (rtally_stage c0 s02 a2 Fa2 Hlk2) as RS2. cbv zeta in RS2. destruct RS2 as ((adv2 & TR2 & Had2 & Had2') & _).
    rewrite Er1 in TR1 |- *. rewrite Er2 in TR2 |- *.

    pose proof (rl_tally_rel a1 a2 v FRa Ia1 Ia2 Hlva Hlk1 ltac:(clear - Hn1 Hsn1; lia) Hv Hv2) as TT. cbv zeta in TT. destruct TT as (Eb & FRe & Ie1 & Ie2).
    destruct (rl_tally (set_match_length a1 v)) as [e1 bf]. destruct (rl_tally (set_match_length a2 v)) as [e2 bf2]. cbn [fst snd] in *. subst bf2.

    unfold st_bflush0. destruct bf.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact FRe|]. split; assumption. }
    pose proof (rtrip_end c0 s01 HC0 a1 e1 adv1 Fa1 Hlk1 TR1 Had1 Had1') as TE1. pose proof (rtrip_end c0 s02 HC0 a2 e2 adv2 Fa2 Hlk2 TR2 Had2 Had2') as TE2.
    destruct TE1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE1 & _).
    destruct TE2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FE2 & _).
    pose proof (fe_diff _ _ FE1) as Hdiff.
    pose proof (flush_block_rel HFB HFBR e1 e2 0 FRe Ie1 Ie2 FE1 FE2 ltac:(dlia)) as (Er & Ef1 & Ef2 & _).
    pose proof (flush_block_only_rel HFB HFBR e1 e2 0 FRe Ie1 Ie2 FE1 FE2 ltac:(dlia)) as (FRf & If1 & If2 & _).
    destruct (flush_block e1 0) as [f1 r1]. destruct (flush_block e2 0) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
    destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
  Qed.

  Lemma rle_loop_rel fuel : forall s1 s2,
    RTI c0 s01 s1 -> RTI c0 s02 s2 -> FREL s1 s2 -> INV s1 -> INV s2 -> lz_meas s1 < Z.of_nat fuel ->
    let r1 := deflate_rle_loop fuel s1 flush in let r2 := deflate_rle_loop fuel s2 flush in
    snd r1 = snd r2 /\ FREL (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2)
    /\ (snd r1 = None -> RTI c0 s01 (fst r1) /\ RTI c0 s02 (fst r2) /\ ds_lookahead (fst r1) = 0).
  Proof.
    induction fuel as [|f IH]; intros s1 s2 F1 F2 FR I1 I2 Hmz; cbn [deflate_rle_loop].
    { exfalso. pose proof (RTI_facts _ _ _ F1) as (D & _ & V & _). pose proof (sv_ain _ _ V). pose proof (df_look _ D). unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite (rl_body_eq s1 flush), (rl_body_eq s2 flush).
    pose proof (rle_step_rel s1 s2 F1 F2 FR I1 I2) as (Eo & FR' & I1' & I2').
    pose proof (rle_step c0 s01 flush HC0 HFB s1 F1) as [_ M1]. pose proof (rle_step c0 s02 flush HC0 HFB s2 F2) as [_ M2].
    destruct (rl_body s1 flush) as [t1 o1]. destruct (rl_body s2 flush) as [t2 o2]. cbn [fst snd] in *. subst o2.
    destruct o1 as [| |bs].
    - destruct M1 as [F1' Hm']. destruct M2 as [F2' _]. exact (IH t1 t2 F1' F2' FR' I1' I2' ltac:(lia)).
    - cbn [fst snd]. split; [reflexivity|]. split; [exact FR'|]. split; [exact I1'|]. split; [exact I2'|].
      intros _. split; [exact (proj1 M1)|]. split; [exact (proj1 M2)|exact (proj2 M1)].
    - cbn [fst snd]. split; [reflexivity|]. split; [exact FR'|]. split; [exact I1'|]. split; [exact I2'|]. intros X; discriminate X.
  Qed.

  Lemma deflate_rle_rel0 :
    let s1 := s01 in let s2 := s02 in
    RTI c0 s1 s1 -> RTI c0 s2 s2 -> FREL s1 s2 -> INV s1 -> INV s2 -> 0 <= flush <= 5 ->
    let r1 := deflate_rle s1 flush in let r2 := deflate_rle s2 flush in
    snd r1 = snd r2 /\ FREL (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2).
  Proof.
    cbv zeta. set (s1 := s01). set (s2 := s02). intros F1 F2 FR I1 I2 Hfl. unfold deflate_rle.
    pose proof (FREL_clean _ _ FR) as EC.
    assert (Efuel : lz_fuel s2 = lz_fuel s1).
    { unfold lz_fuel. rewrite <- (clean_eq_fieldT ds_strm _ _ EC ltac:(reflexivity)), <- (clean_eq_fieldT ds_lookahead _ _ EC ltac:(reflexivity)). reflexivity. }
    rewrite Efuel.
    pose proof (RTI_facts _ _ _ F1) as (D1 & X1 & V1 & _). pose proof (RTI_facts _ _ _ F2) as (D2 & X2 & V2 & _).
    assert (Hmz : lz_meas s1 < Z.of_nat (lz_fuel s1)).
    { apply lz_fuel_meas. unfold lz_meas. pose proof (df_look _ D1). pose proof (sv_ain _ _ V1). dlia. }
    pose proof (rle_loop_rel (lz_fuel s1) s1 s2 F1 F2 FR I1 I2 Hmz) as (Er & FRr & J1 & J2 & Hn).
    destruct (deflate_rle_loop _ s1 flush) as [t1 r1]. destruct (deflate_rle_loop _ s2 flush) as [t2 r2]. cbn [fst snd] in *. subst r2.
    destruct r1 as [bs|].
    { cbn [fst snd]. split; [reflexivity|]. split; [exact FRr|]. split; assumption. }
    destruct (Hn eq_refl) as (G1 & G2 & Hl0).
    pose proof (RTI_facts _ _ _ G1) as (Dt1 & Xt1 & Vt1 & Sw1 & _ & _ & _ & _ & _ & _ & Hss1 & _).
    pose proof (RTI_facts _ _ _ G2) as (Dt2 & Xt2 & Vt2 & Sw2 & _ & _ & _ & _ & _ & _ & Hss2 & _).
    pose proof G1 as (HDC1 & HK1 & Hp1 & Hm1 & Hst1 & _). pose proof G2 as (HDC2 & HK2 & Hp2 & Hm2 & Hst2 & _).
    pose proof (FREL_set_insert t1 t2 0 FRr) as FRu.
    pose proof (INV_set_insert t1 0 ltac:(dlia) J1) as K1.
    pose proof (INV_set_insert t2 0 ltac:(dlia) J2) as K2.
    destruct (DD_set_insert t1 0 Dt1 Xt1 ltac:(dlia) ltac:(dlia)) as [Du1 Xu1].
    destruct (DD_set_insert t2 0 Dt2 Xt2 ltac:(dlia) ltac:(dlia)) as [Du2 Xu2].
    assert (DCu1 : DC c0 (set_insert t1 0)) by (split; [split; assumption|apply (SV_strm c0 t1); [reflexivity|exact Vt1]]).
    assert (DCu2 : DC c0 (set_insert t2 0)) by (split; [split; assumption|apply (SV_strm c0 t2); [reflexivity|exact Vt2]]).
    assert (FE : forall last, 0 <= last <= 1 -> fb_entry (set_insert t1 0) last /\ fb_entry (set_insert t2 0) last).
    { intros last Hl. split; (eapply DC_fb_entry; [exact (c0'_ok _ HC0)|eassumption|dsr; assumption|dsr; unfold dmode in *; dsr; congruence|exact Hl]). }
    set (u1 := set_insert t1 0) in *. set (u2 := set_insert t2 0) in *. clearbody u1 u2.
    unfold deflate_tail. pose proof (FREL_clean _ _ FRu) as ECu.
    destruct (Z.eqb_spec flush Z_FINISH).
    - destruct (FE 1 ltac:(dlia)) as [FE1 FE2]. pose proof (fe_diff _ _ FE1).
      pose proof (flush_block_rel HFB HFBR u1 u2 1 FRu K1 K2 FE1 FE2 ltac:(dlia)) as (Eb & Ef1 & Ef2 & _).
      pose proof (flush_block_only_rel HFB HFBR u1 u2 1 FRu K1 K2 FE1 FE2 ltac:(dlia)) as (FRf & L1 & L2 & _).
      destruct (flush_block u1 1) as [f1 r1]. destruct (flush_block u2 1) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
      destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
    - rewrite <- (clean_eq_fieldT ds_sym_next _ _ ECu ltac:(reflexivity)).
      destruct (Z.eqb_spec (ds_sym_next u1) 0); cbn [negb].
      + cbn [fst snd]. split; [reflexivity|]. split; [exact FRu|]. split; assumption.
      + destruct (FE 0 ltac:(dlia)) as [FE1 FE2]. pose proof (fe_diff _ _ FE1).
        pose proof (flush_block_rel HFB HFBR u1 u2 0 FRu K1 K2 FE1 FE2 ltac:(dlia)) as (Eb & Ef1 & Ef2 & _).
        pose proof (flush_block_only_rel HFB HFBR u1 u2 0 FRu K1 K2 FE1 FE2 ltac:(dlia)) as (FRf & L1 & L2 & _).
        destruct (flush_block u1 0) as [f1 r1]. destruct (flush_block u2 0) as [f2 r2]. cbn [fst snd] in *. subst r2 f1 f2.
        destruct r1; cbn [fst snd]; (split; [reflexivity|]); (split; [exact FRf|]); split; assumption.
  Qed.
End RleRel.

Theorem deflate_rle_rel : forall c0, DEFLATE_RLE_REL c0.
Proof.
  intros c0 HC0 s1 s2 flush F1 F2 FR I1 I2 Hfl.
  exact (deflate_rle_rel0 c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk F1 F2 FR I1 I2 Hfl).
Qed.

End TaintD1.
