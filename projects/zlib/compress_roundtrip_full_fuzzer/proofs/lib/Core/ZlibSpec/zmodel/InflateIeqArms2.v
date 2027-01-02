(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [comment removed for export] *)
(*                           (round B of the 1.4 top, TrArms route P): rt14 REPLACE; I_LEN destructs the 1.4
   fast-path test (bits < 8 added).  Edit marked [14]. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.InflateInv
  Core.ZlibSpec.zmodel.InflateInvRun ubsan_halts.ZlibSpec.zmodel.InflateInvTab Core.ZlibSpec.zmodel.InflateInvDec
  Core.ZlibSpec.zmodel.InflateInvKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqKit Core.ZlibSpec.zmodel.InflateIeqArms1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition mstepI (win : arr) (st : arr * Z * fromptr * Z) : bool * (arr * Z * fromptr * Z) :=
  let '(ob, put, from, copy) := st in
  let v := match from with FWin i => arr_get win i | FOut i => arr_get ob i end in
  let ob := arr_set ob put v in
  let copy := wrap32 (copy - 1) in
  (negb (copy =? 0), (ob, put + 1, from_succ from, copy)).

Lemma match_copy_loop : forall win st, match_copy win st = loopZ (snd st) (mstepI win) st.
Proof. intros win st. reflexivity. Qed.

Lemma mc_win_ext_nat : forall k w1 w2 ob put i copy,
  (forall j, i <= j < i + Z.of_nat k -> arr_get w2 j = arr_get w1 j) ->
  loopZ (Z.of_nat k) (mstepI w2) (ob, put, FWin i, copy) = loopZ (Z.of_nat k) (mstepI w1) (ob, put, FWin i, copy).
Proof.
  induction k as [|k IH]; intros w1 w2 ob put i copy E.
  - rewrite !loopZ_le0 by lia. reflexivity.
  - rewrite !(loopZ_step (Z.of_nat (S k))) by lia. cbn [mstepI from_succ].
    rewrite (E i) by lia. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    destruct (negb (wrap32 (copy - 1) =? 0)); [| reflexivity].
    apply IH. intros j Hj. apply E. lia.
Qed.

Lemma mc_win_ext : forall w1 w2 ob put i copy,
  (forall j, i <= j < i + copy -> arr_get w2 j = arr_get w1 j) ->
  match_copy w2 (ob, put, FWin i, copy) = match_copy w1 (ob, put, FWin i, copy).
Proof.
  intros w1 w2 ob put i copy E. rewrite !match_copy_loop. cbn [snd].
  destruct (Z.le_gt_cases copy 0).
  - rewrite !loopZ_le0 by lia. reflexivity.
  - rewrite <- (Z2Nat.id copy) by lia. apply mc_win_ext_nat. intros j Hj. apply E. lia.
Qed.

Lemma mc_out_ext_nat : forall k w1 w2 ob put i copy,
  loopZ (Z.of_nat k) (mstepI w2) (ob, put, FOut i, copy) = loopZ (Z.of_nat k) (mstepI w1) (ob, put, FOut i, copy).
Proof.
  induction k as [|k IH]; intros w1 w2 ob put i copy.
  - rewrite !loopZ_le0 by lia. reflexivity.
  - rewrite !(loopZ_step (Z.of_nat (S k))) by lia. cbn [mstepI from_succ].
    replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    destruct (negb (wrap32 (copy - 1) =? 0)); [apply IH | reflexivity].
Qed.

Lemma mc_out_ext : forall w1 w2 ob put i copy,
  match_copy w2 (ob, put, FOut i, copy) = match_copy w1 (ob, put, FOut i, copy).
Proof.
  intros w1 w2 ob put i copy. rewrite !match_copy_loop. cbn [snd].
  destruct (Z.le_gt_cases copy 0).
  - rewrite !loopZ_le0 by lia. reflexivity.
  - rewrite <- (Z2Nat.id copy) by lia. apply mc_out_ext_nat.
Qed.

(* [comment removed for export] *)
Definition TVL (s : inflate_state) : Prop := TV LENS (is_codes s) (is_next s) (is_lencode s) (is_lenbits s).
Definition TVD (s : inflate_state) : Prop := TV DISTS (is_codes s) (is_next s) (is_distcode s) (is_distbits s).

(* [comment removed for export] *)
Definition CC (s : inflate_state) : Prop := TVL s /\ TVD s /\ WD s.

Section C2.
  Variables (iv : ivariant) (flush : Z).

  Ltac prep Hm SQ s1 s2 c r :=
    dstate1 s1; dstate2 s2; dcall c; dregs r; cdt_red; proj_cbn_in Hm; subst; seq_open SQ.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma I_MATCH : forall s1 s2 c d r, is_mode s1 = MATCH -> WD s1 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_MATCH iv (mkW s1 c r)) (arm_MATCH iv (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm HW SQ. prep Hm SQ s1 s2 c r.
    unfold WD in HW. proj_cbn_in HW. destruct HW as (W1 & W2 & W3 & HS). subst f_sane.
    unfold arm_MATCH. wred.
    destruct (r_left =? 0); wred; [weq_auto|].
    set (cp := wrap32 (r_out - r_left)). pose proof (wrap32_range (r_out - r_left)) as Hcp. change (wrap32 (r_out - r_left)) with cp in Hcp.
    destruct (Z.ltb_spec cp f_offset) as [LT|GE]; wred.
    - (* [comment removed for export] *)
      set (cq := wrap32 (f_offset - cp)). pose proof (wrap32_range (f_offset - cp)) as Hcq. change (wrap32 (f_offset - cp)) with cq in Hcq.
      replace (if iv_aux iv then true else true) with true by (destruct (iv_aux iv); reflexivity).
      destruct (Z.ltb_spec f_whave cq) as [FAR|NEAR]; bsimp; wred; [weq_auto|].
      destruct (Z.ltb_spec f_wnext cq) as [WR|NW]; wred.
      + rewrite (wrap32_id (cq - f_wnext)) by lia.
        set (c4 := if f_length <? cq - f_wnext then f_length else cq - f_wnext).
        assert (Hc4 : c4 <= cq - f_wnext) by (subst c4; destruct (Z.ltb_spec f_length (cq - f_wnext)); lia).
        set (cpy := if r_left <? c4 then r_left else c4).
        assert (Hcpy : cpy <= c4) by (subst cpy; destruct (Z.ltb_spec r_left c4); lia).
        rewrite (mc_win_ext f_window g_window) by (intros j Hj; apply WIq; lia).
        destruct (match_copy f_window _) as [[[ob put'] fr'] c']. wred.
        destruct (wrap32 (f_length - cpy) =? 0); wred; weq_auto.
      + set (c4 := if f_length <? cq then f_length else cq).
        assert (Hc4 : c4 <= cq) by (subst c4; destruct (Z.ltb_spec f_length cq); lia).
        set (cpy := if r_left <? c4 then r_left else c4).
        assert (Hcpy : cpy <= c4) by (subst cpy; destruct (Z.ltb_spec r_left c4); lia).
        rewrite (mc_win_ext f_window g_window) by (intros j Hj; apply WIq; lia).
        destruct (match_copy f_window _) as [[[ob put'] fr'] c']. wred.
        destruct (wrap32 (f_length - cpy) =? 0); wred; weq_auto.
    - (* [comment removed for export] *)
      rewrite (mc_out_ext f_window g_window).
      destruct (match_copy f_window _) as [[[ob put'] fr'] c']. wred.
      match goal with |- RREL ((if ?x =? 0 then _ else _) _) _ => destruct (x =? 0) end; wred; weq_auto.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Ltac cc_keep H := exact H.

  Lemma I_DISTEXT : forall s1 s2 c d r, is_mode s1 = DISTEXT -> CC s1 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_DISTEXT iv (mkW s1 c r)) (arm_DISTEXT iv (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm HC SQ. prep Hm SQ s1 s2 c r.
    unfold arm_DISTEXT, add_back. wred.
    destruct (negb (f_extra =? 0)); wred.
    - nb. destruct (iv_aux iv); wred; (apply I_MATCH; [reflexivity | exact (proj2 (proj2 HC)) | weq_auto]).
    - apply I_MATCH; [reflexivity | exact (proj2 (proj2 HC)) | weq_auto].
  Qed.

  (* [comment removed for export] *)
  Ltac hc1 HT := intros h; rewrite !code_at_cat; cbn [is_codes];
                 match goal with CO : forall i, _ -> arr_get _ i = arr_get _ i |- _ => exact (TV_read1 _ _ _ _ _ _ HT CO h) end.
  Ltac hc2 HT Hhere L NZ :=
    let L' := fresh in
    pose proof L as L'; rewrite Hhere, code_at_cat in L'; cbn [is_codes] in L';
    intros h; rewrite !code_at_cat; cbn [is_codes]; rewrite Hhere, code_at_cat; cbn [is_codes];
    match goal with CO : forall i, _ -> arr_get _ i = arr_get _ i |- _ =>
      apply (TV_read2 _ _ _ _ _ _ HT CO); [exact L' | first [exact NZ | (left; reflexivity) | (right; rewrite Hhere, code_at_cat in NZ; exact NZ)]] end.

  Lemma I_DIST : forall s1 s2 c d r, is_mode s1 = DIST -> CC s1 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_DIST iv (mkW s1 c r)) (arm_DIST iv (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r Hm HC SQ. prep Hm SQ s1 s2 c r.
    pose proof (proj1 (proj2 HC)) as HT. unfold TVD in HT. proj_cbn_in HT.
    unfold arm_DIST, add_back. wred.
    dc ltac:(hc1 HT).
    destruct (Z.eqb_spec (Z.land (code_op here) 240) 0) as [L|L]; bsimp; wred.
    - (* [comment removed for export] *)
      dc ltac:(hc2 HT Hhere L L).
      destruct (iv_aux iv); wred; destruct (negb (Z.land (code_op here0) 64 =? 0)); wred;
        first [weq_auto | (apply I_DISTEXT; [reflexivity | exact HC | weq_auto])].
    - destruct (iv_aux iv); wred; destruct (negb (Z.land (code_op here) 64 =? 0)); wred;
        first [weq_auto | (apply I_DISTEXT; [reflexivity | exact HC | weq_auto])].
  Qed.

  (* E1 respec: LENEXT writes was only in the variant that keeps the auxiliary fields (ivar_ref, the only variant);
     SEQX's was conjunct (live in DIST / DISTEXT / MATCH) needs that write. Declared here so that only I_LENEXT and
     the arms that reach it (I_LEN, I_LEN_) take it. *)
  Hypothesis AUX : iv_aux iv = true.

  Lemma I_LENEXT : forall s1 s2 c d r, is_mode s1 = LENEXT -> CC s1 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_LENEXT iv (mkW s1 c r)) (arm_LENEXT iv (mkW s2 (cdt c d) r)).
  Proof using iv AUX.
    intros s1 s2 c d r Hm HC SQ. prep Hm SQ s1 s2 c r.
    unfold arm_LENEXT, add_back. wred.
    destruct (negb (f_extra =? 0)); wred.
    - nb. rewrite AUX; wred; (apply I_DIST; [reflexivity | exact HC | weq_auto]).
    - rewrite AUX; wred; (apply I_DIST; [reflexivity | exact HC | weq_auto]).
  Qed.

  (* [comment removed for export] *)
  Hypothesis FASTC : forall s1 s2 c d r, is_mode s1 = LEN -> CC s1 -> SEQX (chk_guard s1 r) s1 s2 ->
    WEQ (LOAD (inflate_fast (RESTORE (mkW s1 c r)))) (LOAD (inflate_fast (RESTORE (mkW s2 (cdt c d) r)))).

  Lemma I_LEN : forall s1 s2 c d r, is_mode s1 = LEN -> CC s1 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_LEN iv (mkW s1 c r)) (arm_LEN iv (mkW s2 (cdt c d) r)).
  Proof using iv AUX FASTC.
    intros s1 s2 c d r Hm HC SQ. pose proof (FASTC s1 s2 c d r Hm HC SQ) as HF. prep Hm SQ s1 s2 c r. cdt_red_in HF.
    pose proof (proj1 HC) as HTL. unfold TVL in HTL. proj_cbn_in HTL.
    unfold arm_LEN, add_back, set_back. wred.
    (* [14] the 1.4 fast-path test has a fourth conjunct (bits < 8) *)
    match goal with |- context [iv_fast iv && ?a && ?b && ?c] => destruct (iv_fast iv && a && b && c) end; wred.
    - (* [comment removed for export] *)
      cbv beta iota delta [amodify].
      match goal with |- RREL (_ ?W1) (_ ?W2) =>
        destruct W1 as [s1' c1' r1'] eqn:E1; destruct W2 as [s2' c2' r2'] eqn:E2 end.
      destruct HF as (Ec & Er & SQ'). cbn [w_c w_r w_s] in Ec, Er, SQ'. subst r2'.
      clear E1 E2.
      dstate1x s1'. dstate2x s2'. dcallx c1'. dregsx r1'.
      destruct c2' as [e_input e_next_in e_avail_in e_outbuf e_next_out e_avail_out e_total_in e_total_out e_adler e_data_type e_msg].
      cbv beta iota delta [cdt icset_data_type ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in Ec.
      injection Ec; intros; subst.
      unfold SEQX, icoreq in SQ'. proj_cbn_in SQ'.
      destruct SQ' as (CORE & REST). injection CORE; clear CORE; intros -> -> -> -> -> -> -> -> -> -> -> -> -> -> -> -> -> -> -> -> ->.
      wred. destruct (x_mode =? TYPE); destruct (iv_aux iv); wred; weq_split; try apply REST; try reflexivity.
    - (* [comment removed for export] *)
      (* E1 respec: AUX fixes the variant (a destruct would replace the section hypothesis AUX in the context) *)
      rewrite AUX; wred.
      dc ltac:(hc1 HTL).
      destruct (negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0)) eqn:LK; wred.
      + apply andb_prop in LK. destruct LK as [NZ L]. apply Z.eqb_eq in L.
        assert (NZ' : code_op here <> 0) by (intros X; rewrite X in NZ; discriminate NZ). clear NZ.
        dc ltac:(hc2 HTL Hhere L NZ').
        destruct (code_op here0 =? 0); wred; [weq_auto|].
        destruct (negb (Z.land (code_op here0) 32 =? 0)); wred; [weq_auto|].
        destruct (negb (Z.land (code_op here0) 64 =? 0)); wred; [weq_auto|].
        apply I_LENEXT; [reflexivity | exact HC | weq_auto].
      + destruct (code_op here =? 0); wred; [weq_auto|].
        destruct (negb (Z.land (code_op here) 32 =? 0)); wred; [weq_auto|].
        destruct (negb (Z.land (code_op here) 64 =? 0)); wred; [weq_auto|].
        apply I_LENEXT; [reflexivity | exact HC | weq_auto].
  Qed.

  Lemma I_LEN_ : forall s1 s2 c d r, is_mode s1 = LEN_ -> CC s1 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_LEN_ iv (mkW s1 c r)) (arm_LEN_ iv (mkW s2 (cdt c d) r)).
  Proof using iv AUX FASTC.
    intros s1 s2 c d r Hm HC SQ. prep Hm SQ s1 s2 c r. unfold arm_LEN_. wred.
    apply I_LEN; [reflexivity | exact HC | weq_auto].
  Qed.
End C2.
