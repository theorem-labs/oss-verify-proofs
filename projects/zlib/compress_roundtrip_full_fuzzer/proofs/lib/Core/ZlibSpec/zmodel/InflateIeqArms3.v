(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, TrArms route P,           s3): rt14 REPLACE; the proof meets
   the 1.4 arms of rt14 spec/zmodel/InflateArms (LEN's fast path needs bits < 8).  Edits marked [14]. *)
(** * Spec/InflateIeqArms3 — garbage congruence of [inflate()]'s arms, III (M-c; mc6, wave zr9):
    the dynamic-table chain TABLE -> LENLENS -> CODELENS (-> LEN_).  The two [inflate_table]
    calls of CODELENS and the one of LENLENS are related by the lead's [ItCovExt.inflate_table_rel]
    (statement (A) of Spec/InftreesCoverage): same return code, and on success the same extent /
    root bits and tables agreeing on every cell of the extent; its hypotheses (lens cells in
    range ...) come from the first run's invariant [pinv], which these three lemmas therefore
    take (the loops' exits: Spec/InflateInvArms5-6 [LL1] [LL2] [LLc]).
    PURE; ASSUMES the Section hypothesis FASTC (inflate_fast, Spec/InflateIeqFast). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ItableModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase Core.ZlibSpec.zmodel.InflateGarb
  ubsan_halts.ZlibSpec.zmodel.InftreesCoverage ubsan_halts.ZlibSpec.zmodel.ItCovPre
  ubsan_halts.ZlibSpec.zmodel.ItCovIface ubsan_halts.ZlibSpec.zmodel.ItCovMain ubsan_halts.ZlibSpec.zmodel.ItCovExt
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvRun ubsan_halts.ZlibSpec.zmodel.InflateInvTab
  Core.ZlibSpec.zmodel.InflateInvDec Core.ZlibSpec.zmodel.InflateInvKit ubsan_halts.ZlibSpec.zmodel.InflateInvCov
  ubsan_halts.ZlibSpec.zmodel.InflateInvTbl Core.ZlibSpec.zmodel.InflateInvArms5 Core.ZlibSpec.zmodel.InflateInvArms6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqKit Core.ZlibSpec.zmodel.InflateIeqArms1 Core.ZlibSpec.zmodel.InflateIeqArms2.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope am_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* ====================================================================== *)
(** ** two loops in lock step *)
(* ====================================================================== *)

Lemma loopZ_lock_nat : forall {A} (R : A -> A -> Prop) (step : A -> bool * A) k a1 a2,
  R a1 a2 ->
  (forall a1 a2, R a1 a2 -> fst (step a1) = fst (step a2) /\ R (snd (step a1)) (snd (step a2))) ->
  R (loopZ (Z.of_nat k) step a1) (loopZ (Z.of_nat k) step a2).
Proof.
  intros A R step k. induction k as [|k IH]; intros a1 a2 H HS.
  - rewrite !loopZ_le0 by lia. exact H.
  - rewrite !(loopZ_step (Z.of_nat (S k))) by lia. destruct (HS a1 a2 H) as [E HR].
    destruct (step a1) as [c1 b1]; destruct (step a2) as [c2 b2]. cbn [fst snd] in E, HR. subst c2.
    replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    destruct c1; [apply IH; [exact HR | exact HS] | exact HR].
Qed.

Lemma loopZ_lock : forall {A} (R : A -> A -> Prop) (step : A -> bool * A) n a1 a2,
  R a1 a2 ->
  (forall a1 a2, R a1 a2 -> fst (step a1) = fst (step a2) /\ R (snd (step a1)) (snd (step a2))) ->
  R (loopZ n step a1) (loopZ n step a2).
Proof.
  intros A R step n a1 a2 H HS. destruct (Z.le_gt_cases n 0).
  - rewrite !loopZ_le0 by lia. exact H.
  - rewrite <- (Z2Nat.id n) by lia. apply loopZ_lock_nat; assumption.
Qed.

(** CODELENS's repeat fill on related [lens] arrays *)
Definition lrstep (B : Z) (st : arr * Z * Z) : bool * (arr * Z * Z) :=
  let '(lens, have, copy) := st in
  if negb (copy =? 0) then (true, (arr_set lens have (wrap16 B), wrap32 (have + 1), wrap32 (copy - 1)))
  else (false, (lens, have, copy)).

Definition LREL (st1 st2 : arr * Z * Z) : Prop :=
  let '(l1, h1, c1) := st1 in let '(l2, h2, c2) := st2 in
  h2 = h1 /\ c2 = c1 /\ arr_len l2 = arr_len l1 /\ 0 <= h1 /\ 0 <= c1 /\ h1 + c1 <= arr_len l1 /\ arr_len l1 = 320
  /\ (forall i, 0 <= i -> i < 19 \/ i < h1 -> arr_get l2 i = arr_get l1 i).

Lemma lrstep_lock : forall B a1 a2, LREL a1 a2 -> fst (lrstep B a1) = fst (lrstep B a2) /\ LREL (snd (lrstep B a1)) (snd (lrstep B a2)).
Proof.
  intros B [[l1 h1] c1] [[l2 h2] c2] (-> & -> & L & Hh & Hc & Hhc & HL & E). unfold lrstep.
  destruct (Z.eqb_spec c1 0) as [->|C]; cbn [negb fst snd].
  - split; [reflexivity|]. unfold LREL. repeat split; try assumption; lia.
  - split; [reflexivity|]. unfold LREL. rewrite !arr_len_set.
    rewrite (wrap32_id (h1 + 1)) by lia. rewrite (wrap32_id (c1 - 1)) by lia.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact L|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HL|].
    intros i Hi Hi'. rewrite !arr_get_set. unfold arr_inb. rewrite L.
    destruct (Z.eqb_spec h1 i) as [<-|NE]; cbn [andb].
    + replace ((0 <=? h1) && (h1 <? arr_len l1)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). reflexivity.
    + apply E; lia.
Qed.

Lemma lens_repeat_rel : forall copy B l1 l2 h,
  arr_len l2 = arr_len l1 -> 0 <= h -> 0 <= copy -> h + copy <= arr_len l1 -> arr_len l1 = 320 ->
  (forall i, 0 <= i -> i < 19 \/ i < h -> arr_get l2 i = arr_get l1 i) ->
  LREL (loopZ copy (lrstep B) (l1, h, copy)) (loopZ copy (lrstep B) (l2, h, copy)).
Proof.
  intros copy B l1 l2 h L Hh Hc Hhc HL E. apply loopZ_lock; [| intros; apply lrstep_lock; assumption].
  unfold LREL. repeat split; assumption.
Qed.

Lemma lens_repeat_eq : forall copy B w, lens_repeat copy B w =
  ARun tt (wset_s w (let '(lens, have, _) := loopZ copy (lrstep B) (is_lens (w_s w), is_have (w_s w), copy) in
                      iset_have (iset_lens (w_s w) lens) have)).
Proof. intros copy B w. reflexivity. Qed.

(** [wrap32 x <= x] for the loop counters *)
Lemma wrap32_le : forall x, 0 <= x -> wrap32 x <= x.
Proof. intros x Hx. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_le; lia. Qed.

Section C3.
  Variables (iv : ivariant) (flush : Z) (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Local Notation pinv := (pinv NI NO WN TOT0).
  (* E1 respec: InflateIeqArms2's arms after LEN need the auxiliary-field variant (was) *)
  Hypothesis AUX : iv_aux iv = true.
  Hypothesis FASTC : forall s1 s2 c d r, is_mode s1 = LEN -> CC s1 -> SEQX (chk_guard s1 r) s1 s2 ->
    WEQ (LOAD (inflate_fast (RESTORE (mkW s1 c r)))) (LOAD (inflate_fast (RESTORE (mkW s2 (cdt c d) r)))).

  Ltac prep Hm SQ s1 s2 c r :=
    dstate1 s1; dstate2 s2; dcall c; dregs r; cdt_red; proj_cbn_in Hm; subst; seq_open SQ.

  (* ------------------------------------------------------------------ *)
  (** *** LENLENS's two whiles *)
  (* ------------------------------------------------------------------ *)

  Lemma I_lw1 : forall k s1 s2 c d r, is_mode s1 = LENLENS -> 0 <= is_have s1 -> is_ncode s1 <= 19 -> arr_len (is_lens s1) = 320 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (lenlens_while1 k (mkW s1 c r)) (lenlens_while1 k (mkW s2 (cdt c d) r)).
  Proof.
    induction k as [|k IH]; intros s1 s2 c d r Hm Hh Hn HL SQ.
    { cbn [lenlens_while1 aret RREL]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact SQ. }
    prep Hm SQ s1 s2 c r. cbn [is_have is_ncode is_lens] in Hh, Hn, HL.
    cbn [lenlens_while1]. wred.
    destruct (Z.ltb_spec f_have f_ncode) as [LT|GE]; wred; [| weq_auto].
    nb.
    pose proof (order_range f_have ltac:(lia)) as OR.
    apply IH; cbn [is_mode is_have is_ncode is_lens]; [reflexivity | apply wrap32_range | exact Hn | rewrite arr_len_set; exact HL | weq_auto].
    - rewrite !arr_len_set. exact ALl.
    - intros _ j Hj. pose proof (wrap32_le (f_have + 1) ltac:(lia)).
      rewrite !arr_get_set. unfold arr_inb. rewrite ALl, HL.
      destruct (Z.eqb_spec (arr_get order_a f_have) (arr_get order_a j)) as [EQ|NE]; cbn [andb].
      + replace ((0 <=? arr_get order_a f_have) && (arr_get order_a f_have <? 320)) with true
          by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). reflexivity.
      + apply LL. destruct (Z.eq_dec j f_have); [subst; congruence | lia].
  Qed.

  Lemma I_lw2 : forall k s1 s2 c d r, is_mode s1 = LENLENS -> 0 <= is_have s1 -> arr_len (is_lens s1) = 320 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (lenlens_while2 k (mkW s1 c r)) (lenlens_while2 k (mkW s2 (cdt c d) r)).
  Proof.
    induction k as [|k IH]; intros s1 s2 c d r Hm Hh HL SQ.
    { cbn [lenlens_while2 aret RREL]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact SQ. }
    prep Hm SQ s1 s2 c r. cbn [is_have is_lens] in Hh, HL.
    cbn [lenlens_while2]. wred.
    destruct (Z.ltb_spec f_have 19) as [LT|GE]; wred; [| weq_auto].
    pose proof (order_range f_have ltac:(lia)) as OR.
    apply IH; cbn [is_mode is_have is_lens]; [reflexivity | apply wrap32_range | rewrite arr_len_set; exact HL | weq_auto].
    - rewrite !arr_len_set. exact ALl.
    - intros _ j Hj. pose proof (wrap32_le (f_have + 1) ltac:(lia)).
      rewrite !arr_get_set. unfold arr_inb. rewrite ALl, HL.
      destruct (Z.eqb_spec (arr_get order_a f_have) (arr_get order_a j)) as [EQ|NE]; cbn [andb].
      + replace ((0 <=? arr_get order_a f_have) && (arr_get order_a f_have <? 320)) with true
          by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). reflexivity.
      + apply LL. destruct (Z.eq_dec j f_have); [subst; congruence | lia].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** CODELENS's while (the body inlined) *)
  (* ------------------------------------------------------------------ *)

  Definition TVC (s : inflate_state) : Prop := TV CODES (is_codes s) (is_next s) (is_lencode s) (is_lenbits s).

  Ltac hc1 HT := intros h; rewrite !code_at_cat; cbn [is_codes];
                 match goal with CO : forall i, _ -> arr_get _ i = arr_get _ i |- _ => exact (TV_read1 _ _ _ _ _ _ HT CO h) end.

  Lemma I_cw : forall k s1 s2 c d r, is_mode s1 = CODELENS -> 0 <= is_have s1 -> is_nlen s1 + is_ndist s1 <= 320 ->
    arr_len (is_lens s1) = 320 -> TVC s1 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (codelens_while k (mkW s1 c r)) (codelens_while k (mkW s2 (cdt c d) r)).
  Proof.
    induction k as [|k IH]; intros s1 s2 c d r Hm Hh Hnd HL HT SQ.
    { cbn [codelens_while aret RREL]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact SQ. }
    prep Hm SQ s1 s2 c r. cbn [is_have is_nlen is_ndist is_lens] in Hh, Hnd, HL. unfold TVC in HT. proj_cbn_in HT.
    cbn [codelens_while]. unfold codelens_body. wred.
    destruct (Z.ltb_spec f_have (f_nlen + f_ndist)) as [LT|GE]; wred; [| weq_auto].
    dc ltac:(hc1 HT).
    destruct (code_val here <? 16); wred.
    { (* a length *)
      apply IH; cbn [is_mode is_have is_nlen is_ndist is_lens is_codes is_next is_lencode is_lenbits];
        [reflexivity | apply wrap32_range | lia | rewrite arr_len_set; exact HL | exact HT | weq_auto].
      - rewrite !arr_len_set. exact ALl.
      - intros _ i Hi Hi'. pose proof (wrap32_le (f_have + 1) ltac:(lia)).
        rewrite !arr_get_set. unfold arr_inb. rewrite ALl, HL.
        destruct (Z.eqb_spec f_have i) as [<-|NE]; cbn [andb].
        + replace ((0 <=? f_have) && (f_have <? 320)) with true
            by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). reflexivity.
        + apply CL; lia. }
    (* a repeat: which one, its count, then the fill (common tail) *)
    Ltac rtail IH HL HT ALl CL :=
      match goal with |- context [?nl + ?nd <? ?hv + ?cp] =>
        lazymatch cp with _ + BITSv ?h ?n => pose proof (BITSv_root h n ltac:(lia)) end;
        destruct (Z.ltb_spec (nl + nd) (hv + cp)) as [?OV|?OK]; wred; [weq_auto|];
        rewrite !lens_repeat_eq; cbv beta iota delta [wset_s w_s w_c w_r is_lens is_have iset_have iset_lens];
        lazymatch goal with |- RREL ?X ?Y =>
        match X with context [loopZ cp (lrstep ?B) (?l1, hv, cp)] =>
        match Y with context [loopZ cp (lrstep B) (?l2, hv, cp)] =>
          let LK := fresh "LK" in let L1 := fresh "L" in let L2 := fresh "L" in
          set (L1 := loopZ cp (lrstep B) (l1, hv, cp)); set (L2 := loopZ cp (lrstep B) (l2, hv, cp));
          pose proof (lens_repeat_rel cp B l1 l2 hv ALl ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) CL : LREL L1 L2) as LK;
          clearbody L1 L2; destruct L1 as [[?l1' ?h1'] ?c1']; destruct L2 as [[?l2' ?h2'] ?c2'];
          unfold LREL in LK; destruct LK as (-> & -> & ?AL' & ?Hh1 & ?Hc1 & ?Hhc1 & ?HL1 & ?CL');
          wred; apply IH; cbn [is_mode is_have is_nlen is_ndist is_lens is_codes is_next is_lencode is_lenbits];
          [reflexivity | exact Hh1 | lia | exact HL1 | exact HT | weq_auto]
        end end end
      end.
    destruct (code_val here =? 16); wred.
    { nb. destruct (Z.eqb_spec f_have 0) as [->|NZ]; bsimp; wred; [weq_auto|].
      rewrite (CL (f_have - 1)) by lia.
      rtail IH HL HT ALl CL. }
    destruct (code_val here =? 17); wred.
    { nb. rtail IH HL HT ALl CL. }
    nb. rtail IH HL HT ALl CL.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** what the first run's invariant gives the readers *)
  (* ------------------------------------------------------------------ *)

  Lemma CC_of_pinv : forall s c r, pinv (mkW s c r) -> codes_live (is_mode s) = true -> CC s.
  Proof.
    intros s c r PI L. destruct PI as (_ & LR & SI & _). cbn [w_s] in SI. apply LRNGq_S in LR.
    pose proof SI as SI0. destruct SI as (Wh & Wn & _ & QT & _). specialize (QT L). unfold tables_ok in QT.
    unfold CC, TVL, TVD, WD, TV.
    destruct (tables_ok_cases _ _ _ _ _ _ QT) as [(E1 & E2 & -> & -> & _ & _) | (o2 & E1 & E2 & R & R2 & T1 & T2)]; rewrite E1, E2.
    - split; [lia|]. split; [lia|]. unfold SRNGq in LR. repeat split; try lia.
    - rewrite E1 in T1. rewrite E2 in T2. split; [exists o2; split; [lia|]; split; [lia | exact T1]|].
      split; [exists (is_next s - o2); split; [lia|]; split; [lia | exact T2]|].
      unfold SRNGq in LR. repeat split; try lia.
  Qed.

  Lemma TVC_of_pinv : forall s c r, pinv (mkW s c r) -> is_mode s = CODELENS -> TVC s.
  Proof.
    intros s c r PI M. destruct PI as (_ & _ & SI & _). cbn [w_s] in SI.
    destruct (code_tab s SI M) as (E & NX & T). unfold TVC, TV. rewrite E.
    exists (is_next s). split; [lia|]. split; [lia | exact T].
  Qed.

  Lemma WD_of_pinv : forall s c r, pinv (mkW s c r) -> WD s.
  Proof.
    intros s c r PI. destruct PI as (_ & LR & SI & _). cbn [w_s] in SI. apply LRNGq_S in LR.
    destruct SI as (Wh & Wn & _). unfold SRNGq in LR. unfold WD. repeat split; try lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** CODELENS *)
  (* ------------------------------------------------------------------ *)

  (** the arm after its while (verbatim), so the two halves can be treated apart *)
  Definition clt_k : AM unit :=
    do s <- gs (fun s => s) ;
    if is_mode s =? BAD then aret tt
    else if arr_get (is_lens s) 256 =? 0 then go_bad MSG_invalid_code_missing_end_of_block
    else
      let '(ret, tbl, next, lenbits, work) :=
        inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) in
      us (fun s => iset_work (iset_lenbits (iset_next (iset_lencode (iset_codes s tbl) (CDyn 0)) next) lenbits) work) ;;
      ur (fun r => irset_ret r ret) ;;
      if negb (ret =? 0) then go_bad MSG_invalid_literal_lengths_set
      else
        do s <- gs (fun s => s) ;
        let '(ret, tbl, next, distbits, work) :=
          inflate_table DISTS (is_lens s) (is_nlen s) (is_ndist s) (is_codes s) (is_next s) 6 (is_work s) in
        us (fun s => iset_work (iset_distbits (iset_next (iset_distcode (iset_codes s tbl) (CDyn (is_next s))) next) distbits) work) ;;
        ur (fun r => irset_ret r ret) ;;
        if negb (ret =? 0) then go_bad MSG_invalid_distances_set
        else
          set_mode LEN_ ;;
          if iv_flush_exits iv && (flush =? Z_TREES) then aleave else arm_LEN_ iv.
  Lemma arm_CODELENS_eq : arm_CODELENS iv flush = (codelens_while 321%nat ;; clt_k)%am.
  Proof. unfold arm_CODELENS, clt_k. reflexivity. Qed.

  Lemma I_CLTk : forall s1 s2 c d r, pinv (mkW s1 c r) ->
    is_mode s1 = BAD \/ (is_mode s1 = CODELENS /\ is_nlen s1 + is_ndist s1 <= is_have s1) ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (clt_k (mkW s1 c r)) (clt_k (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r PI [Hm|[Hm HV]] SQ.
    { prep Hm SQ s1 s2 c r. unfold clt_k. wred. replace (BAD =? BAD) with true by reflexivity. wred. weq_auto. }
    prep Hm SQ s1 s2 c r. cbn [is_nlen is_ndist is_have] in HV. pinv_open PI. sinv_triage.
    destruct Qcodelens as (QN & QD & QH & QCT & QL15).
    assert (HVE : f_have = f_nlen + f_ndist) by lia. clear HV QH.
    unfold clt_k. wred. replace (CODELENS =? BAD) with false by reflexivity. wred.
    rewrite (CL 256) by lia.
    destruct (Z.eqb_spec (arr_get f_lens 256) 0) as [E256|E256]; wred; [weq_auto|].
    (* the literal/length table, both runs *)
    assert (pN : 0 <= f_nlen <= 288) by (clear - QN; lia).
    assert (pAg : forall s, 0 <= s < f_nlen -> arr_get f_lens (0 + s) = arr_get g_lens (0 + s)).
    { intros s Hs. symmetry. apply CL; clear - Hs HVE QD; lia. }
    assert (pLv : forall s, 0 <= s < f_nlen -> 0 <= arr_get f_lens (0 + s) <= 15).
    { intros s Hs. rewrite Z.add_0_l. apply QL15. clear - Hs HVE QD. lia. }
    assert (pC : LENS = CODES -> f_nlen <= 19 /\ 9 = 7 /\ (forall s, 0 <= s < f_nlen -> arr_get f_lens (0 + s) <= 7)) by (intros X; discriminate X).
    assert (pD : LENS = DISTS -> f_nlen <= 32) by (intros X; discriminate X).
    assert (pB : 1 <= 9 <= 15) by (clear; lia).
    assert (p0 : 0 <= 0) by (clear; lia).
    assert (pR : 0 + it_room LENS <= arr_len f_codes) by (cbn [it_room]; unfold ENOUGH_LENS; rewrite Acodes; clear; lia).
    assert (pR2 : 0 + it_room LENS <= arr_len g_codes) by (rewrite ALc; exact pR).
    assert (pW : f_nlen <= arr_len f_work) by (rewrite Awork; clear - QN; lia).
    assert (pW2 : f_nlen <= arr_len g_work) by (rewrite ALw; exact pW).
    pose proof (inflate_table_rel LENS f_lens g_lens 0 f_nlen f_codes g_codes 0 9 f_work g_work pN pAg pLv pC pD pB p0 pR pR2 pW pW2) as R1.
    pose proof (inflate_table_lengths LENS f_lens 0 f_nlen f_codes 0 9 f_work) as LEN1. cbv zeta in LEN1.
    pose proof (inflate_table_lengths LENS g_lens 0 f_nlen g_codes 0 9 g_work) as LEN1'. cbv zeta in LEN1'.
    pose proof (inflate_table_fail_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work) as FL1. cbv zeta in FL1.
    pose proof (inflate_table_fail_shape LENS g_lens 0 f_nlen g_codes 0 9 g_work) as FL1'. cbv zeta in FL1'.
    pose proof (tab_ok_of_shape LENS f_lens 0 f_nlen f_codes 0 9 f_work pN pLv pC pD pB p0 pR pW) as TS1.
    clear pAg pC pD pB pR pR2 pW pW2.
    destruct (inflate_table LENS f_lens 0 f_nlen f_codes 0 9 f_work) as [[[[ret1 tbl1] nx1] lb1] wk1] eqn:IT1.
    destruct (inflate_table LENS g_lens 0 f_nlen g_codes 0 9 g_work) as [[[[ret2 tbl2] nx2] lb2] wk2] eqn:IT2.
    cbn [fst snd] in R1, LEN1, LEN1', FL1, FL1', TS1. destruct R1 as [<- R1]. destruct LEN1 as [LT1 LW1]. destruct LEN1' as [LT1' LW1'].
    wred. destruct (Z.eqb_spec ret1 0) as [R0|R0]; bsimp; wred.
    2:{ destruct (FL1 R0) as [-> ->]. destruct (FL1' R0) as [-> ->]. weq_auto; [rewrite LW1, LW1'; exact ALw | rewrite LT1, LT1'; exact ALc]. }
    destruct (R1 R0) as (<- & <- & Hlb & _ & Hnx & AG1 & OUT1).
    destruct (TS1 R0) as (TL1 & BL1 & NX1 & _ & _). cbn [it_room] in NX1, Hnx. unfold ENOUGH_LENS in NX1, Hnx.
    (* the distance table, both runs *)
    assert (qN : 0 <= f_ndist <= 288) by (clear - QD; lia).
    assert (qAg : forall s, 0 <= s < f_ndist -> arr_get f_lens (f_nlen + s) = arr_get g_lens (f_nlen + s)).
    { intros s Hs. symmetry. apply CL; clear - Hs HVE QN; lia. }
    assert (qLv : forall s, 0 <= s < f_ndist -> 0 <= arr_get f_lens (f_nlen + s) <= 15).
    { intros s Hs. apply QL15. clear - Hs HVE QN. lia. }
    assert (qC : DISTS = CODES -> f_ndist <= 19 /\ 6 = 7 /\ (forall s, 0 <= s < f_ndist -> arr_get f_lens (f_nlen + s) <= 7)) by (intros X; discriminate X).
    assert (qD : DISTS = DISTS -> f_ndist <= 32) by (intros _; clear - QD; lia).
    assert (qB : 1 <= 6 <= 15) by (clear; lia).
    assert (q0 : 0 <= nx1) by (clear - Hnx; lia).
    assert (qR : nx1 + it_room DISTS <= arr_len tbl1) by (cbn [it_room]; unfold ENOUGH_DISTS; rewrite LT1, Acodes; clear - Hnx; lia).
    assert (qR2 : nx1 + it_room DISTS <= arr_len tbl2) by (rewrite LT1', ALc, <- LT1; exact qR).
    assert (qW : f_ndist <= arr_len wk1) by (rewrite LW1, Awork; clear - QD; lia).
    assert (qW2 : f_ndist <= arr_len wk2) by (rewrite LW1', ALw, <- LW1; exact qW).
    pose proof (inflate_table_rel DISTS f_lens g_lens f_nlen f_ndist tbl1 tbl2 nx1 6 wk1 wk2 qN qAg qLv qC qD qB q0 qR qR2 qW qW2) as R2.
    pose proof (inflate_table_lengths DISTS f_lens f_nlen f_ndist tbl1 nx1 6 wk1) as LEN2. cbv zeta in LEN2.
    pose proof (inflate_table_lengths DISTS g_lens f_nlen f_ndist tbl2 nx1 6 wk2) as LEN2'. cbv zeta in LEN2'.
    pose proof (inflate_table_fail_shape DISTS f_lens f_nlen f_ndist tbl1 nx1 6 wk1) as FL2. cbv zeta in FL2.
    pose proof (inflate_table_fail_shape DISTS g_lens f_nlen f_ndist tbl2 nx1 6 wk2) as FL2'. cbv zeta in FL2'.
    pose proof (tab_ok_of_shape DISTS f_lens f_nlen f_ndist tbl1 nx1 6 wk1 qN qLv qC qD qB q0 qR qW) as TS2.
    clear qAg qC qD qB qR qR2 qW qW2.
    destruct (inflate_table DISTS f_lens f_nlen f_ndist tbl1 nx1 6 wk1) as [[[[rd1 tb1] ny1] db1] wl1] eqn:IT3.
    destruct (inflate_table DISTS g_lens f_nlen f_ndist tbl2 nx1 6 wk2) as [[[[rd2 tb2] ny2] db2] wl2] eqn:IT4.
    cbn [fst snd] in R2, LEN2, LEN2', FL2, FL2', TS2. destruct R2 as [<- R2]. destruct LEN2 as [LT2 LW2]. destruct LEN2' as [LT2' LW2'].
    wred. destruct (Z.eqb_spec rd1 0) as [Q0|Q0]; bsimp; wred.
    2:{ destruct (FL2 Q0) as [-> ->]. destruct (FL2' Q0) as [-> ->]. weq_auto; [rewrite LW2, LW2', LW1, LW1'; exact ALw | rewrite LT2, LT2', LT1, LT1'; exact ALc]. }
    destruct (R2 Q0) as (<- & <- & Hdb & _ & Hny & AG2 & OUT2).
    destruct (TS2 Q0) as (TD2 & BD2 & NX2 & _ & _). cbn [it_room] in NX2, Hny. unfold ENOUGH_DISTS in NX2, Hny.
    (* the two tables agree below the new extent; the first run's are valid *)
    assert (AG : forall i, 0 <= i < ny1 -> arr_get tb2 i = arr_get tb1 i).
    { intros i Hi. destruct (Z_lt_le_dec i nx1) as [Hl|Hl].
      - assert (Ho : ~ (nx1 <= i < ny1)) by (clear - Hl; lia). destruct (OUT2 i Ho) as [-> ->]. symmetry. apply AG1. clear - Hi Hl; lia.
      - symmetry. apply AG2. clear - Hi Hl; lia. }
    assert (TL2 : tab_ok LENS (cat tb1 (CDyn 0)) lb1 nx1 = true).
    { apply (tab_ok_ext LENS (cat tbl1 (CDyn 0))). 2:{ replace nx1 with (nx1 - 0) by (clear; lia). exact TL1. }
      intros i Hi. cbn [cat]. Transparent cat. unfold cat. refine (proj1 (OUT2 _ _)). clear - Hi; lia. }
    assert (HCC : CC (mkIS LEN_ f_last f_wrap f_havedict f_flags f_dmax f_check f_total f_head f_wbits f_wsize f_whave f_wnext
                         f_window f_window_blk f_hold f_bits f_length f_offset f_extra (CDyn 0) (CDyn nx1) lb1 db1
                         f_ncode f_nlen f_ndist f_have ny1 f_lens wl1 tb1 f_sane f_back f_was f_self_blk)).
    { unfold CC, TVL, TVD, TV, WD. cbn [is_codes is_next is_lencode is_lenbits is_distcode is_distbits is_whave is_wsize is_wnext is_sane].
      split; [exists nx1; split; [clear; lia|]; split; [clear - Hny NX2; lia | exact TL2]|].
      split; [exists (ny1 - nx1); split; [exact q0|]; split; [clear; lia | exact TD2]|].
      repeat split; first [exact Ssane | (clear - Wh Wn Swnh; lia)]. }
    destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred.
    - weq_auto; [rewrite LW2, LW2', LW1, LW1'; exact ALw | rewrite LT2, LT2', LT1, LT1'; exact ALc].
    - apply (I_LEN_ iv AUX FASTC); [reflexivity | exact HCC | weq_auto; [rewrite LW2, LW2', LW1, LW1'; exact ALw | rewrite LT2, LT2', LT1, LT1'; exact ALc]].
  Qed.

  Lemma I_CODELENS : forall s1 s2 c d r, pinv (mkW s1 c r) -> is_mode s1 = CODELENS ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_CODELENS iv flush (mkW s1 c r)) (arm_CODELENS iv flush (mkW s2 (cdt c d) r)).
  Proof using iv flush NI NO WN TOT0 NI32 NO32 AUX FASTC.
    intros s1 s2 c d r PI Hm SQ. rewrite arm_CODELENS_eq. unfold abind.
    pose proof (LLc NI NO WN TOT0 NI32 NO32 321 _ PI Hm) as WL.
    assert (F : 0 <= is_have s1 /\ is_nlen s1 + is_ndist s1 <= 320 /\ arr_len (is_lens s1) = 320).
    { pose proof PI as PI0. destruct PI0 as (_ & LR & SI & _). cbn [w_s] in SI. apply LRNGq_S in LR. unfold SRNGq in LR.
      destruct SI as (_ & _ & (AL & _ & _) & _ & _ & QC & _). destruct (QC Hm) as (QN & QD & _). split; [lia|]. split; [lia | exact AL]. }
    destruct F as (F1 & F2 & F3).
    pose proof (I_cw 321 s1 s2 c d r Hm F1 F2 F3 (TVC_of_pinv _ _ _ PI Hm) SQ) as RW.
    destruct (codelens_while 321 (mkW s1 c r)) as [[] w1|w1|rc1 w1];
      destruct (codelens_while 321 (mkW s2 (cdt c d) r)) as [[] w2|w2|rc2 w2]; cbn [RREL] in RW; try contradiction.
    2:{ cbn [RREL]. exact RW. }
    destruct RW as [_ RW]. destruct WL as (PI1 & CASES & _).
    destruct w1 as [s1' c' r'], w2 as [s2' c2 r2]. destruct RW as (Ec & Er & SQ'). cbn [w_c w_r w_s] in Ec, Er, SQ', CASES, PI1. subst r2. rewrite Ec.
    apply I_CLTk; [exact PI1 | | exact SQ'].
    destruct CASES as [B | (M & EN & ED & HV)]; [left; exact B | right]. split; [exact M|].
    rewrite EN, ED. destruct HV as [[HV _] | HV]; [exact HV|].
    destruct PI1 as (_ & _ & SI & _). cbn [w_s] in SI. destruct SI as (_ & _ & _ & _ & _ & QC & _). destruct (QC M) as (_ & _ & QH & _). lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** LENLENS *)
  (* ------------------------------------------------------------------ *)

  Definition llt_k : AM unit :=
    do s <- gs (fun s => s) ;
    let '(ret, tbl, next, lenbits, work) :=
      inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) in
    (* [14] the 1.4 LENLENS update: distcode set with lencode *)
    us (fun s => iset_work (iset_lenbits (iset_next (iset_lencode (iset_distcode (iset_codes s tbl) (CDyn 0)) (CDyn 0)) next) lenbits) work) ;;
    ur (fun r => irset_ret r ret) ;;
    if negb (ret =? 0) then go_bad MSG_invalid_code_lengths_set
    else
      us (fun s => iset_have s 0) ;;
      set_mode CODELENS ;; arm_CODELENS iv flush.
  Lemma arm_LENLENS_eq : arm_LENLENS iv flush = (lenlens_while1 19%nat ;; lenlens_while2 19%nat ;; llt_k)%am.
  Proof. unfold arm_LENLENS, llt_k. reflexivity. Qed.

  Lemma I_LLTk : forall s1 s2 c d r, pinv (mkW s1 c r) -> is_mode s1 = LENLENS -> is_have s1 = 19 ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (llt_k (mkW s1 c r)) (llt_k (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r PI Hm H19 SQ. prep Hm SQ s1 s2 c r. cbn [is_have] in H19. subst f_have. pinv_open PI. sinv_triage.
    destruct Qlenlens as (QN & QD & QC & QH & QL).
    unfold llt_k. wred.
    assert (L7 : forall s, 0 <= s < 19 -> 0 <= arr_get f_lens (0 + s) <= 7).
    { intros s Hs. rewrite Z.add_0_l. destruct (order_cover s Hs) as (j & Hj & <-). apply QL. exact Hj. }
    assert (pN : 0 <= 19 <= 288) by (clear; lia).
    assert (pAg : forall s, 0 <= s < 19 -> arr_get f_lens (0 + s) = arr_get g_lens (0 + s)).
    { intros s Hs. rewrite Z.add_0_l. destruct (order_cover s Hs) as (j & Hj & <-). symmetry. apply LL. exact Hj. }
    assert (pLv : forall s, 0 <= s < 19 -> 0 <= arr_get f_lens (0 + s) <= 15) by (intros s Hs; pose proof (L7 s Hs); lia).
    assert (pC : CODES = CODES -> 19 <= 19 /\ 7 = 7 /\ (forall s, 0 <= s < 19 -> arr_get f_lens (0 + s) <= 7)).
    { intros _. split; [clear; lia|]. split; [reflexivity|]. intros s Hs; pose proof (L7 s Hs); lia. }
    assert (pD : CODES = DISTS -> 19 <= 32) by (intros X; discriminate X).
    assert (pB : 1 <= 7 <= 15) by (clear; lia).
    assert (p0 : 0 <= 0) by (clear; lia).
    assert (pR : 0 + it_room CODES <= arr_len f_codes) by (cbn [it_room]; rewrite Acodes; clear; lia).
    assert (pR2 : 0 + it_room CODES <= arr_len g_codes) by (rewrite ALc; exact pR).
    assert (pW : 19 <= arr_len f_work) by (rewrite Awork; clear; lia).
    assert (pW2 : 19 <= arr_len g_work) by (rewrite ALw; exact pW).
    pose proof (inflate_table_rel CODES f_lens g_lens 0 19 f_codes g_codes 0 7 f_work g_work pN pAg pLv pC pD pB p0 pR pR2 pW pW2) as R1.
    pose proof (inflate_table_lengths CODES f_lens 0 19 f_codes 0 7 f_work) as LEN1. cbv zeta in LEN1.
    pose proof (inflate_table_lengths CODES g_lens 0 19 g_codes 0 7 g_work) as LEN1'. cbv zeta in LEN1'.
    pose proof (inflate_table_fail_shape CODES f_lens 0 19 f_codes 0 7 f_work) as FL1. cbv zeta in FL1.
    pose proof (inflate_table_fail_shape CODES g_lens 0 19 g_codes 0 7 g_work) as FL1'. cbv zeta in FL1'.
    pose proof (tab_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work pN pLv pC pD pB p0 pR pW) as TS1.
    pose proof (rep_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work pN pLv pC pD pB p0 pR pW) as RS1.
    pose proof (ARRB_table CODES f_lens 0 19 f_codes 0 7 f_work Sarrb Acodes Awork) as AR1.
    clear pAg pC pD pB pR pR2 pW pW2.
    destruct (inflate_table CODES f_lens 0 19 f_codes 0 7 f_work) as [[[[ret1 tbl1] nx1] lb1] wk1] eqn:IT1.
    destruct (inflate_table CODES g_lens 0 19 g_codes 0 7 g_work) as [[[[ret2 tbl2] nx2] lb2] wk2] eqn:IT2.
    cbn [fst snd] in R1, LEN1, LEN1', FL1, FL1', TS1, RS1. destruct R1 as [<- R1]. destruct LEN1 as [LT1 LW1]. destruct LEN1' as [LT1' LW1'].
    destruct AR1 as (AR1 & _ & _ & _).
    wred. destruct (Z.eqb_spec ret1 0) as [R0|R0]; bsimp; wred.
    2:{ destruct (FL1 R0) as [-> ->]. destruct (FL1' R0) as [-> ->]. weq_auto; [rewrite LW1, LW1'; exact ALw | rewrite LT1, LT1'; exact ALc]. }
    destruct (R1 R0) as (<- & <- & Hlb & _ & Hnx & AG1 & OUT1).
    destruct (TS1 R0) as (TC1 & BC1 & NX1 & _ & _). cbn [it_room] in NX1, Hnx. rewrite Z.sub_0_r in TC1. specialize (RS1 R0).
    apply I_CODELENS; [| reflexivity | weq_auto].
    2:{ rewrite LW1, LW1'. exact ALw. }
    2:{ rewrite LT1, LT1'. exact ALc. }
    2:{ intros _ i Hi [Hi'|Hi']; [| exfalso; clear - Hi Hi'; lia]. destruct (order_cover i ltac:(clear - Hi Hi'; lia)) as (j & Hj & <-). apply LL. exact Hj. }
    2:{ intros _ i Hi. symmetry. apply AG1. exact Hi. }
    (* the first run's invariant at CODELENS's entry (as Spec/InflateInvArms7.P_LENLENS) *)
    pinv_auto.
    { intros _. split; [clear - QN; lia|]. split; [clear - QD; lia|]. split; [clear - QN QD; lia|]. split; [| intros i Hi; exfalso; clear - Hi; lia].
      unfold ctab_ok. cbn [is_lencode is_lenbits is_next is_codes]. apply ctab_okf_intro; [clear - Hnx; lia | exact TC1]. }
  Qed.

  Lemma I_LENLENS : forall s1 s2 c d r, pinv (mkW s1 c r) -> is_mode s1 = LENLENS ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_LENLENS iv flush (mkW s1 c r)) (arm_LENLENS iv flush (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r PI Hm SQ. rewrite arm_LENLENS_eq. unfold abind.
    assert (F : 0 <= is_have s1 /\ is_ncode s1 <= 19 /\ arr_len (is_lens s1) = 320).
    { pose proof PI as PI0. destruct PI0 as (_ & _ & SI & _). cbn [w_s] in SI.
      destruct SI as (_ & _ & (AL & _ & _) & _ & QL & _). destruct (QL Hm) as (QN & QD & QC & QH & _). split; [lia|]. split; [lia | exact AL]. }
    destruct F as (F1 & F2 & F3).
    pose proof (I_lw1 19 s1 s2 c d r Hm F1 F2 F3 SQ) as R1.
    pose proof (LL1 NI NO WN TOT0 NI32 NO32 19 _ PI Hm) as P1.
    destruct (lenlens_while1 19 (mkW s1 c r)) as [[] w1|w1|rc1 w1];
      destruct (lenlens_while1 19 (mkW s2 (cdt c d) r)) as [[] w2|w2|rc2 w2]; cbn [RREL] in R1; try contradiction.
    2:{ cbn [RREL]. exact R1. }
    destruct R1 as [_ R1]. destruct P1 as (P1 & M1 & _).
    destruct w1 as [s1' c' r'], w2 as [s2' c2 r2]. destruct R1 as (Ec & Er & SQ'). cbn [w_c w_r w_s] in Ec, Er, SQ', P1, M1. subst r2. rewrite Ec in *.
    assert (F : 0 <= is_have s1' <= 19 /\ arr_len (is_lens s1') = 320).
    { pose proof P1 as PI0. destruct PI0 as (_ & _ & SI & _). cbn [w_s] in SI.
      destruct SI as (_ & _ & (AL & _ & _) & _ & QL & _). destruct (QL M1) as (QN & QD & QC & QH & _). split; [lia | exact AL]. }
    destruct F as (F4 & F5).
    pose proof (I_lw2 19 s1' s2' c' (ic_data_type c2) r' M1 ltac:(lia) F5 SQ') as R2.
    destruct (LL2 NI NO WN TOT0 NI32 NO32 19 (mkW s1' c' r') P1 M1 ltac:(cbn [w_s]; lia)) as (w3 & E3 & P3 & M3 & H19 & _ & _).
    rewrite E3 in R2 |- *.
    destruct (lenlens_while2 19 (mkW s2' (cdt c' (ic_data_type c2)) r')) as [[] w4|w4|rc4 w4]; cbn [RREL] in R2; try contradiction.
    destruct R2 as [_ R2]. destruct w3 as [s3 c3 r3], w4 as [s4 c4 r4]. destruct R2 as (Ec4 & Er4 & SQ3). cbn [w_c w_r w_s] in Ec4, Er4, SQ3, P3, M3, H19. subst r4. rewrite Ec4.
    apply I_LLTk; [exact P3 | exact M3 | exact H19 | exact SQ3].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** TABLE *)
  (* ------------------------------------------------------------------ *)

  Lemma I_TABLE : forall s1 s2 c d r, pinv (mkW s1 c r) -> is_mode s1 = TABLE ->
    SEQX (chk_guard s1 r) s1 s2 -> RREL (arm_TABLE iv flush (mkW s1 c r)) (arm_TABLE iv flush (mkW s2 (cdt c d) r)).
  Proof using iv flush NI NO WN TOT0 NI32 NO32 AUX FASTC.
    intros s1 s2 c d r PI Hm SQ. prep Hm SQ s1 s2 c r. pinv_open PI. sinv_triage.
    unfold arm_TABLE. wred.
    nb_sync. needbits_run 14 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. reput_red. weq_auto. }
    needbits_arun NB r1 RI1. reput_red. wred. rinv_open RI1.
    destruct ((286 <? BITSv ho1 5 + 257) || (30 <? BITSv (Z.shiftr ho1 5) 5 + 1)) eqn:OR; wred; [weq_auto|].
    apply Bool.orb_false_elim in OR. destruct OR as [O1 O2]. apply Z.ltb_ge in O1. apply Z.ltb_ge in O2.
    pose proof (BITSv_root ho1 5 ltac:(lia)) as B5. pose proof (BITSv_root (Z.shiftr ho1 5) 5 ltac:(lia)) as B5'.
    pose proof (BITSv_root (Z.shiftr (Z.shiftr ho1 5) 5) 4 ltac:(lia)) as B4.
    change (2 ^ 5) with 32 in B5, B5'. change (2 ^ 4) with 16 in B4.
    dropbits 5%Z RI1 RI2 NI32 NO32. rinv_open RI2.
    dropbits 5%Z RI2 RI3 NI32 NO32. rinv_open RI3.
    dropbits 4%Z RI3 RI4 NI32 NO32. rinv_open RI4.
    apply I_LENLENS; [| reflexivity | weq_auto].
    pinv_auto.
  Qed.
End C3.
