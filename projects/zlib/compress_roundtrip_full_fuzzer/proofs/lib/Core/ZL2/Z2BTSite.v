(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2BTSite — IH3 (d), the Z_BLOCK / Z_TREES stop sites (       ,           , DRAFT r0).

    At a flush whose exits are on (Z_BLOCK / Z_TREES, [iv_flush_exits iv = true]), one dispatch step that LEAVES
    either leaves with no input, no room or an error code set (Z2Leave.LVW's first three), or leaves at a stop mode
    ([Z2BTStmt.bt_stop]) with the spec's loop measure PHI strictly lower than at the step's start; the one exception
    is arm_TYPE's own stop, which leaves the state as it is.  The eight arms with a stop on their path (TYPE, DICT,
    DICTID, TYPEDO, STORED, TABLE, LENLENS, CODELENS) are done one by one on the spec's own arm kit (the proofs follow
    InflateInvArms2 / 6 / 7); the other arms do not read the flush, so Z2Leave's LOK at Z_NO_FLUSH covers them. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase ubsan_halts.ZlibSpec.zmodel.InflateGarbFast
  Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.InftreesCoverage ubsan_halts.ZlibSpec.zmodel.ItCovIface
  ubsan_halts.ZlibSpec.zmodel.ItCovRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateInvW
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvRun ubsan_halts.ZlibSpec.zmodel.InflateInvTab
  Core.ZlibSpec.zmodel.InflateInvDec Core.ZlibSpec.zmodel.InflateInvKit ubsan_halts.ZlibSpec.zmodel.InflateInvCov
  Core.ZlibSpec.zmodel.InflateInvArms1 Core.ZlibSpec.zmodel.InflateInvArms2 Core.ZlibSpec.zmodel.InflateInvArms3
  Core.ZlibSpec.zmodel.InflateInvArms4 Core.ZlibSpec.zmodel.InflateInvArms5 Core.ZlibSpec.zmodel.InflateInvArms6
  Core.ZlibSpec.zmodel.InflateInvArms7 ubsan_halts.ZlibSpec.zmodel.InflateInvTbl Core.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.Z2Leave Core.ZL2.Z2LeaveL
  Core.ZL2.Z2BTStmt.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** The post of one step: a leave is LVW-like, or a stop with PHI strictly lower ([SPX]). *)
Definition SPX (w : iw) (a : ares unit) : Prop :=
  match a with
  | ALeave w' => ir_have (w_r w') = 0 \/ ir_left (w_r w') = 0 \/ RCX (ir_ret (w_r w'))
                 \/ (bt_stop (is_mode (w_s w')) /\ PHI w' < PHI w)
  | _ => True
  end.

(** The post of a whole dispatch step: as SPX, or arm_TYPE's stop, which keeps the state. *)
Definition DXP (w : iw) (a : ares unit) : Prop :=
  match a with
  | ALeave w' => ir_have (w_r w') = 0 \/ ir_left (w_r w') = 0 \/ RCX (ir_ret (w_r w'))
                 \/ (bt_stop (is_mode (w_s w')) /\ (PHI w' < PHI w \/ (w' = w /\ is_mode (w_s w) = TYPE)))
  | _ => True
  end.

Lemma SPX_mono : forall wm w a, PHI wm <= PHI w -> SPX wm a -> SPX w a.
Proof.
  intros wm w [u w'|w'|rc w'] H A; cbn [SPX] in *; auto.
  destruct A as [A|[A|[A|[A1 A2]]]]; auto. right; right; right. split; [exact A1 | lia].
Qed.

Lemma SPX_of_lpost : forall w (a : ares unit), lpost Z_NO_FLUSH a -> SPX w a.
Proof.
  intros w [u w'|w'|rc w'] L; cbn [SPX lpost] in *; auto.
  unfold LVW in L. destruct L as [L|[L|[L|[L|L]]]]; auto; discriminate L.
Qed.

Lemma SPX_of_LOK : forall (m : AM unit) w0 w, LOK Z_NO_FLUSH m -> SPX w0 (m w).
Proof. intros m w0 w L. apply SPX_of_lpost. exact (L w). Qed.

Lemma DXP_of_SPX : forall w a, SPX w a -> DXP w a.
Proof.
  intros w [u w'|w'|rc w'] A; cbn [SPX DXP] in *; auto.
  destruct A as [A|[A|[A|[A1 A2]]]]; auto. right; right; right. split; [exact A1 | left; exact A2].
Qed.

Lemma DXP_of_lpost : forall w (a : ares unit), lpost Z_NO_FLUSH a -> DXP w a.
Proof. intros w a L. apply DXP_of_SPX. apply SPX_of_lpost. exact L. Qed.

Section Sites.
  Variables (iv : ivariant) (flush : Z) (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Hypothesis HX : iv_flush_exits iv = true.
  Hypothesis HF : flush = Z_BLOCK \/ flush = Z_TREES.
  Local Notation pinv := (pinv NI NO WN TOT0).

  (** TYPE: the stop itself, the state kept. *)
  Lemma S_TYPE : forall w, arm_TYPE iv flush w = ALeave w.
  Proof using iv flush HX HF. intros w. unfold arm_TYPE. rewrite HX. destruct HF as [-> | ->]; reflexivity. Qed.

  (** DICT (a dictionary set): on to TYPE and its stop, one rank lower. *)
  Lemma S_DICT : forall w, pinv w -> is_mode (w_s w) = DICT -> SPX w (arm_DICT iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode.
    unfold arm_DICT, RESTORE. wred.
    destruct (f_havedict =? 0); wred.
    - exact I.
    - rewrite S_TYPE. cbn [SPX w_s is_mode]. right; right; right. split; [left; reflexivity | phi_auto].
  Qed.

  (** TYPEDO: the fixed-block header at Z_TREES stops at LEN_ after 3 bits. *)
  Lemma S_TYPEDO : forall w, pinv w -> is_mode (w_s w) = TYPEDO -> SPX w (arm_TYPEDO iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode.
    unfold arm_TYPEDO. wred.
    destruct (negb (f_last =? 0)); wred.
    { exact I. }
    needbits_run 3 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [SPX w_r ir_have]. left. exact Hz. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1.
    dropbits 1%Z RI1 RI2 NI32 NO32. rinv_open RI2.
    set (t := BITSv (Z.shiftr ho1 1) 2).
    destruct (t =? 0); wred.
    { exact I. }
    destruct (t =? 1); wred.
    { destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred.
      - dropbits 2%Z RI2 RI3 NI32 NO32. rinv_open RI3.
        cbn [SPX w_s w_r is_mode]. right; right; right. split; [right; left; reflexivity | phi_auto].
      - exact I. }
    destruct (t =? 2); wred; exact I.
  Qed.

  (** STORED: the stored-block header at Z_TREES stops at COPY_ after at least 32 bits. *)
  Lemma S_STORED : forall w, pinv w -> is_mode (w_s w) = STORED -> SPX w (arm_STORED iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode.
    unfold arm_STORED. wred.
    assert (Hb7 : 0 <= r_bits) by glia. pose proof (land7_le r_bits Hb7) as [L7 L8].
    dropbits (Z.land r_bits 7) RIr RI0 NI32 NO32.
    needbits_run 32 RI0 NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [SPX w_r ir_have]. left. exact Hz. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1.
    destruct (negb (Z.land ho1 65535 =? Z.lxor (Z.shiftr ho1 16) 65535)); wred.
    { exact I. }
    destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred.
    - cbn [SPX w_s w_r is_mode]. right; right; right. split; [right; right; reflexivity | phi_auto].
    - apply SPX_of_LOK. apply LOK_COPY_.
  Qed.

  (** DICTID: the dictionary id (32 bits) then DICT. *)
  Lemma S_DICTID : forall w, pinv w -> is_mode (w_s w) = DICTID -> SPX w (arm_DICTID iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_DICTID. wred.
    needbits_run 32 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [SPX w_r ir_have]. left. exact Hz. }
    needbits_arun NB r1 RI1. wred. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    pose proof (ZSWAP32_range ho1) as ZR.
    eapply SPX_mono; [| apply S_DICT; [| reflexivity]; pinv_auto]. phi_auto.
  Qed.

  (** CODELENS: after the code lengths (LLc gives wle), the tables, then the Z_TREES stop at LEN_. *)
  Lemma S_CODELENS : forall w, pinv w -> is_mode (w_s w) = CODELENS -> SPX w (arm_CODELENS iv flush w).
  Proof.
    intros w PI Hm. pose proof (LLc NI NO WN TOT0 NI32 NO32 321 w PI Hm) as WL.
    pose proof (LOK_codelens_while Z_NO_FLUSH 321 w) as LK.
    unfold arm_CODELENS. unfold abind at 1.
    destruct (codelens_while 321 w) as [u w1|w1|rc w1].
    2:{ cbv beta iota. apply SPX_of_lpost. exact LK. }
    2:{ destruct WL. }
    cbv beta. destruct WL as (PI1 & CASES & WLE). pose proof (PHI_wle _ _ WLE) as PW. rewrite Hm in PW.
    destruct CASES as [MB | (MC & EN & ED & HV)].
    { cbv beta iota delta [gs abind]. rewrite MB, Z.eqb_refl. cbv beta iota delta [aret]. exact I. }
    rewrite MC in PW. clear PI Hm WLE LK.
    dworld w1. cbn [w_s is_mode is_nlen is_ndist is_have] in MC, EN, ED, HV. pinv_open PI1. subst f_mode.
    wred. cbn [Z.eqb Pos.eqb Z.compare Pos.compare Pos.compare_cont CODELENS BAD LEN_ LENLENS TABLE]. wred.
    destruct (arr_get f_lens 256 =? 0); wred.
    { exact I. }
    destruct (inflate_table LENS f_lens 0 f_nlen f_codes 0 9 f_work) as [[[[ret1 tbl1] next1] lb1] work1]. wred.
    destruct (ret1 =? 0); wred.
    2:{ exact I. }
    destruct (inflate_table DISTS f_lens f_nlen f_ndist tbl1 next1 6 work1) as [[[[ret2 tbl2] next2] db2] work2]. wred.
    destruct (ret2 =? 0); wred.
    2:{ exact I. }
    destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred.
    - cbn [SPX w_s w_r is_mode]. right; right; right. split; [right; left; reflexivity|].
      revert PW. phi_red. intros PW. glia.
    - apply SPX_of_LOK. apply LOK_LEN_.
  Qed.

  (** LENLENS: the code-length code lengths (LL1 / LL2), its table, then CODELENS. *)
  Lemma S_LENLENS : forall w, pinv w -> is_mode (w_s w) = LENLENS -> SPX w (arm_LENLENS iv flush w).
  Proof.
    intros w PI Hm. pose proof (LL1 NI NO WN TOT0 NI32 NO32 19 w PI Hm) as W1.
    pose proof (LOK_lenlens_while1 Z_NO_FLUSH 19 w) as LK.
    unfold arm_LENLENS. unfold abind at 1.
    destruct (lenlens_while1 19 w) as [u w1|w1|rc w1].
    2:{ cbv beta iota. apply SPX_of_lpost. exact LK. }
    2:{ destruct W1. }
    cbv beta. destruct W1 as (PI1 & M1 & WLE).
    assert (PW : PHI w1 <= PHI w) by (pose proof (PHI_wle _ _ WLE) as P; rewrite Hm, M1 in P; lia).
    apply (SPX_mono w1 w _ PW). clear PI Hm WLE PW LK.
    unfold abind at 1.
    assert (HV0 : 19 - is_have (w_s w1) <= Z.of_nat 19).
    { clear - PI1 M1. destruct w1 as [s c r]. cbn [w_s] in *. destruct PI1 as (_ & _ & SI & _).
      destruct SI as (_ & _ & _ & _ & QL & _). destruct (QL M1) as (_ & _ & _ & QH & _). cbn [w_s] in QH. lia. }
    destruct (LL2 NI NO WN TOT0 NI32 NO32 19 w1 PI1 M1 HV0) as (w2 & E2 & PI2 & M2 & H19 & ER & _).
    rewrite E2. cbv beta.
    assert (PW2 : PHI w2 <= PHI w1) by (unfold PHI; rewrite ER, M1, M2; lia).
    apply (SPX_mono w2 w1 _ PW2). clear M1 ER PW2 PI1 HV0 E2.
    dworld w2. cbn [w_s is_mode is_have] in M2, H19. pinv_open PI2. subst f_mode. subst f_have. sinv_triage.
    destruct Qlenlens as (QN & QD & QC & QH & QL).
    wred.
    pose proof (inflate_table_lengths CODES f_lens 0 19 f_codes 0 7 f_work) as LEN1. cbv zeta in LEN1.
    pose proof (inflate_table_fail_shape CODES f_lens 0 19 f_codes 0 7 f_work) as FL1. cbv zeta in FL1.
    assert (L7 : forall s, 0 <= s < 19 -> 0 <= arr_get f_lens (0 + s) <= 7).
    { intros s Hs. rewrite Z.add_0_l. destruct (order_cover s Hs) as (i & Hi & <-). apply QL. lia. }
    pose proof (tab_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work ltac:(lia)
                  ltac:(intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                  ltac:(cbn [it_room]; rewrite Acodes; lia) ltac:(rewrite Awork; lia)) as TS1.
    pose proof (rep_ok_of_shape CODES f_lens 0 19 f_codes 0 7 f_work ltac:(lia)
                  ltac:(intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s Hs; pose proof (L7 s Hs); lia)
                  ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                  ltac:(cbn [it_room]; rewrite Acodes; lia) ltac:(rewrite Awork; lia)) as RS1.
    pose proof (ARRB_table CODES f_lens 0 19 f_codes 0 7 f_work Sarrb Acodes Awork) as AR1.
    destruct (inflate_table CODES f_lens 0 19 f_codes 0 7 f_work) as [[[[ret1 tbl1] next1] lb1] work1] eqn:IT1.
    cbn [fst snd] in LEN1, FL1, TS1, RS1. destruct LEN1 as [LT1 LW1]. destruct AR1 as (AR1 & _ & _ & _). wred.
    destruct (Z.eqb_spec ret1 0) as [R1|R1]; wred.
    2:{ exact I. }
    destruct (TS1 R1) as (TC1 & BC1 & NX1 & TL1 & OUT1). cbn [it_room] in NX1. rewrite Z.sub_0_r in TC1. specialize (RS1 R1).
    lazymatch goal with |- SPX _ (arm_CODELENS iv flush ?wm) =>
      assert (PWM : pinv wm);
      [ pinv_auto;
        intros _; split; [lia|]; split; [lia|]; split; [lia|]; split; [| intros; lia];
        unfold ctab_ok; cbn [is_lencode is_lenbits is_next is_codes]; apply ctab_okf_intro; [lia | exact TC1]
      | eapply SPX_mono; [| apply (S_CODELENS wm PWM eq_refl)]; phi_auto ]
    end.
  Qed.

  (** TABLE: the three counts (14 bits), then LENLENS. *)
  Lemma S_TABLE : forall w, pinv w -> is_mode (w_s w) = TABLE -> SPX w (arm_TABLE iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_TABLE. wred.
    needbits_run 14 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [SPX w_r ir_have]. left. exact Hz. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1.
    pose proof (BITSv_bound ho1 5 ltac:(lia)) as B5. change (2 ^ 5) with 32 in B5.
    dropbits 5%Z RI1 RI2 NI32 NO32. rinv_open RI2.
    pose proof (BITSv_bound (Z.shiftr ho1 5) 5 ltac:(lia)) as B5'. change (2 ^ 5) with 32 in B5'.
    dropbits 5%Z RI2 RI3 NI32 NO32. rinv_open RI3.
    pose proof (BITSv_bound (Z.shiftr (Z.shiftr ho1 5) 5) 4 ltac:(lia)) as B4. change (2 ^ 4) with 16 in B4.
    dropbits 4%Z RI3 RI4 NI32 NO32. rinv_open RI4.
    destruct ((286 <? BITSv ho1 5 + 257) || (30 <? BITSv (Z.shiftr ho1 5) 5 + 1)) eqn:OR; wred.
    { exact I. }
    apply Bool.orb_false_elim in OR. destruct OR as [O1 O2]. apply Z.ltb_ge in O1. apply Z.ltb_ge in O2.
    eapply SPX_mono; [| apply S_LENLENS; [| reflexivity]; pinv_auto]. phi_auto.
  Qed.

  (** One dispatch step at a flush stop. *)
  Theorem dispatch_bt : forall w, pinv w -> DXP w (dispatch iv flush w).
  Proof.
    intros w PI.
    assert (Hw : HR w).
    { clear - PI. destruct w as [s c r]. destruct PI as (NN & LR & _). unfold LRNGq in LR. cbn in LR.
      destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hn & Hh & Hs & _). unfold HR. cbn. lia. }
    unfold dispatch. unfold abind at 1, gs at 1. cbv beta iota.
    repeat match goal with |- context [if (is_mode (w_s w) =? ?X) then _ else _] =>
      let E := fresh "E" in destruct (Z.eqb_spec (is_mode (w_s w)) X) as [E|E] end.
    all: lazymatch goal with
         | |- context [arm_HEAD] => apply DXP_of_lpost; eapply HT_lpost; [apply HT_HEAD | exact Hw]
         | |- context [arm_FLAGS] => apply DXP_of_lpost; eapply HT_lpost; [apply HT_FLAGS | exact Hw]
         | |- context [arm_TIME] => apply DXP_of_lpost; eapply HT_lpost; [apply HT_TIME | exact Hw]
         | |- context [arm_OS] => apply DXP_of_lpost; eapply HT_lpost; [apply HT_OS | exact Hw]
         | |- context [arm_EXLEN] => apply DXP_of_lpost; eapply HT_lpost; [apply HT_EXLEN | exact Hw]
         | |- context [arm_EXTRA] => apply DXP_of_lpost; eapply HT_lpost; [apply HT_EXTRA | exact Hw]
         | |- context [arm_NAME] => apply DXP_of_lpost; eapply HT_lpost; [apply HT_NAME | exact Hw]
         | |- context [arm_COMMENT] => apply DXP_of_lpost; eapply HT_lpost; [apply HT_COMMENT | exact Hw]
         | |- context [arm_HCRC] => apply DXP_of_lpost; apply LOK_HCRC
         | |- context [arm_DICTID] => apply DXP_of_SPX; apply S_DICTID; assumption
         | |- context [arm_DICT] => apply DXP_of_SPX; apply S_DICT; assumption
         | |- context [arm_TYPEDO] => apply DXP_of_SPX; apply S_TYPEDO; assumption
         | |- context [arm_TYPE] =>
             rewrite S_TYPE; cbn [DXP]; right; right; right;
             split; [left; assumption | right; split; [reflexivity | assumption]]
         | |- context [arm_STORED] => apply DXP_of_SPX; apply S_STORED; assumption
         | |- context [arm_COPY_] => apply DXP_of_lpost; apply LOK_COPY_
         | |- context [arm_COPY] => apply DXP_of_lpost; apply LOK_COPY
         | |- context [arm_TABLE] => apply DXP_of_SPX; apply S_TABLE; assumption
         | |- context [arm_LENLENS] => apply DXP_of_SPX; apply S_LENLENS; assumption
         | |- context [arm_CODELENS] => apply DXP_of_SPX; apply S_CODELENS; assumption
         | |- context [arm_LEN_] => apply DXP_of_lpost; apply LOK_LEN_
         | |- context [arm_LEN] => apply DXP_of_lpost; apply LOK_LEN
         | |- context [arm_LENEXT] => apply DXP_of_lpost; apply LOK_LENEXT
         | |- context [arm_DIST] => apply DXP_of_lpost; apply LOK_DIST
         | |- context [arm_DISTEXT] => apply DXP_of_lpost; apply LOK_DISTEXT
         | |- context [arm_MATCH] => apply DXP_of_lpost; apply LOK_MATCH
         | |- context [arm_LIT] => apply DXP_of_lpost; apply LOK_LIT
         | |- context [arm_CHECK] => apply DXP_of_lpost; apply LOK_CHECK
         | |- context [arm_LENGTH] => apply DXP_of_lpost; apply LOK_LENGTH
         | |- context [arm_DONE] => apply DXP_of_lpost; apply LOK_DONE
         | |- context [arm_BAD] => apply DXP_of_lpost; apply LOK_BAD
         | |- context [arm_MEM] => apply DXP_of_lpost; apply LOK_MEM
         | |- context [arm_SYNC] => apply DXP_of_lpost; apply LOK_SYNC
         end.
  Qed.

  (** The loop: a leave after at least one step, or from a start that is not TYPE, is LVW-like or a stop with PHI
      strictly lower than at the loop's start. *)
  Lemma loop_bt_nat : forall k w w', pinv w -> PHI w < Z.of_nat k ->
    iterZ (Z.of_nat k) (lstep iv flush) (fun w => (SLeave, w)) w = (SLeave, w') ->
    ir_have (w_r w') = 0 \/ ir_left (w_r w') = 0 \/ RCX (ir_ret (w_r w'))
    \/ (bt_stop (is_mode (w_s w')) /\ (PHI w' < PHI w \/ (w' = w /\ is_mode (w_s w) = TYPE))).
  Proof.
    induction k as [|k IH]; intros w w' P H E.
    - assert (N : 0 <= PHI w) by (eapply PHI_nonneg; eauto). lia.
    - rewrite iterZ_step in E by lia.
      assert (A : apost NI NO WN TOT0 w (dispatch iv flush w)) by (eapply dispatch_ok; eauto).
      pose proof (dispatch_bt w P) as D.
      unfold lstep in E. destruct (dispatch iv flush w) as [u w1|w1|rc w1]; cbn [apost DXP] in A, D.
      + destruct A as [P1 Dc]. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) in E by lia.
        destruct (IH w1 w' P1 ltac:(lia) E) as [R|[R|[R|[R1 [R2|[R2 R3]]]]]]; auto.
        * right; right; right. split; [exact R1 | left; lia].
        * subst w'. right; right; right. split; [exact R1 | left; lia].
      + injection E as <-. exact D.
      + discriminate E.
  Qed.

  Theorem inf_loop_bt : forall w w', pinv w -> is_mode (w_s w) <> TYPE ->
    inf_loop iv flush w = (SLeave, w') ->
    ir_have (w_r w') = 0 \/ ir_left (w_r w') = 0 \/ RCX (ir_ret (w_r w'))
    \/ (bt_stop (is_mode (w_s w')) /\ PHI w' < PHI w).
  Proof using iv flush NI NO WN TOT0 NI32 NO32 HX HF.
    intros w w' P Hm E. unfold inf_loop in E.
    assert (F : PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) by (eapply PHI_fuel; eauto).
    assert (N : 0 <= PHI w) by (eapply PHI_nonneg; eauto).
    set (n := 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) in *.
    rewrite <- (Z2Nat.id n) in E by lia.
    destruct (loop_bt_nat (Z.to_nat n) w w' P ltac:(rewrite Z2Nat.id by lia; exact F) E)
      as [R|[R|[R|[R1 [R2|[R2 R3]]]]]]; auto.
    exfalso. exact (Hm R3).
  Qed.
End Sites.
