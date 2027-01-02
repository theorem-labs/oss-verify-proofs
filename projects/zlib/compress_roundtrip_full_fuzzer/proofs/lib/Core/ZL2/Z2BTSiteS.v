(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2BTSiteS — IH3 (d), form (C): the stop sites with the stall made precise (       ,           , DRAFT r0).

    As Z2BTSite, but a leave with no input is now either a stop (with PHI lower) or a precise stall:
    pc-inflate's SCN holds at it (given sinv and a live return code).  The 24 arms that do not read the flush get this
    from pc-inflate's sweep 1 at Z_NO_FLUSH (the SA and SAX lemmas of Z2StallA / Z2StallD) with Z2Leave's LOK; the 8
    stop arms are re-done from Z2BTSite with SCN read off their stall branches. *)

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
  Core.ZL2.Z2BTStmt Core.ZL2.Z2BTSite Core.ZL2.Z2Stall Core.ZL2.Z2StallA Core.ZL2.Z2StallT Core.ZL2.Z2StallD.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** The precise-stall disjunct. *)
Definition STL (w : iw) : Prop :=
  ir_have (w_r w) = 0 /\ (sinv (w_s w) -> RLIVE (ir_ret (w_r w)) -> SCN (w_s w) (ir_hold (w_r w)) (ir_bits (w_r w))).

Definition SPS (w : iw) (a : ares unit) : Prop :=
  match a with
  | ALeave w' => ir_left (w_r w') = 0 \/ RCX (ir_ret (w_r w')) \/ STL w'
                 \/ (bt_stop (is_mode (w_s w')) /\ PHI w' < PHI w)
  | _ => True
  end.

Definition DXS (w : iw) (a : ares unit) : Prop :=
  match a with
  | ALeave w' => ir_left (w_r w') = 0 \/ RCX (ir_ret (w_r w')) \/ STL w'
                 \/ (bt_stop (is_mode (w_s w')) /\ (PHI w' < PHI w \/ (w' = w /\ is_mode (w_s w) = TYPE)))
  | _ => True
  end.

Lemma SPS_mono : forall wm w a, PHI wm <= PHI w -> SPS wm a -> SPS w a.
Proof.
  intros wm w [u w'|w'|rc w'] H A; cbn [SPS] in *; auto.
  destruct A as [A|[A|[A|[A1 A2]]]]; auto. right; right; right. split; [exact A1 | lia].
Qed.

Lemma DXS_of_SPS : forall w a, SPS w a -> DXS w a.
Proof.
  intros w [u w'|w'|rc w'] A; cbn [SPS DXS] in *; auto.
  destruct A as [A|[A|[A|[A1 A2]]]]; auto. right; right; right. split; [exact A1 | left; exact A2].
Qed.

(** A leave that is LVW at Z_NO_FLUSH and satisfies pc-inflate's SLX at Z_NO_FLUSH is in SPS's first three cases. *)
Lemma SPS_of_leave : forall w0 w', LVW Z_NO_FLUSH w' -> SLX Z_NO_FLUSH w' -> SPS w0 (ALeave w').
Proof.
  intros w0 w' L S. cbn [SPS].
  destruct (Z.eq_dec (ir_left (w_r w')) 0) as [L0|L0]; [left; exact L0|].
  destruct L as [L|[L|[L|[L|L]]]].
  - right; right; left. split; [exact L|]. intros SI RL. exact (S SI L L0 RL ltac:(discriminate) ltac:(discriminate)).
  - exfalso. exact (L0 L).
  - right; left. exact L.
  - discriminate L.
  - discriminate L.
Qed.

Lemma SPS_of_both : forall (m : AM unit) Ps w0 w, LOK Z_NO_FLUSH m -> SAsX Z_NO_FLUSH Ps m -> Ps (w_s w) ->
  SPS w0 (m w).
Proof.
  intros m Ps w0 w L S P. specialize (L w). specialize (S w P). destruct (m w) as [u w'|w'|rc w']; cbn [SPS]; auto.
  exact (SPS_of_leave w0 w' L S).
Qed.

Lemma SPS_of_both_s : forall (m : AM unit) Ps w0 w, LOK Z_NO_FLUSH m -> SAs Z_NO_FLUSH Ps m -> Ps (w_s w) ->
  SPS w0 (m w).
Proof. intros m Ps w0 w L S P. apply (SPS_of_both m Ps); [exact L | apply SAsX_of_SAs; exact S | exact P]. Qed.

Lemma SPS_of_ht_s : forall (m : AM unit) Ps w0 w, HT Z_NO_FLUSH m -> SAs Z_NO_FLUSH Ps m -> Ps (w_s w) -> HR w ->
  SPS w0 (m w).
Proof.
  intros m Ps w0 w L S P Hw. pose proof (HT_lpost Z_NO_FLUSH m L w Hw) as L1.
  pose proof (SAsX_of_SAs _ _ _ S w P) as S1. destruct (m w) as [u w'|w'|rc w']; cbn [SPS]; auto.
  exact (SPS_of_leave w0 w' L1 S1).
Qed.

(** A prefix that leaves. *)
Lemma SPS_prefix_leave : forall {A} (m : AM A) Ps w0 w w', LOK Z_NO_FLUSH m -> SAsX Z_NO_FLUSH Ps m -> Ps (w_s w) ->
  m w = ALeave w' -> SPS w0 (ALeave w').
Proof.
  intros A m Ps w0 w w' L S P E. specialize (L w). specialize (S w P). rewrite E in L, S. cbn [lpost spostX] in L, S.
  exact (SPS_of_leave w0 w' L S).
Qed.

(** SCN at the four stall points of the stop arms. *)
Ltac scn_red :=
  unfold SCN; cbv zeta;
  match goal with M : is_mode ?s = _ |- _ => rewrite M end;
  cbv beta iota delta [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE
                       LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC
                       Z.eqb Pos.eqb orb andb].
Lemma SCN_TYPEDO : forall s h b, is_mode s = TYPEDO -> is_last s = 0 -> b < 3 -> SCN s h b.
Proof. intros s h b M L B. scn_red. split; assumption. Qed.
Lemma SCN_STORED : forall s h b, is_mode s = STORED -> b < 32 -> SCN s h b.
Proof. intros s h b M B. scn_red. exact B. Qed.
Lemma SCN_DICTID : forall s h b, is_mode s = DICTID -> b < 32 -> SCN s h b.
Proof. intros s h b M B. scn_red. exact B. Qed.
Lemma SCN_TABLE : forall s h b, is_mode s = TABLE -> b < 14 -> SCN s h b.
Proof. intros s h b M B. scn_red. exact B. Qed.

Section Sites.
  Variables (iv : ivariant) (flush : Z) (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Hypothesis HX : iv_flush_exits iv = true.
  Hypothesis HF : flush = Z_BLOCK \/ flush = Z_TREES.
  Local Notation pinv := (pinv NI NO WN TOT0).

  Lemma S2_DICT : forall w, pinv w -> is_mode (w_s w) = DICT -> SPS w (arm_DICT iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode.
    unfold arm_DICT, RESTORE. wred.
    destruct (f_havedict =? 0); wred.
    - exact I.
    - rewrite (S_TYPE iv flush HX HF). cbn [SPS w_s is_mode]. right; right; right. split; [left; reflexivity | phi_auto].
  Qed.

  Lemma S2_TYPEDO : forall w, pinv w -> is_mode (w_s w) = TYPEDO -> SPS w (arm_TYPEDO iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode.
    unfold arm_TYPEDO. wred.
    destruct (Z.eqb_spec f_last 0) as [L0|L0]; wred.
    2:{ exact I. }
    needbits_run 3 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [SPS STL w_s w_r ir_have ir_hold ir_bits]. right; right; left.
        split; [exact Hz|]. intros _ _. apply SCN_TYPEDO; [reflexivity | exact L0 | exact Hnlt]. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1.
    dropbits 1%Z RI1 RI2 NI32 NO32. rinv_open RI2.
    set (t := BITSv (Z.shiftr ho1 1) 2).
    destruct (t =? 0); wred.
    { exact I. }
    destruct (t =? 1); wred.
    { destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred.
      - dropbits 2%Z RI2 RI3 NI32 NO32. rinv_open RI3.
        cbn [SPS w_s w_r is_mode]. right; right; right. split; [right; left; reflexivity | phi_auto].
      - exact I. }
    destruct (t =? 2); wred; exact I.
  Qed.

  Lemma S2_STORED : forall w, pinv w -> is_mode (w_s w) = STORED -> SPS w (arm_STORED iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode.
    unfold arm_STORED. wred.
    assert (Hb7 : 0 <= r_bits) by glia. pose proof (land7_le r_bits Hb7) as [L7 L8].
    dropbits (Z.land r_bits 7) RIr RI0 NI32 NO32.
    needbits_run 32 RI0 NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [SPS STL w_s w_r ir_have ir_hold ir_bits]. right; right; left.
        split; [exact Hz|]. intros _ _. apply SCN_STORED; [reflexivity | exact Hnlt]. }
    needbits_arun NB r1 RI1. wred. rinv_open RI1.
    destruct (negb (Z.land ho1 65535 =? Z.lxor (Z.shiftr ho1 16) 65535)); wred.
    { exact I. }
    destruct (iv_flush_exits iv && (flush =? Z_TREES)); wred.
    - cbn [SPS w_s w_r is_mode]. right; right; right. split; [right; right; reflexivity | phi_auto].
    - apply (SPS_of_both_s arm_COPY_ (fun s => is_mode s = COPY_)); [apply LOK_COPY_ | apply SA_COPY_ | reflexivity].
  Qed.

  Lemma S2_DICTID : forall w, pinv w -> is_mode (w_s w) = DICTID -> SPS w (arm_DICTID iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_DICTID. wred.
    needbits_run 32 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [SPS STL w_s w_r ir_have ir_hold ir_bits]. right; right; left.
        split; [exact Hz|]. intros _ _. apply SCN_DICTID; [reflexivity | exact Hnlt]. }
    needbits_arun NB r1 RI1. wred. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2.
    pose proof (ZSWAP32_range ho1) as ZR.
    eapply SPS_mono; [| apply S2_DICT; [| reflexivity]; pinv_auto]. phi_auto.
  Qed.

  Lemma S2_CODELENS : forall w, pinv w -> is_mode (w_s w) = CODELENS -> SPS w (arm_CODELENS iv flush w).
  Proof.
    intros w PI Hm. pose proof (LLc NI NO WN TOT0 NI32 NO32 321 w PI Hm) as WL.
    unfold arm_CODELENS. unfold abind at 1.
    destruct (codelens_while 321 w) as [u w1|w1|rc w1] eqn:EC.
    2:{ cbv beta iota. exact (SPS_prefix_leave (codelens_while 321) (fun s => is_mode s = CODELENS) w w w1
                               (LOK_codelens_while Z_NO_FLUSH 321) (SAX_codelens_while Z_NO_FLUSH 321) Hm EC). }
    2:{ destruct WL. }
    cbv beta. destruct WL as (PI1 & CASES & WLE). pose proof (PHI_wle _ _ WLE) as PW. rewrite Hm in PW.
    destruct CASES as [MB | (MC & EN & ED & HV)].
    { cbv beta iota delta [gs abind]. rewrite MB, Z.eqb_refl. cbv beta iota delta [aret]. exact I. }
    rewrite MC in PW. clear PI Hm WLE EC.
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
    - cbn [SPS w_s w_r is_mode]. right; right; right. split; [right; left; reflexivity|].
      revert PW. phi_red. intros PW. glia.
    - apply (SPS_of_both (arm_LEN_ iv) (fun s => is_mode s = LEN_)); [apply LOK_LEN_ | apply SAX_LEN_ | reflexivity].
  Qed.

  Lemma S2_LENLENS : forall w, pinv w -> is_mode (w_s w) = LENLENS -> SPS w (arm_LENLENS iv flush w).
  Proof.
    intros w PI Hm. pose proof (LL1 NI NO WN TOT0 NI32 NO32 19 w PI Hm) as W1.
    unfold arm_LENLENS. unfold abind at 1.
    destruct (lenlens_while1 19 w) as [u w1|w1|rc w1] eqn:EL.
    2:{ cbv beta iota. exact (SPS_prefix_leave (lenlens_while1 19) (fun s => is_mode s = LENLENS) w w w1
                               (LOK_lenlens_while1 Z_NO_FLUSH 19)
                               (SAsX_of_SAs _ _ _ (SA_lenlens_while1 Z_NO_FLUSH 19)) Hm EL). }
    2:{ destruct W1. }
    cbv beta. destruct W1 as (PI1 & M1 & WLE).
    assert (PW : PHI w1 <= PHI w) by (pose proof (PHI_wle _ _ WLE) as P; rewrite Hm, M1 in P; lia).
    apply (SPS_mono w1 w _ PW). clear PI Hm WLE PW EL.
    unfold abind at 1.
    assert (HV0 : 19 - is_have (w_s w1) <= Z.of_nat 19).
    { clear - PI1 M1. destruct w1 as [s c r]. cbn [w_s] in *. destruct PI1 as (_ & _ & SI & _).
      destruct SI as (_ & _ & _ & _ & QL & _). destruct (QL M1) as (_ & _ & _ & QH & _). cbn [w_s] in QH. lia. }
    destruct (LL2 NI NO WN TOT0 NI32 NO32 19 w1 PI1 M1 HV0) as (w2 & E2 & PI2 & M2 & H19 & ER & _).
    rewrite E2. cbv beta.
    assert (PW2 : PHI w2 <= PHI w1) by (unfold PHI; rewrite ER, M1, M2; lia).
    apply (SPS_mono w2 w1 _ PW2). clear M1 ER PW2 PI1 HV0 E2.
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
    lazymatch goal with |- SPS _ (arm_CODELENS iv flush ?wm) =>
      assert (PWM : pinv wm);
      [ pinv_auto;
        intros _; split; [lia|]; split; [lia|]; split; [lia|]; split; [| intros; lia];
        unfold ctab_ok; cbn [is_lencode is_lenbits is_next is_codes]; apply ctab_okf_intro; [lia | exact TC1]
      | eapply SPS_mono; [| apply (S2_CODELENS wm PWM eq_refl)]; phi_auto ]
    end.
  Qed.

  Lemma S2_TABLE : forall w, pinv w -> is_mode (w_s w) = TABLE -> SPS w (arm_TABLE iv flush w).
  Proof.
    intros w PI Hm. dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
    unfold arm_TABLE. wred.
    needbits_run 14 RIr NI32 NO32 ClNI Cinb.
    2:{ needbits_aleave NB r1 RI1. cbn [SPS STL w_s w_r ir_have ir_hold ir_bits]. right; right; left.
        split; [exact Hz|]. intros _ _. apply SCN_TABLE; [reflexivity | exact Hnlt]. }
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
    eapply SPS_mono; [| apply S2_LENLENS; [| reflexivity]; pinv_auto]. phi_auto.
  Qed.

  (** One dispatch step at a flush stop, form (C). *)
  Theorem dispatch_bts : forall w, pinv w -> DXS w (dispatch iv flush w).
  Proof.
    intros w PI.
    assert (Hw : HR w).
    { clear - PI. destruct w as [s c r]. destruct PI as (NN & LR & _). unfold LRNGq in LR. cbn in LR.
      destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hn & Hh & Hs & _). unfold HR. cbn. lia. }
    unfold dispatch. unfold abind at 1, gs at 1. cbv beta iota.
    repeat match goal with |- context [if (is_mode (w_s w) =? ?X) then _ else _] =>
      let E := fresh "E" in destruct (Z.eqb_spec (is_mode (w_s w)) X) as [E|E] end.
    all: lazymatch goal with
         | |- context [arm_HEAD] =>
             apply DXS_of_SPS; apply (SPS_of_ht_s _ (fun s => is_mode s = HEAD));
             [apply HT_HEAD | apply SA_HEAD | assumption | exact Hw]
         | |- context [arm_FLAGS] =>
             apply DXS_of_SPS; apply (SPS_of_ht_s _ (fun s => is_mode s = FLAGS));
             [apply HT_FLAGS | apply SA_FLAGS | assumption | exact Hw]
         | |- context [arm_TIME] =>
             apply DXS_of_SPS; apply (SPS_of_ht_s _ (fun s => is_mode s = TIME));
             [apply HT_TIME | apply SA_TIME | assumption | exact Hw]
         | |- context [arm_OS] =>
             apply DXS_of_SPS; apply (SPS_of_ht_s _ (fun s => is_mode s = OS));
             [apply HT_OS | apply SA_OS | assumption | exact Hw]
         | |- context [arm_EXLEN] =>
             apply DXS_of_SPS; apply (SPS_of_ht_s _ (fun s => is_mode s = EXLEN));
             [apply HT_EXLEN | apply SA_EXLEN | assumption | exact Hw]
         | |- context [arm_EXTRA] =>
             apply DXS_of_SPS; apply (SPS_of_ht_s _ (fun s => is_mode s = EXTRA));
             [apply HT_EXTRA | apply SA_EXTRA | assumption | exact Hw]
         | |- context [arm_NAME] =>
             apply DXS_of_SPS; apply (SPS_of_ht_s _ (fun s => is_mode s = NAME));
             [apply HT_NAME | apply SA_NAME | assumption | exact Hw]
         | |- context [arm_COMMENT] =>
             apply DXS_of_SPS; apply (SPS_of_ht_s _ (fun s => is_mode s = COMMENT));
             [apply HT_COMMENT | apply SA_COMMENT | assumption | exact Hw]
         | |- context [arm_HCRC] =>
             apply DXS_of_SPS; apply SPS_of_both_s with (Ps := fun s => is_mode s = HCRC);
             [apply LOK_HCRC | apply SA_HCRC | assumption]
         | |- context [arm_DICTID] => apply DXS_of_SPS; apply S2_DICTID; assumption
         | |- context [arm_DICT] => apply DXS_of_SPS; apply S2_DICT; assumption
         | |- context [arm_TYPEDO] => apply DXS_of_SPS; apply S2_TYPEDO; assumption
         | |- context [arm_TYPE] =>
             rewrite (S_TYPE iv flush HX HF); cbn [DXS]; right; right; right;
             split; [left; assumption | right; split; [reflexivity | assumption]]
         | |- context [arm_STORED] => apply DXS_of_SPS; apply S2_STORED; assumption
         | |- context [arm_COPY_] =>
             apply DXS_of_SPS; apply SPS_of_both_s with (Ps := fun s => is_mode s = COPY_);
             [apply LOK_COPY_ | apply SA_COPY_ | assumption]
         | |- context [arm_COPY] =>
             apply DXS_of_SPS; apply SPS_of_both_s with (Ps := fun s => is_mode s = COPY);
             [apply LOK_COPY | apply SA_COPY | assumption]
         | |- context [arm_TABLE] => apply DXS_of_SPS; apply S2_TABLE; assumption
         | |- context [arm_LENLENS] => apply DXS_of_SPS; apply S2_LENLENS; assumption
         | |- context [arm_CODELENS] => apply DXS_of_SPS; apply S2_CODELENS; assumption
         | |- context [arm_LEN_] =>
             apply DXS_of_SPS; apply SPS_of_both with (Ps := fun s => is_mode s = LEN_);
             [apply LOK_LEN_ | apply SAX_LEN_ | assumption]
         | |- context [arm_LEN] =>
             apply DXS_of_SPS; apply SPS_of_both with (Ps := fun s => is_mode s = LEN);
             [apply LOK_LEN | apply SAX_LEN | assumption]
         | |- context [arm_LENEXT] =>
             apply DXS_of_SPS; apply SPS_of_both with (Ps := fun s => is_mode s = LENEXT);
             [apply LOK_LENEXT | apply SAX_LENEXT | assumption]
         | |- context [arm_DIST] =>
             apply DXS_of_SPS; apply SPS_of_both with (Ps := fun s => is_mode s = DIST);
             [apply LOK_DIST | apply SAX_DIST | assumption]
         | |- context [arm_DISTEXT] =>
             apply DXS_of_SPS; apply SPS_of_both_s with (Ps := fun s => is_mode s = DISTEXT);
             [apply LOK_DISTEXT | apply SA_DISTEXT | assumption]
         | |- context [arm_MATCH] =>
             apply DXS_of_SPS; apply SPS_of_both_s with (Ps := fun s => is_mode s = MATCH);
             [apply LOK_MATCH | apply SA_MATCH | assumption]
         | |- context [arm_LIT] =>
             apply DXS_of_SPS; apply SPS_of_both_s with (Ps := fun s => is_mode s = LIT);
             [apply LOK_LIT | apply SA_LIT | assumption]
         | |- context [arm_CHECK] =>
             apply DXS_of_SPS; apply SPS_of_both_s with (Ps := fun s => is_mode s = CHECK);
             [apply LOK_CHECK | apply SA_CHECK | assumption]
         | |- context [arm_LENGTH] =>
             apply DXS_of_SPS; apply SPS_of_both_s with (Ps := fun s => is_mode s = LENGTH);
             [apply LOK_LENGTH | apply SA_LENGTH | assumption]
         | |- context [arm_DONE] =>
             apply DXS_of_SPS; apply SPS_of_both_s with (Ps := fun s => is_mode s = DONE);
             [apply LOK_DONE | apply SA_DONE | assumption]
         | |- context [arm_BAD] =>
             apply DXS_of_SPS; apply SPS_of_both_s with (Ps := fun s => is_mode s = BAD);
             [apply LOK_BAD | apply SA_BAD | assumption]
         | |- context [arm_MEM] => unfold arm_MEM, areturn; exact I
         | |- context [arm_SYNC] => unfold arm_SYNC, areturn; exact I
         end.
  Qed.

  Lemma loop_bts_nat : forall k w w', pinv w -> PHI w < Z.of_nat k ->
    iterZ (Z.of_nat k) (lstep iv flush) (fun w => (SLeave, w)) w = (SLeave, w') ->
    ir_left (w_r w') = 0 \/ RCX (ir_ret (w_r w')) \/ STL w'
    \/ (bt_stop (is_mode (w_s w')) /\ (PHI w' < PHI w \/ (w' = w /\ is_mode (w_s w) = TYPE))).
  Proof.
    induction k as [|k IH]; intros w w' P H E.
    - assert (N : 0 <= PHI w) by (eapply PHI_nonneg; eauto). lia.
    - rewrite iterZ_step in E by lia.
      assert (A : apost NI NO WN TOT0 w (dispatch iv flush w)) by (eapply dispatch_ok; eauto).
      pose proof (dispatch_bts w P) as D.
      unfold lstep in E. destruct (dispatch iv flush w) as [u w1|w1|rc w1]; cbn [apost DXS] in A, D.
      + destruct A as [P1 Dc]. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) in E by lia.
        destruct (IH w1 w' P1 ltac:(lia) E) as [R|[R|[R|[R1 [R2|[R2 R3]]]]]]; auto.
        * right; right; right. split; [exact R1 | left; lia].
        * subst w'. right; right; right. split; [exact R1 | left; lia].
      + injection E as <-. exact D.
      + discriminate E.
  Qed.

  Theorem inf_loop_bts : forall w w', pinv w -> is_mode (w_s w) <> TYPE ->
    inf_loop iv flush w = (SLeave, w') ->
    ir_left (w_r w') = 0 \/ RCX (ir_ret (w_r w')) \/ STL w' \/ (bt_stop (is_mode (w_s w')) /\ PHI w' < PHI w).
  Proof using iv flush NI NO WN TOT0 NI32 NO32 HX HF.
    intros w w' P Hm E. unfold inf_loop in E.
    assert (F : PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) by (eapply PHI_fuel; eauto).
    assert (N : 0 <= PHI w) by (eapply PHI_nonneg; eauto).
    set (n := 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64)) in *.
    rewrite <- (Z2Nat.id n) in E by lia.
    destruct (loop_bts_nat (Z.to_nat n) w w' P ltac:(rewrite Z2Nat.id by lia; exact F) E)
      as [R|[R|[R|[R1 [R2|[R2 R3]]]]]]; auto.
    exfalso. exact (Hm R3).
  Qed.
End Sites.
