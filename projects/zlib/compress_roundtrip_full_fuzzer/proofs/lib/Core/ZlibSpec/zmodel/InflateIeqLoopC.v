(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (Part D, SEQ_INFL16,          ,           ): InflateIeqLoop over the carrier invariant InflateInvC.pinvc
   (E9p) instead of pinv: the garbage congruence of one dispatch and of inflate's loop, from the first run's pinvc
   (InfcCall.entryc's padded entry record of a CAR state). The proofs are InflateIeqLoop's, with InflateIeqArmsC's
   TABLE / LENLENS / CODELENS and readers and InfcLoop.dispatch_ok in place of the pinv ones. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.InflateInv
  Core.ZlibSpec.zmodel.InflateInvC Core.ZlibSpec.zmodel.InfcKit Core.ZlibSpec.zmodel.InfcLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqKit Core.ZlibSpec.zmodel.InflateIeqArms1 Core.ZlibSpec.zmodel.InflateIeqArms2
  Core.ZlibSpec.zmodel.InflateIeqArms3 Core.ZlibSpec.zmodel.InflateIeqFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateIeqArmsC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateIeqLoop.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section LoopC.
  Variables (iv : ivariant) (flush NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Hypothesis AUX : iv_aux iv = true.
  Local Notation pinv := (pinvc NI NO WN TOT0).

  Ltac arm L E SQ PI HCC HWD :=
    first [ exact (L E SQ)
          | exact (L PI E SQ)
          | exact (L E (HCC ltac:(rewrite E; reflexivity)) SQ)
          | exact (L E HWD SQ) ].

  (** I_HEAD's premise HEADW0 from pinvc's last conjunct WCL, as InflateIeqLoop.HEADW0_of_pinv *)
  Lemma HEADW0_of_pinvc : forall s c r, pinv (mkW s c r) -> HEADW0 s.
  Proof.
    intros s c r PI Hb _.
    destruct PI as (_ & _ & _ & _ & _ & _ & WC). cbn [w_s] in WC. exact (proj2 (proj2 (WC Hb))).
  Qed.

  Theorem I_dispatchc : forall s1 s2 c d r, pinv (mkW s1 c r) -> SEQX (chk_guard s1 r) s1 s2 ->
    RREL (dispatch iv flush (mkW s1 c r)) (dispatch iv flush (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r PI SQ. unfold dispatch, abind, gs. cbn [w_s]. rewrite (InflateIeqLoop.SEQX_mode _ _ _ SQ).
    pose proof (fun M => CC_of_pinvc NI NO WN TOT0 s1 c r PI M) as HCC.
    pose proof (WD_of_pinvc NI NO WN TOT0 s1 c r PI) as HWD.
    destruct (Z.eqb_spec (is_mode s1) HEAD) as [E|NE1]; [exact (I_HEAD iv s1 s2 c d r E (HEADW0_of_pinvc s1 c r PI) SQ)|].
    destruct (Z.eqb_spec (is_mode s1) FLAGS) as [E|NE2]; [arm (I_FLAGS s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) TIME) as [E|NE3]; [arm (I_TIME s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) OS) as [E|NE4]; [arm (I_OS s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) EXLEN) as [E|NE5]; [arm (I_EXLEN s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) EXTRA) as [E|NE6]; [arm (I_EXTRA s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) NAME) as [E|NE7]; [arm (I_NAME s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) COMMENT) as [E|NE8]; [arm (I_COMMENT s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) HCRC) as [E|NE9]; [arm (I_HCRC s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) DICTID) as [E|NE10]; [arm (I_DICTID iv flush s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) DICT) as [E|NE11]; [arm (I_DICT iv flush s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) TYPE) as [E|NE12]; [arm (I_TYPE iv flush s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) TYPEDO) as [E|NE13]; [arm (I_TYPEDO iv flush s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) STORED) as [E|NE14]; [arm (I_STORED iv flush s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) COPY_) as [E|NE15]; [arm (I_COPY_ s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) COPY) as [E|NE16]; [arm (I_COPY s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) TABLE) as [E|NE17]; [arm (I_TABLEc iv flush NI NO WN TOT0 NI32 NO32 AUX FASTC s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) LENLENS) as [E|NE18]; [arm (I_LENLENSc iv flush NI NO WN TOT0 NI32 NO32 AUX FASTC s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) CODELENS) as [E|NE19]; [arm (I_CODELENSc iv flush NI NO WN TOT0 NI32 NO32 AUX FASTC s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) LEN_) as [E|NE20]; [arm (I_LEN_ iv AUX FASTC s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) LEN) as [E|NE21]; [arm (I_LEN iv AUX FASTC s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) LENEXT) as [E|NE22]; [arm (I_LENEXT iv AUX s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) DIST) as [E|NE23]; [arm (I_DIST iv s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) DISTEXT) as [E|NE24]; [arm (I_DISTEXT iv s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) MATCH) as [E|NE25]; [arm (I_MATCH iv s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) LIT) as [E|NE26]; [arm (I_LIT s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) CHECK) as [E|NE27]; [arm (I_CHECK s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) LENGTH) as [E|NE28]; [arm (I_LENGTH s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) DONE) as [E|NE29]; [arm (I_DONE s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) BAD) as [E|NE30]; [arm (I_BAD s1 s2 c d r) E SQ PI HCC HWD|].
    destruct (Z.eqb_spec (is_mode s1) MEM) as [E|NE31]; [arm (I_MEM s1 s2 c d r) E SQ PI HCC HWD|].
    assert (HM : HEAD <= is_mode s1 <= SYNC).
    { destruct PI as (_ & LR & _). apply LRNGq_S in LR. destruct LR as (M & _). exact M. }
    assert (E : is_mode s1 = SYNC).
    { revert HM NE1 NE2 NE3 NE4 NE5 NE6 NE7 NE8 NE9 NE10 NE11 NE12 NE13 NE14 NE15 NE16 NE17 NE18 NE19 NE20 NE21 NE22 NE23 NE24 NE25 NE26 NE27 NE28 NE29 NE30 NE31.
      clear. unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY, TABLE,
        LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC. lia. }
    arm (I_SYNC s1 s2 c d r) E SQ PI HCC HWD.
  Qed.

  Theorem I_loopc : forall w1 w2, pinv w1 -> WEQ w1 w2 ->
    fst (inf_loop iv flush w1) = fst (inf_loop iv flush w2) /\ WEQ (snd (inf_loop iv flush w1)) (snd (inf_loop iv flush w2)).
  Proof using iv flush NI NO WN TOT0 NI32 NO32 AUX.
    intros w1 w2 PI WQ. unfold inf_loop.
    replace (ic_avail_in (w_c w2)) with (ic_avail_in (w_c w1)) by (destruct WQ as (Ec & _); rewrite Ec; destruct (w_c w1); reflexivity).
    replace (ic_avail_out (w_c w2)) with (ic_avail_out (w_c w1)) by (destruct WQ as (Ec & _); rewrite Ec; destruct (w_c w1); reflexivity).
    apply (InflateIeqLoop.iterZ_lock2 (fun a b => pinv a /\ WEQ a b) (fun u v => fst u = fst v /\ WEQ (snd u) (snd v))).
    - split; assumption.
    - intros a b [PA AB]. destruct a as [s1 c r], b as [s2 c2 r2]. destruct AB as (Ec & Er & SQ). cbn [w_c w_r w_s] in Ec, Er, SQ. subst r2. rewrite Ec.
      pose proof (I_dispatchc s1 s2 c (ic_data_type c2) r PA SQ) as RR.
      pose proof (proj2 (InfcLoop.dispatch_ok iv flush NI NO WN TOT0 NI32 NO32 _ PA)) as AP.
      destruct (dispatch iv flush (mkW s1 c r)) as [[] wa|wa|rc wa];
        destruct (dispatch iv flush (mkW s2 (cdt c (ic_data_type c2)) r)) as [[] wb|wb|rc2 wb]; cbn [RREL] in RR; try contradiction.
      + split; [exact (proj1 AP) | exact (proj2 RR)].
      + cbn [fst snd]. split; [reflexivity | exact RR].
      + cbn [fst snd]. destruct RR as [-> RR]. split; [reflexivity | exact RR].
    - intros a b [_ AB]. cbn [fst snd]. split; [reflexivity | exact AB].
  Qed.
End LoopC.
(* LIA_LEAK firewall: the kits loaded above set zify's division flag to false; every loader of this file gets back the
   default *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
