(*        (E11, 2026-10-29): the model step under DICT with a dictionary set (havedict <> 0, the state
   inflateSetDictionary leaves): arm_DICT runs set_adler_check 1 ;; set_mode TYPE ;; arm_TYPE, so J6U's chain into
   arm_TYPE_sim needs pinvc at the state in between. The model kit proves it as InfcArms2.P_DICT's chain_tail does, for
   DICT itself and for DICTID (NEEDBITS 32, check, INITBITS, DICT, then the same). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInv InflateInvRun InfcKit InfcArms1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import InflateInvC.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** DICT, havedict <> 0: the TYPE state after set_adler_check 1 ;; set_mode TYPE *)
Lemma pinvc_dict1 : forall NI NO WN TOT0 w,
  pinvc NI NO WN TOT0 w -> is_mode (w_s w) = DICT ->
  pinvc NI NO WN TOT0 (mkW (iset_mode (iset_check (w_s w) iadler32_init) TYPE) (icset_adler (w_c w) iadler32_init) (w_r w)).
Proof.
  intros NI NO WN TOT0 w PI Hm. pose proof (proj1 PI) as (NI32 & NO32).
  dworld w. cbn [w_s is_mode] in Hm. pinv_open PI. subst f_mode. sinv_triage.
  wred. unfold iadler32_init. pinv_auto.
Qed.

(** DICTID: NEEDBITS 32 gave r1; then check := ZSWAP32 hold, INITBITS, DICT, and DICT's havedict <> 0 step *)
Lemma pinvc_dictid1 : forall NI NO WN TOT0 w r1,
  pinvc NI NO WN TOT0 w -> is_mode (w_s w) = DICTID ->
  NEEDBITS 32 w = ARun tt (mkW (w_s w) (w_c w) r1) ->
  pinvc NI NO WN TOT0
    (mkW (iset_mode (iset_check (iset_mode (iset_check (w_s w) (ZSWAP32 (ir_hold r1))) DICT) iadler32_init) TYPE)
         (icset_adler (icset_adler (w_c w) (ZSWAP32 (ir_hold r1))) iadler32_init) (irset_bits (irset_hold r1 0) 0)).
Proof.
  intros NI NO WN TOT0 w r1 PI Hm HN. pose proof (proj1 PI) as (NI32 & NO32).
  dworld w. cbn [w_s w_c is_mode] in Hm, HN |- *. pinv_open PI. subst f_mode. sinv_triage.
  match type of HN with NEEDBITS 32 (mkW ?s ?c ?r) = _ =>
    pose proof (NEEDBITS_run _ _ NI32 NO32 32 s c r RIr ltac:(liaq) ClNI Cinb) as NB end.
  rewrite HN in NB. cbv beta iota in NB.
  destruct NB as (r1' & E & RI1 & S5 & Htc & Hnb & Hnor & Hnhv & Hnpre & Hnle).
  injection E as E. subst r1.
  destruct r1' as [n1 h1 p1 l1 ho1 b1 i1 o1 rt1].
  unfold same5 in S5; unfold tcons in Htc; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in S5, Htc, Hnb, Hnor, Hnhv, Hnpre, Hnle.
  destruct S5 as (-> & -> & -> & -> & ->).
  wred. pose proof (RINV_init _ _ NI32 NO32 _ RI1) as [RI2 _]. rinv_open RI2. pose proof (ZSWAP32_range ho1) as ZR.
  unfold iadler32_init. pinv_auto.
Qed.
