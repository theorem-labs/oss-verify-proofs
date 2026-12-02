(*                           (round B of the 1.4 top, TrArms route P): rt14 REPLACE; MonoA_DICT at the 1.4 DICT arm
   (total_in updated before Z_NEED_DICT), with dict_need_w and more_dict_need.  Edits marked [14]. *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fDisp — one slow trip is chunk-relaxed at every mode, the dictionary modes included (pc-inflate,
                ;       , Z1 at zlib / raw / auto handles, step 2). NEW.

    R2/UB.R2.ZDisp.dispatch_MonoCP holds under [Good] = match_rng plus "not DICTID / DICT", since a gzip stream never reaches
    the dictionary modes. A zlib session can (a stream with FDICT set). [dispatch_MonoCP'] drops that clause: DICTID
    (NEEDBITS 32, the dictionary id into adler / check, INITBITS, DICT) and DICT (RESTORE then Z_NEED_DICT, or TYPE)
    are MonoA from the pieces that already are, plus [MonoA_RESTORE] (RESTORE writes the icall's next / avail, which
    [More] leaves free, and the state's hold / bits from registers [More] makes equal). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsJ.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition Good' (V : iw) : Prop := match_rng V.

Lemma Good_Good' : forall V, Good V -> Good' V.
Proof. intros V (R & _ & _). exact R. Qed.

Lemma more_RESTORE : forall dI dO V u, More dI dO V u -> More dI dO (RESTORE V) (RESTORE u).
Proof.
  intros dI dO [sV cV rV] [su cu ru] M.
  destruct M as [Hs Hnx Hhv Hpt Hlf Hhd Hbt Hin Hou Hrt Hip Hob Htin Htout Had Hdt Hms HdI HdO HhV Hhu HlV Hlu
                 HnV HpV HrV Hru].
  cbn [w_s w_c w_r] in *. subst su.
  unfold RESTORE. cbn [w_s w_c w_r].
  constructor; cbn [w_s w_c w_r];
    try first [ assumption | (rewrite Hhd, Hbt; reflexivity) | reflexivity ].
Qed.

Lemma MonoA_RESTORE : MonoA (amodify RESTORE).
Proof.
  intros dI dO V u M. unfold amodify. split; [|split].
  - intros a V1 E. injection E as <- <-. eexists. split; [reflexivity|]. exact (more_RESTORE dI dO V u M).
  - intros rc V1 E. discriminate E.
  - intros V1 E. discriminate E.
Qed.

(* [14] zlib 1.4 DICT (inflate.c l.709-712): RESTORE, then total_in += in - avail_in, then Z_NEED_DICT.  The RESTOREd
   avail_in is the register have, and [More] adds dI to both in and have, so in - have, and so total_in, agree. *)
Definition dict_need_w (w : iw) : iw :=
  wset_c (RESTORE w) (icset_total_in (w_c (RESTORE w))
    (wrap64 (ic_total_in (w_c (RESTORE w)) + wrap32 (ir_in (w_r w) - ir_have (w_r w))))).

Lemma more_dict_need : forall dI dO V u, More dI dO V u -> More dI dO (dict_need_w V) (dict_need_w u).
Proof.
  intros dI dO V u M. pose proof (more_RESTORE dI dO V u M) as MR.
  pose proof (mo_have _ _ _ _ M) as Hhv. pose proof (mo_in _ _ _ _ M) as Hin.
  destruct MR as [Hs Hnx Hhv' Hpt Hlf Hhd Hbt Hin' Hou Hrt Hip Hob Htin Htout Had Hdt Hms HdI HdO HhV Hhu HlV Hlu
                  HnV HpV HrV Hru].
  unfold dict_need_w, wset_c. constructor; cbn [w_s w_c w_r]; try assumption.
  cbn [ic_total_in icset_total_in]. rewrite Htin, Hin, Hhv.
  replace (ir_in (w_r V) + dI - (ir_have (w_r V) + dI)) with (ir_in (w_r V) - ir_have (w_r V)) by lia.
  reflexivity.
Qed.

Lemma MonoA_DICT : forall iv fl, MonoA (arm_DICT iv fl).
Proof.
  intros iv fl. unfold arm_DICT. apply MonoA_bind; [apply MonoA_gs|]. intros s.
  apply MonoA_if.
  - intros dI dO V u M. split; [|split].
    + intros a V1 E. cbn in E. discriminate E.
    + intros rc V1 E. cbn in E. injection E as <- <-. eexists. split; [reflexivity|].
      exact (more_dict_need dI dO V u M).
    + intros V1 E. cbn in E. discriminate E.
  - apply MonoA_bind; [apply MonoA_set_adler_check|]. intros _.
    apply MonoA_bind; [apply MonoA_set_mode|]. intros _. apply MonoA_TYPE.
Qed.

Lemma MonoA_DICTID : forall iv fl, MonoA (arm_DICTID iv fl).
Proof.
  intros iv fl. unfold arm_DICTID.
  apply MonoA_bind; [apply MonoA_NEEDBITS|]. intros _.
  apply MonoA_bind; [apply MonoA_HOLD|]. intros h.
  apply MonoA_bind; [apply MonoA_set_adler_check|]. intros _.
  apply MonoA_bind; [apply MonoA_INITBITS|]. intros _.
  apply MonoA_bind; [apply MonoA_set_mode|]. intros _. apply MonoA_DICT.
Qed.

Theorem dispatch_MonoCP' : forall fl, MonoCP Good' (dispatch ivar_slow fl) (dispatch ivar_slow fl).
Proof.
  intros fl dI dO V u M R. pose proof (mo_s _ _ _ _ M) as Hs.
  rewrite (dispatch_sel fl V), (dispatch_sel fl u), Hs. unfold sel. cbv zeta.
  repeat (match goal with |- context [if is_mode (w_s V) =? ?X then _ else _] =>
            destruct (Z.eqb_spec (is_mode (w_s V)) X); cbv beta iota end);
  first
  [ exact (MonoCP_MonoA (fun _ => True) _ _ (MonoA_HEAD ivar_slow) dI dO V u M I)
  | exact (MonoCP_FLAGS _ dI dO V u M R)
  | exact (MonoCP_TIME _ dI dO V u M R)
  | exact (MonoCP_OS _ dI dO V u M R)
  | exact (MonoCP_EXLEN _ dI dO V u M R)
  | exact (MonoCP_EXTRA _ dI dO V u M R)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_NAME dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_COMMENT dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_HCRC dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ (MonoA_DICTID ivar_slow fl) dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ (MonoA_DICT ivar_slow fl) dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ (MonoA_TYPE ivar_slow fl) dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ (MonoA_TYPEDO ivar_slow fl) dI dO V u M I)
  | exact (MonoCP_STORED ivar_slow fl dI dO V u M R)
  | exact (MonoCP_COPY_ ivar_slow fl dI dO V u M R)
  | (apply (MonoCP_COPY ivar_slow fl dI dO V u M); split; assumption)
  | exact (MonoCP_TABLE fl dI dO V u M R)
  | exact (MonoCP_LENLENS fl dI dO V u M R)
  | exact (MonoCP_CODELENS fl dI dO V u M R)
  | exact (MonoCP_LEN_s fl dI dO V u M R)
  | exact (MonoCP_LENs fl dI dO V u M R)
  | exact (MonoCP_LENEXT ivar_slow fl dI dO V u M R)
  | exact (MonoCP_DIST ivar_slow fl dI dO V u M R)
  | exact (MonoCP_DISTEXT ivar_slow fl dI dO V u M R)
  | (apply (MonoCP_MATCH ivar_slow fl dI dO V u M); split; assumption)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_LIT dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_CHECK dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_LENGTH dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_DONE dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_BAD dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ MonoA_MEM dI dO V u M I)
  | exact (MonoCP_MonoA (fun _ => True) _ _ (MonoA_return Z_STREAM_ERROR) dI dO V u M I) ].
Qed.
