(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3bSplitM — R2/UB.R2.Z5Split.dispatch_split with the trip's start mode in the inline-chain case (pc-inflate,
                ;        I3b link 2). NEW.

    [WMIDm w wm]: [UB.R2.Z5Split.WMID w wm], with its third case (the inline chain TABLE -> LENLENS -> CODELENS -> LEN_,
    whose mid state is where the same trip with flush Z_TREES leaves) also naming the start's mode: TABLE, LENLENS or
    CODELENS. [dispatch_splitM]: [dispatch_split] over [WMIDm]; the proof is dispatch_split's, with the start's mode
    recorded in each of the three inline-chain cases. Link 2 needs the mode to pair the Z_TREES leave with RT's. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Split.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition WMIDm (w wm : iw) : Prop :=
  (is_mode (w_s w) = LEN /\ wm = w)
  \/ (is_mode (w_s w) = LEN_ /\ wm = setLEN w)
  \/ ((is_mode (w_s w) = TABLE \/ is_mode (w_s w) = LENLENS \/ is_mode (w_s w) = CODELENS)
      /\ exists w2, is_mode (w_s w2) = LEN_ /\ dispatch ivar_ref Z_TREES w = ALeave w2 /\ wm = setLEN w2).

Lemma WMIDm_WMID : forall w wm, WMIDm w wm -> WMID w wm.
Proof.
  intros w wm [H|[H|[_ H]]]; [left; exact H | right; left; exact H | right; right; exact H].
Qed.

Theorem dispatch_splitM : forall w,
  dispatch ivar_ref Z_NO_FLUSH w = dispatch ivar_slow Z_NO_FLUSH w
  \/ exists wm, is_mode (w_s wm) = LEN /\ WMIDm w wm
       /\ dispatch ivar_ref Z_NO_FLUSH w = arm_LEN ivar_ref wm /\ dispatch ivar_slow Z_NO_FLUSH w = arm_LEN ivar_slow wm.
Proof.
  intros w. destruct (Z.eq_dec (is_mode (w_s w)) TABLE) as [ET|NT].
  { rewrite !(dispatch_TABLE _ _ w ET), !TB_eq.
    destruct (HOLEM_comp _ _ _ _ HOLE_TB (HOLEM_comp _ _ _ _ HOLE_LL HOLE_CL) w) as [L | (w2 & M2 & R)];
      cbv beta in *.
    - left. apply L.
    - right. exists (setLEN w2). split; [reflexivity|]. split.
      + right; right. split; [left; exact ET|]. exists w2. split; [exact M2|]. split; [| reflexivity].
        rewrite (dispatch_TABLE _ _ w ET), TB_eq, R. apply KF_TREES. reflexivity.
      + rewrite !R. split; apply KF_NF; reflexivity. }
  destruct (Z.eq_dec (is_mode (w_s w)) LENLENS) as [EL|NL].
  { rewrite !(dispatch_LENLENS _ _ w EL), !LL_eq.
    destruct (HOLEM_comp _ _ _ _ HOLE_LL HOLE_CL w) as [L | (w2 & M2 & R)]; cbv beta in *.
    - left. apply L.
    - right. exists (setLEN w2). split; [reflexivity|]. split.
      + right; right. split; [right; left; exact EL|]. exists w2. split; [exact M2|]. split; [| reflexivity].
        rewrite (dispatch_LENLENS _ _ w EL), LL_eq, R. apply KF_TREES. reflexivity.
      + rewrite !R. split; apply KF_NF; reflexivity. }
  destruct (Z.eq_dec (is_mode (w_s w)) CODELENS) as [EC|NC].
  { rewrite !(dispatch_CODELENS _ _ w EC), !CL_eq.
    destruct (HOLE_CL w) as [L | (w2 & M2 & R)]; cbv beta in *.
    - left. apply L.
    - right. exists (setLEN w2). split; [reflexivity|]. split.
      + right; right. split; [right; right; exact EC|]. exists w2. split; [exact M2|]. split; [| reflexivity].
        rewrite (dispatch_CODELENS _ _ w EC), CL_eq, R. apply KF_TREES. reflexivity.
      + rewrite !R. split; apply KF_NF; reflexivity. }
  destruct (Z.eq_dec (is_mode (w_s w)) LEN_) as [E_|N_].
  { rewrite !(dispatch_LEN_ _ _ w E_). right. exists (setLEN w). split; [reflexivity|].
    split; [right; left; split; [exact E_ | reflexivity]|]. split; apply LEN__eq. }
  destruct (Z.eq_dec (is_mode (w_s w)) LEN) as [EN|NN].
  { rewrite !(dispatch_LEN _ _ w EN). right. exists w. split; [exact EN|].
    split; [left; split; [exact EN | reflexivity]|]. split; reflexivity. }
  left. unfold dispatch. rewrite !abind_run. cbn [gs]. cbv beta zeta.
  repeat match goal with
  | |- (if is_mode (w_s w) =? ?Y then _ else _) w = (if is_mode (w_s w) =? ?Y then _ else _) w =>
      let H := fresh "H" in destruct (is_mode (w_s w) =? Y) eqn:H; cbv beta iota;
      [ apply Z.eqb_eq in H; first [ exfalso; congruence | apply app_eq; reflexivity ] | ]
  end.
  apply app_eq. reflexivity.
Qed.
