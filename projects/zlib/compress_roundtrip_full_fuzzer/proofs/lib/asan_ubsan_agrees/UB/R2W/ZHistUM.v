(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W.ZHistUM: NEW twin of             (md5                                 ), pc-inflate           , I4a (               ):
   verbatim, over R2W.ZHistRM's Rel2. *)
(** * R2.ZHistU — layer 2: trips that end in MATCH ([LockR]) (pc-inflate,           ; Z1's S2)

    [LockR Q fl m]: from [RelH a b y u] and a two-sided condition [Q], a run of [m] on [y] is matched on [u]:
    [Rel2] after an [ARun] (a match may still be under way), [RelH] after a leave or a return. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistTM.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition LockR (Q : Z -> Z -> iw -> iw -> Prop) (fl : Z) (m : AM unit) : Prop :=
  forall a b y u, RelH a b y u -> Q a b y u ->
    (forall y1, m y = ARun tt y1 -> exists u1, m u = ARun tt u1 /\ Rel2 fl a b y1 u1)
    /\ (forall rc y1, m y = ARet rc y1 -> exists u1, m u = ARet rc u1 /\ RelH a b y1 u1)
    /\ (forall y1, m y = ALeave y1 -> exists u1, m u = ALeave u1 /\ RelH a b y1 u1).

Lemma LockR_of_LockH : forall Q fl m, LockH T3 m -> LockR Q fl m.
Proof.
  intros Q fl m H a b y u R _. destruct (H a b y u R I) as (H1 & H2 & H3). split; [|split; [exact H2 | exact H3]].
  intros y1 E. destruct (H1 tt y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | apply Rel2_of, R1].
Qed.

Lemma LockR_if : forall Q fl (c : bool) m1 m2, LockR Q fl m1 -> LockR Q fl m2 -> LockR Q fl (if c then m1 else m2).
Proof. intros Q fl c m1 m2 H1 H2. destruct c; assumption. Qed.

Lemma LockR_bind : forall {A} Q (Q' : A -> Z -> Z -> iw -> iw -> Prop) fl (m : AM A) (f : A -> AM unit),
  LockH T3 m ->
  (forall a b y u x y' u', Q a b y u -> RelH a b y u -> m y = ARun x y' -> m u = ARun x u' -> RelH a b y' u' ->
     Q' x a b y' u') ->
  (forall x, LockR (Q' x) fl (f x)) -> LockR Q fl (abind m f).
Proof.
  intros A Q Q' fl m f Hm HQ Hf a b y u R Qy. unfold abind. destruct (Hm a b y u R I) as (R1 & R2 & R3).
  split; [|split].
  - intros y2 E. destruct (m y) as [x y1 | y1 | rc y1] eqn:Em; try discriminate E.
    destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
    exact (proj1 (Hf x a b y1 u1 Q1 (HQ a b y u x y1 u1 Qy R Em Eu Q1)) y2 E).
  - intros rc y2 E. destruct (m y) as [x y1 | y1 | rc1 y1] eqn:Em; try discriminate E.
    + destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
      exact (proj1 (proj2 (Hf x a b y1 u1 Q1 (HQ a b y u x y1 u1 Qy R Em Eu Q1))) rc y2 E).
    + injection E as -> ->. destruct (R2 rc y2 eq_refl) as (u1 & Eu & Q1). rewrite Eu. exists u1. auto.
  - intros y2 E. destruct (m y) as [x y1 | y1 | rc1 y1] eqn:Em; try discriminate E.
    + destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
      exact (proj2 (proj2 (Hf x a b y1 u1 Q1 (HQ a b y u x y1 u1 Qy R Em Eu Q1))) y2 E).
    + injection E as ->. destruct (R3 y2 eq_refl) as (u1 & Eu & Q1). rewrite Eu. exists u1. auto.
Qed.

(** MATCH itself, at [MOk]. *)
Lemma LockR_MATCH : forall fl, LockR MOk fl (arm_MATCH ivar_slow).
Proof.
  intros fl a b y u R Hk. pose proof Hk as Hk'.
  destruct Hk' as (Hm & _ & _ & _ & HL & _ & Hc & Hp & _).
  assert (Hmu : is_mode (w_s u) = MATCH) by (rewrite <- Hm, (rh_s _ _ _ _ R); reflexivity).
  assert (L0 : ir_left (w_r y) <> 0) by lia.
  assert (Run : exists y1, arm_MATCH ivar_slow y = ARun tt y1).
  { destruct (match_fc ivar_slow (w_s y) ((ir_out (w_r y) - ir_left (w_r y))) (ir_put (w_r y)))
      as [[from cp]|] eqn:E.
    - destruct (Z.le_gt_cases 0 (Z.min (ir_left (w_r y)) cp)) as [C|C].
      + destruct (Z.lt_ge_cases (Z.min (ir_left (w_r y)) cp) (2 ^ 32)) as [C2|C2].
        * eexists. apply (arm_MATCH_run ivar_slow y from cp L0 E). lia.
        * (* U twin: left may pass 2^32; the copy is still below it, since cp <= length < 2^32 *)
          exfalso. pose proof (match_fc_cp ivar_slow (w_s y) _ _ from cp ltac:(lia) E) as Hcp.
          destruct Hk as (_ & _ & _ & _ & _ & HL32 & _). lia.
      + exfalso. pose proof (match_fc_cp ivar_slow (w_s y) _ _ from cp ltac:(lia) E). lia.
    - eexists. apply (arm_MATCH_bad ivar_slow y L0 E). }
  destruct Run as (y0 & Ey0).
  split; [|split].
  - intros y1 E. rewrite <- (dispatch_MATCH ivar_slow fl y Hm) in E.
    destruct (rel2_match_any fl a b y u y1 R Hk E) as (u1 & Eu & R1).
    exists u1. rewrite (dispatch_MATCH ivar_slow fl u Hmu) in Eu. split; [exact Eu | exact R1].
  - intros rc y1 E. rewrite Ey0 in E. discriminate E.
  - intros y1 E. rewrite Ey0 in E. discriminate E.
Qed.

End RtBudS.
