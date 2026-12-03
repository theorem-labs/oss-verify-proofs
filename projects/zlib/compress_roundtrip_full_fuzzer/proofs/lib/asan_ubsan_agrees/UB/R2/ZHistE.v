(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistE — layer 2: a head that establishes a condition for its tail; COPY_ and STORED
      (pc-inflate,           ; Z1's S2) *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistD.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition QL (Q : iw -> Prop) : Z -> Z -> iw -> Prop := fun _ _ w => Q w.

(** The head runs at no condition and leaves [Q] on the smaller side; the tail runs at [Q]. *)
Lemma LockH_bind_q : forall {A B} (Q : iw -> Prop) (m : AM A) (f : A -> AM B), LockH T3 m ->
  (forall y x y1, m y = ARun x y1 -> Q y1) -> (forall x, LockH (QL Q) (f x)) -> LockH T3 (abind m f).
Proof.
  intros A B Q m f Hm HQ Hf a b y u R _. unfold abind. destruct (Hm a b y u R I) as (R1 & R2 & R3).
  split; [|split].
  - intros x2 y2 E. destruct (m y) as [x y1 | y1 | rc y1] eqn:Em; try discriminate E.
    destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
    exact (proj1 (Hf x a b y1 u1 Q1 (HQ y x y1 Em)) x2 y2 E).
  - intros rc y2 E. destruct (m y) as [x y1 | y1 | rc1 y1] eqn:Em; try discriminate E.
    + destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
      exact (proj1 (proj2 (Hf x a b y1 u1 Q1 (HQ y x y1 Em))) rc y2 E).
    + injection E as -> ->. destruct (R2 rc y2 eq_refl) as (u1 & Eu & Q1). rewrite Eu. exists u1. auto.
  - intros y2 E. destruct (m y) as [x y1 | y1 | rc1 y1] eqn:Em; try discriminate E.
    + destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
      exact (proj2 (proj2 (Hf x a b y1 u1 Q1 (HQ y x y1 Em))) y2 E).
    + injection E as ->. destruct (R3 y2 eq_refl) as (u1 & Eu & Q1). rewrite Eu. exists u1. auto.
Qed.

Definition LenNN (w : iw) : Prop := 0 <= is_length (w_s w).

Lemma LockH_COPY_ : LockH (QL LenNN) arm_COPY_.
Proof.
  unfold arm_COPY_. apply LockH_bind.
  - apply (LockH_weak T3); [intros; exact I | apply LockH_set_mode].
  - intros a b y x y1 HP E. unfold set_mode, us in E. injection E as _ <-. exact HP.
  - intros _. exact LockH_COPY.
Qed.

Lemma LockH_STORED : forall iv fl, LockH T3 (arm_STORED iv fl).
Proof.
  intros iv fl. unfold arm_STORED.
  apply LockH_bindT; [apply LockH_BYTEBITS | intros _]. apply LockH_bindT; [apply LockH_NEEDBITS | intros _].
  apply LockH_bindT; [apply LockH_HOLD | intros hold]. apply LockH_if; [apply LockH_go_bad|].
  apply (LockH_bind_q LenNN).
  - apply LockH_us. usok_tac.
  - intros y x y1 E. unfold us in E. injection E as _ <-. unfold LenNN. cbn [w_s wset_s].
    apply (proj1 (land_ffff_range _)).
  - intros _. apply LockH_bind.
    + apply (LockH_weak T3); [intros; exact I | apply LockH_INITBITS].
    + intros a b y x y1 HP E. unfold INITBITS, ur in E. injection E as _ <-. exact HP.
    + intros _. apply LockH_bind.
      * apply (LockH_weak T3); [intros; exact I | apply LockH_set_mode].
      * intros a b y x y1 HP E. unfold set_mode, us in E. injection E as _ <-. exact HP.
      * intros _. apply LockH_if; [apply LockH_leave | exact LockH_COPY_].
Qed.

End RtBudS.
