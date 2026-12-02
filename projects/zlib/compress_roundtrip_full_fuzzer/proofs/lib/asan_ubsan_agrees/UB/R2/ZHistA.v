(* U twin of             (pc-inflate           , P5 of every size, added by                      ): as                's twins. *)
(** * R2.ZHistA — layer 2's lockstep property and its primitives (pc-inflate,           ; Z1's S2)

    [LockH P m]: from [RelH a b y u] with [P a b y], whatever [m] does on [y] it does on [u] (same answer), and
    [RelH a b] holds again.  Primitives that read no patch field and touch no shifted register compose; [gs] and
    [us] carry side conditions that [reflexivity] closes at the use site. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition LockH {A} (P : Z -> Z -> iw -> Prop) (m : AM A) : Prop := forall a b y u, RelH a b y u -> P a b y ->
  (forall x y1, m y = ARun x y1 -> exists u1, m u = ARun x u1 /\ RelH a b y1 u1)
  /\ (forall rc y1, m y = ARet rc y1 -> exists u1, m u = ARet rc u1 /\ RelH a b y1 u1)
  /\ (forall y1, m y = ALeave y1 -> exists u1, m u = ALeave u1 /\ RelH a b y1 u1).

Lemma LockH_weak : forall {A} (P P' : Z -> Z -> iw -> Prop) (m : AM A), (forall a b y, P' a b y -> P a b y) ->
  LockH P m -> LockH P' m.
Proof. intros A P P' m W H a b y u R HP. exact (H a b y u R (W a b y HP)). Qed.

Lemma LockH_ret : forall {A} P (x : A), LockH P (aret x).
Proof.
  intros A P x a b y u R _. unfold aret. split; [|split].
  - intros x' y1 E. injection E as <- <-. exists u. auto.
  - intros rc y1 E. discriminate E.
  - intros y1 E. discriminate E.
Qed.

Lemma LockH_leave : forall {A} P, LockH P (@aleave A).
Proof.
  intros A P a b y u R _. unfold aleave. split; [|split].
  - intros x y1 E. discriminate E.
  - intros rc y1 E. discriminate E.
  - intros y1 E. injection E as <-. exists u. auto.
Qed.

Lemma LockH_return : forall {A} P rc, LockH P (@areturn A rc).
Proof.
  intros A P rc a b y u R _. unfold areturn. split; [|split].
  - intros x y1 E. discriminate E.
  - intros rc' y1 E. injection E as <- <-. exists u. auto.
  - intros y1 E. discriminate E.
Qed.

Lemma LockH_if : forall {A} P (c : bool) (m1 m2 : AM A), LockH P m1 -> LockH P m2 -> LockH P (if c then m1 else m2).
Proof. intros A P c m1 m2 H1 H2. destruct c; assumption. Qed.

(** A bind whose head keeps [P]. *)
Lemma LockH_bind : forall {A B} P (m : AM A) (f : A -> AM B), LockH P m ->
  (forall a b y x y1, P a b y -> m y = ARun x y1 -> P a b y1) ->
  (forall x, LockH P (f x)) -> LockH P (abind m f).
Proof.
  intros A B P m f Hm HP Hf a b y u R Py. unfold abind. destruct (Hm a b y u R Py) as (R1 & R2 & R3).
  split; [|split].
  - intros x2 y2 E. destruct (m y) as [x y1 | y1 | rc y1] eqn:Em; try discriminate E.
    destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
    exact (proj1 (Hf x a b y1 u1 Q1 (HP a b y x y1 Py Em)) x2 y2 E).
  - intros rc y2 E. destruct (m y) as [x y1 | y1 | rc1 y1] eqn:Em; try discriminate E.
    + destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
      exact (proj1 (proj2 (Hf x a b y1 u1 Q1 (HP a b y x y1 Py Em))) rc y2 E).
    + injection E as -> ->. destruct (R2 rc y2 eq_refl) as (u1 & Eu & Q1). rewrite Eu. exists u1. auto.
  - intros y2 E. destruct (m y) as [x y1 | y1 | rc1 y1] eqn:Em; try discriminate E.
    + destruct (R1 x y1 eq_refl) as (u1 & Eu & Q1). rewrite Eu.
      exact (proj2 (proj2 (Hf x a b y1 u1 Q1 (HP a b y x y1 Py Em))) y2 E).
    + injection E as ->. destruct (R3 y2 eq_refl) as (u1 & Eu & Q1). rewrite Eu. exists u1. auto.
Qed.

End RtBudS.
