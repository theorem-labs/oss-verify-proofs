(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2W.ZLoopW — R2/ZLoop's Rel, with the big run's trip that the second case lands on (pc-inflate,           ;
      I4a). NEW.

    R2/ZLoop's [Rel V u] is [More V u], or [More V uv] for a state [uv] whose trip lands on [u] (the bigger call
    finished a relaxed COPY / MATCH one trip earlier). The distance bound of I4a needs the bigger call's own trip that
    landed on [u]: [RelW u0 V u] adds a state [w0] on the bigger run from [u0], not at LIT, whose trip lands on [u].
    - [lit_step]: a LIT trip is exact under [More] (R2/UB.R2.ZArmsA.MonoA_LIT), so it never makes the second case;
    - [rel_stepsW]: R2/ZLoop's [rel_steps] for [RelW]; [RelW_Rel] reuses ZLoop's leave / return lemmas. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZLoop.
Import ListNotations.
Local Open Scope Z_scope.

Definition RelW (fl dI dO : Z) (u0 V u : iw) : Prop :=
  More dI dO V u
  \/ exists uv w0, More dI dO V uv /\ dispatch ivar_slow fl uv = ARun tt u
       /\ Steps ivar_slow fl u0 w0 /\ is_mode (w_s w0) <> LIT /\ dispatch ivar_slow fl w0 = ARun tt u.

Lemma RelW_Rel : forall fl dI dO u0 V u, RelW fl dI dO u0 V u -> Rel fl dI dO V u.
Proof.
  intros fl dI dO u0 V u [M | (uv & w0 & M & D & _)]; [left; exact M | right; exists uv; split; assumption].
Qed.

Lemma lit_step : forall fl dI dO V u V1, More dI dO V u -> is_mode (w_s V) = LIT ->
  dispatch ivar_slow fl V = ARun tt V1 -> exists u1, dispatch ivar_slow fl u = ARun tt u1 /\ More dI dO V1 u1.
Proof.
  intros fl dI dO V u V1 M Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  rewrite (dispatch_sel fl V), Hm in E. rewrite (dispatch_sel fl u), Hs, Hm.
  change (sel fl LIT) with arm_LIT in E |- *.
  exact (proj1 (MonoA_LIT dI dO V u M) tt V1 E).
Qed.

Lemma rel_step_runW : forall fl dI dO u0 V u V1, RelW fl dI dO u0 V u -> Steps ivar_slow fl u0 u -> Good V ->
  dispatch ivar_slow fl V = ARun tt V1 -> exists u1, Steps ivar_slow fl u u1 /\ RelW fl dI dO u0 V1 u1.
Proof.
  intros fl dI dO u0 V u V1 [M | (uv & w0 & M & Ed & Sw0 & Lw0 & Dw0)] Su HG E.
  - destruct (Z.eq_dec (is_mode (w_s V)) LIT) as [L | L].
    + destruct (lit_step fl dI dO V u V1 M L E) as (u1 & Eu & M1). exists u1.
      split; [exact (Steps_one _ _ _ _ Eu) | left; exact M1].
    + destruct (dispatch_MonoCP fl dI dO V u M HG) as (R1 & _ & _).
      destruct (R1 V1 E) as (u1' & Eu & x & Mx & Ox). exists u1'. split; [exact (Steps_one _ _ _ _ Eu)|].
      destruct Ox as [<- | Dx]; [left; exact Mx|].
      right. exists x, u. split; [exact Mx|]. split; [exact Dx|]. split; [exact Su|].
      split; [rewrite (mo_s _ _ _ _ M); exact L | exact Eu].
  - destruct (dispatch_MonoCP fl dI dO V uv M HG) as (R1 & _ & _).
    destruct (R1 V1 E) as (u1' & Eu & x & Mx & Ox). rewrite Ed in Eu. injection Eu as <-.
    exists u. split; [apply St_refl|].
    destruct Ox as [<- | Dx]; [left; exact Mx|].
    right. exists x, w0. split; [exact Mx|]. split; [exact Dx|]. split; [exact Sw0|]. split; [exact Lw0 | exact Dw0].
Qed.

Lemma rel_stepsW : forall fl dI dO u0 V V', Steps ivar_slow fl V V' ->
  (forall W, Steps ivar_slow fl V W -> Good W) ->
  forall u, Steps ivar_slow fl u0 u -> RelW fl dI dO u0 V u ->
  exists u', Steps ivar_slow fl u u' /\ RelW fl dI dO u0 V' u'.
Proof.
  intros fl dI dO u0 V V' H. induction H as [V | V x V' Ed Hs IH]; intros HG u Su R.
  - exists u. split; [apply St_refl | exact R].
  - destruct (rel_step_runW fl dI dO u0 V u x R Su (HG V (St_refl _ _ _)) Ed) as (u1 & S1 & R1).
    destruct (IH (fun W HW => HG W (St_step _ _ _ _ _ Ed HW)) u1 (Steps_trans _ _ _ _ _ Su S1) R1)
      as (u' & S' & R').
    exists u'. split; [exact (Steps_trans _ _ _ _ _ S1 S') | exact R'].
Qed.
