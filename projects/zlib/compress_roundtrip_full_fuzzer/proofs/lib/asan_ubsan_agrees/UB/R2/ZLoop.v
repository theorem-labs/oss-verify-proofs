(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZLoop — a call's trips against the bigger call's trips (pc-inflate,           ; Z1's S2, layer 1)

    [Rel V u]: [More V u], or [More V uv] for a state [uv] one trip before [u] (after a relaxed COPY / MATCH trip, the
    bigger call is one dispatch ahead).  Over the smaller call's trips (every state [Good]):
    - [rel_steps]: the bigger call follows with trips of its own and [Rel] holds again;
    - [rel_step_ret]: a return of the smaller call is the bigger call's return, with [More];
    - [rel_step_leave]: a leave of the smaller call is the bigger call's leave with [More], or the smaller call is
      starved. *)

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
Import ListNotations.
Local Open Scope Z_scope.

Definition Rel (fl dI dO : Z) (V u : iw) : Prop :=
  More dI dO V u \/ exists uv, More dI dO V uv /\ dispatch ivar_slow fl uv = ARun tt u.

Lemma rel_step_run : forall fl dI dO V u V1, Rel fl dI dO V u -> Good V -> dispatch ivar_slow fl V = ARun tt V1 ->
  exists u1, Steps ivar_slow fl u u1 /\ Rel fl dI dO V1 u1.
Proof.
  intros fl dI dO V u V1 [M | (uv & M & Ed)] HG E.
  - destruct (dispatch_MonoCP fl dI dO V u M HG) as (R1 & _ & _).
    destruct (R1 V1 E) as (u1' & Eu & x & Mx & Ox). exists u1'. split; [exact (Steps_one _ _ _ _ Eu)|].
    destruct Ox as [<- | Dx]; [left; exact Mx | right; exists x; split; [exact Mx | exact Dx]].
  - destruct (dispatch_MonoCP fl dI dO V uv M HG) as (R1 & _ & _).
    destruct (R1 V1 E) as (u1' & Eu & x & Mx & Ox). rewrite Ed in Eu. injection Eu as <-.
    exists u. split; [apply St_refl|].
    destruct Ox as [<- | Dx]; [left; exact Mx | right; exists x; split; [exact Mx | exact Dx]].
Qed.

Lemma rel_step_ret : forall fl dI dO V u rc V1, Rel fl dI dO V u -> Good V -> dispatch ivar_slow fl V = ARet rc V1 ->
  exists u1, dispatch ivar_slow fl u = ARet rc u1 /\ More dI dO V1 u1.
Proof.
  intros fl dI dO V u rc V1 [M | (uv & M & Ed)] HG E.
  - destruct (dispatch_MonoCP fl dI dO V u M HG) as (_ & R2 & _). exact (R2 rc V1 E).
  - destruct (dispatch_MonoCP fl dI dO V uv M HG) as (_ & R2 & _).
    destruct (R2 rc V1 E) as (u1 & Eu & _). rewrite Ed in Eu. discriminate Eu.
Qed.

Lemma rel_step_leave : forall fl dI dO V u V1, Rel fl dI dO V u -> Good V -> dispatch ivar_slow fl V = ALeave V1 ->
  (exists u1, dispatch ivar_slow fl u = ALeave u1 /\ More dI dO V1 u1) \/ Starved V1.
Proof.
  intros fl dI dO V u V1 [M | (uv & M & Ed)] HG E.
  - destruct (dispatch_MonoCP fl dI dO V u M HG) as (_ & _ & R3). exact (R3 V1 E).
  - destruct (dispatch_MonoCP fl dI dO V uv M HG) as (_ & _ & R3).
    destruct (R3 V1 E) as [(u1 & Eu & _) | S]; [rewrite Ed in Eu; discriminate Eu | right; exact S].
Qed.

Lemma rel_steps : forall fl dI dO V V', Steps ivar_slow fl V V' ->
  (forall W, Steps ivar_slow fl V W -> Good W) ->
  forall u, Rel fl dI dO V u -> exists u', Steps ivar_slow fl u u' /\ Rel fl dI dO V' u'.
Proof.
  intros fl dI dO V V' H. induction H as [V | V x V' Ed Hs IH]; intros HG u R.
  - exists u. split; [apply St_refl | exact R].
  - destruct (rel_step_run fl dI dO V u x R (HG V (St_refl _ _ _)) Ed) as (u1 & S1 & R1).
    destruct (IH (fun W HW => HG W (St_step _ _ _ _ _ Ed HW)) u1 R1) as (u' & S' & R').
    exists u'. split; [exact (Steps_trans _ _ _ _ _ S1 S') | exact R'].
Qed.

(** The smaller call's loop, by its three endings (the pause is excluded later by the fuel bound). *)
Theorem rel_loop : forall fl dI dO V u stop V',
  inf_loop ivar_slow fl V = (stop, V') ->
  (forall W, Steps ivar_slow fl V W -> Good W) -> More dI dO V u ->
  (exists rc, stop = SRet rc /\ exists um u', Steps ivar_slow fl u um /\ dispatch ivar_slow fl um = ARet rc u'
                                  /\ More dI dO V' u')
  \/ (stop = SLeave /\ exists um u', Steps ivar_slow fl u um /\ dispatch ivar_slow fl um = ALeave u'
                                     /\ More dI dO V' u')
  \/ (stop = SLeave /\ Starved V' /\ exists Vm um, Steps ivar_slow fl V Vm /\ dispatch ivar_slow fl Vm = ALeave V'
                                              /\ Steps ivar_slow fl u um /\ Rel fl dI dO Vm um)
  \/ (stop = SLeave /\ Steps ivar_slow fl V V').
Proof.
  intros fl dI dO V u stop V' E HG M.
  destruct (inf_loop_cases ivar_slow fl V stop V' E) as [(-> & Vm & Hs & Hd) | [(rc & -> & Vm & Hs & Hd) | (-> & Hs)]].
  - destruct (rel_steps fl dI dO V Vm Hs HG u (or_introl M)) as (um & Su & R).
    destruct (rel_step_leave fl dI dO Vm um V' R (HG Vm Hs) Hd) as [(u' & Eu & M') | S].
    + right; left. split; [reflexivity|]. exists um, u'. auto.
    + right; right; left. split; [reflexivity|]. split; [exact S|]. exists Vm, um. auto.
  - destruct (rel_steps fl dI dO V Vm Hs HG u (or_introl M)) as (um & Su & R).
    destruct (rel_step_ret fl dI dO Vm um rc V' R (HG Vm Hs) Hd) as (u' & Eu & M').
    left. exists rc. split; [reflexivity|]. exists um, u'. auto.
  - right; right; right. split; [reflexivity | exact Hs].
Qed.
