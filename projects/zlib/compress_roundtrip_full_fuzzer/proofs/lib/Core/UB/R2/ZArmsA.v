(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsA — the arms with more input and room: the chunk-relaxed property and the arms read by hand
    (pc-inflate,           ; Z1's S2)

    [MonoC dsp m]: as [MonoA], except that when [V]'s run of [m] answers [ARun], [u]'s may be one chunk ahead:
    [u]'s answer is reached from a state related to [V]'s answer by one more trip of [dsp].  COPY and MATCH copy
    [min (room, input, length)] bytes, so a smaller room or input copies less; one more trip copies the rest.
    - [MonoA_MonoC], [MonoC_bind], [MonoC_if]: the property composes.
    - [MonoA_LIT]: LIT reads [ir_left] and [ir_put] directly. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMono.
Import ListNotations.
Local Open Scope Z_scope.

Definition MonoC (dsp : AM unit) (m : AM unit) : Prop := forall dI dO V u, More dI dO V u ->
  (forall V1, m V = ARun tt V1 -> exists u1', m u = ARun tt u1'
     /\ exists u1, More dI dO V1 u1 /\ (u1 = u1' \/ dsp u1 = ARun tt u1'))
  /\ (forall rc V1, m V = ARet rc V1 -> exists u1, m u = ARet rc u1 /\ More dI dO V1 u1)
  /\ (forall V1, m V = ALeave V1 -> (exists u1, m u = ALeave u1 /\ More dI dO V1 u1) \/ Starved V1).

Lemma MonoA_MonoC : forall dsp m, MonoA m -> MonoC dsp m.
Proof.
  intros dsp m H dI dO V u M. destruct (H dI dO V u M) as (R1 & R2 & R3). split; [|split]; [|exact R2 | exact R3].
  intros V1 E. destruct (R1 tt V1 E) as (u1 & Eu & M1). exists u1. split; [exact Eu|].
  exists u1. split; [exact M1 | left; reflexivity].
Qed.

Lemma MonoC_bind : forall {A} dsp (m : AM A) (f : A -> AM unit), MonoA m -> (forall a, MonoC dsp (f a)) ->
  MonoC dsp (abind m f).
Proof.
  intros A dsp m f Hm Hf dI dO V u M. unfold abind.
  destruct (Hm dI dO V u M) as (R1 & R2 & R3).
  split; [|split].
  - intros V2 E. destruct (m V) as [a V1 | V1 | rc V1] eqn:Em; try discriminate E.
    destruct (R1 a V1 eq_refl) as (u1 & Eu & M1). rewrite Eu.
    exact (proj1 (Hf a dI dO V1 u1 M1) V2 E).
  - intros rc V2 E. destruct (m V) as [a V1 | V1 | rc1 V1] eqn:Em; try discriminate E.
    + destruct (R1 a V1 eq_refl) as (u1 & Eu & M1). rewrite Eu.
      exact (proj1 (proj2 (Hf a dI dO V1 u1 M1)) rc V2 E).
    + injection E as -> ->. destruct (R2 rc V2 eq_refl) as (u1 & Eu & M1). rewrite Eu.
      exists u1. split; [reflexivity | exact M1].
  - intros V2 E. destruct (m V) as [a V1 | V1 | rc1 V1] eqn:Em; try discriminate E.
    + destruct (R1 a V1 eq_refl) as (u1 & Eu & M1). rewrite Eu.
      exact (proj2 (proj2 (Hf a dI dO V1 u1 M1)) V2 E).
    + injection E as ->. destruct (R3 V2 eq_refl) as [(u1 & Eu & M1) | S]; [left | right; exact S].
      rewrite Eu. exists u1. split; [reflexivity | exact M1].
Qed.

Lemma MonoC_if : forall dsp (b : bool) (m1 m2 : AM unit), MonoC dsp m1 -> MonoC dsp m2 ->
  MonoC dsp (if b then m1 else m2).
Proof. intros dsp b m1 m2 H1 H2. destruct b; assumption. Qed.

(** A write inside the array. *)
Lemma arr_get_set_in : forall {A} (a : parr A) i j v, 0 <= i < arr_len a ->
  arr_get (arr_set a i v) j = if i =? j then v else arr_get a j.
Proof.
  intros A a i j v H. rewrite arr_get_set. unfold arr_inb.
  destruct (Z.eqb i j); cbn [andb]; [|reflexivity].
  rewrite (proj2 (Z.leb_le 0 i)) by lia. rewrite (proj2 (Z.ltb_lt i (arr_len a))) by lia. reflexivity.
Qed.

(** ** LIT *)

Lemma MonoA_LIT : MonoA arm_LIT.
Proof.
  intros dI dO V u M. pose proof M as M'. more_open M'.
  unfold arm_LIT. cbv [abind gr gs uc ur set_mode us aleave aret].
  destruct (Z.eqb_spec (ir_left (w_r V)) 0) as [L0|L0].
  - split; [|split].
    + intros a V1 E. discriminate E.
    + intros rc V1 E. discriminate E.
    + intros V1 E. injection E as <-. right. right. exact L0.
  - assert (L1 : ir_left (w_r u) =? 0 = false) by (apply Z.eqb_neq; lia). rewrite L1.
    split; [|split].
    + intros a V1 E. injection E as <- <-. eexists. split; [reflexivity|].
      rewrite Hs, Hpt.
      constructor; cbn [w_s w_c w_r wset_s wset_c wset_r icset_outbuf ic_input ic_outbuf ic_total_in ic_total_out
                        ic_adler ic_data_type ic_msg irset_put irset_left ir_next ir_have ir_put ir_left ir_hold
                        ir_bits ir_in ir_out ir_ret];
        first [ assumption
              | reflexivity
              | (rewrite ?Hs, ?Hnx, ?Hhd, ?Hbt, ?Hrt, ?Hti, ?Hto, ?Had, ?Hdt, ?Hms, ?Hpt; reflexivity)
              | (rewrite ?Hlf; rewrite ?wrap32_id by lia; lia)
              | (intros i; rewrite !arr_get_set_in by lia; destruct (Z.eqb_spec (ir_put (w_r V)) i);
                 [reflexivity | apply Hob])
              | (rewrite arr_len_set; rewrite ?Hlf; rewrite ?wrap32_id by lia; lia)
              | apply wrap32_range
              | lia ].
    + intros rc V1 E. discriminate E.
    + intros V1 E. discriminate E.
Qed.
