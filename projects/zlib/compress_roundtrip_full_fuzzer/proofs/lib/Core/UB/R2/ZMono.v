(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZMono — computations that do the same with more input and room (pc-inflate,           ; Z1's S2)

    [MonoA m]: whatever [m] does from a state [V], it does the same from any [u] with [More dI dO V u], except that
    where [V] leaves for want of input or room ([Starved]), [u] may go on.  It is closed under bind and if, and holds
    for every primitive that reads neither [ir_have] nor [ir_left] except through PULLBYTE. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
Import ListNotations.
Local Open Scope Z_scope.

Definition Starved (w : iw) : Prop := ir_have (w_r w) = 0 \/ ir_left (w_r w) = 0.

Definition MonoA {A} (m : AM A) : Prop := forall dI dO V u, More dI dO V u ->
  (forall a V1, m V = ARun a V1 -> exists u1, m u = ARun a u1 /\ More dI dO V1 u1)
  /\ (forall rc V1, m V = ARet rc V1 -> exists u1, m u = ARet rc u1 /\ More dI dO V1 u1)
  /\ (forall V1, m V = ALeave V1 -> (exists u1, m u = ALeave u1 /\ More dI dO V1 u1) \/ Starved V1).

Lemma MonoA_bind : forall {A B} (m : AM A) (f : A -> AM B), MonoA m -> (forall a, MonoA (f a)) ->
  MonoA (abind m f).
Proof.
  intros A B m f Hm Hf dI dO V u M. unfold abind.
  destruct (Hm dI dO V u M) as (R1 & R2 & R3).
  split; [|split].
  - intros b V2 E. destruct (m V) as [a V1 | V1 | rc V1] eqn:Em; try discriminate E.
    destruct (R1 a V1 eq_refl) as (u1 & Eu & M1). rewrite Eu.
    exact (proj1 (Hf a dI dO V1 u1 M1) b V2 E).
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

Lemma MonoA_if : forall {A} (b : bool) (m1 m2 : AM A), MonoA m1 -> MonoA m2 -> MonoA (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.

Lemma MonoA_ret : forall {A} (a : A), MonoA (aret a).
Proof.
  intros A a dI dO V u M. unfold aret. split; [|split].
  - intros a' V1 E. injection E as <- <-. exists u. split; [reflexivity | exact M].
  - intros rc V1 E. discriminate E.
  - intros V1 E. discriminate E.
Qed.

Lemma MonoA_leave : forall {A}, MonoA (@aleave A).
Proof.
  intros A dI dO V u M. unfold aleave. split; [|split].
  - intros a V1 E. discriminate E.
  - intros rc V1 E. discriminate E.
  - intros V1 E. injection E as <-. left. exists u. split; [reflexivity | exact M].
Qed.

Lemma MonoA_return : forall {A} rc, MonoA (@areturn A rc).
Proof.
  intros A rc dI dO V u M. unfold areturn. split; [|split].
  - intros a V1 E. discriminate E.
  - intros rc' V1 E. injection E as <- <-. exists u. split; [reflexivity | exact M].
  - intros V1 E. discriminate E.
Qed.

Lemma MonoA_gs : forall {A} (f : inflate_state -> A), MonoA (gs f).
Proof.
  intros A f dI dO V u M. unfold gs. pose proof (mo_s _ _ _ _ M) as Hs. split; [|split].
  - intros a V1 E. injection E as <- <-. rewrite Hs. exists u. split; [reflexivity | exact M].
  - intros rc V1 E. discriminate E.
  - intros V1 E. discriminate E.
Qed.

(** A state update keeps [More]: only [w_s] changes, the same way on both sides. *)
Lemma more_set_s : forall dI dO V u s', More dI dO V u -> More dI dO (wset_s V s') (wset_s u s').
Proof.
  intros dI dO V u s' M. destruct M. constructor; cbn [w_s w_c w_r wset_s]; try assumption; reflexivity.
Qed.

Lemma MonoA_us : forall f, MonoA (us f).
Proof.
  intros f dI dO V u M. unfold us. pose proof (mo_s _ _ _ _ M) as Hs. split; [|split].
  - intros a V1 E. injection E as <- <-. rewrite Hs. eexists. split; [reflexivity|].
    exact (more_set_s dI dO V u (f (w_s V)) M).
  - intros rc V1 E. discriminate E.
  - intros V1 E. discriminate E.
Qed.

(** Register updates that touch only hold, bits and ret, as functions of those. *)
Definition hb_upd (f : iregs -> iregs) : Prop :=
  (forall r, ir_next (f r) = ir_next r /\ ir_have (f r) = ir_have r /\ ir_put (f r) = ir_put r
             /\ ir_left (f r) = ir_left r /\ ir_in (f r) = ir_in r /\ ir_out (f r) = ir_out r)
  /\ (forall r r', ir_hold r' = ir_hold r -> ir_bits r' = ir_bits r -> ir_ret r' = ir_ret r ->
        ir_hold (f r') = ir_hold (f r) /\ ir_bits (f r') = ir_bits (f r) /\ ir_ret (f r') = ir_ret (f r)).

Lemma MonoA_ur_hb : forall f, hb_upd f -> MonoA (ur f).
Proof.
  intros f (Hp & Hq) dI dO V u M. unfold ur. pose proof M as M'. more_open M'.
  destruct (Hp (w_r V)) as (PV1 & PV2 & PV3 & PV4 & PV5 & PV6).
  destruct (Hp (w_r u)) as (Pu1 & Pu2 & Pu3 & Pu4 & Pu5 & Pu6).
  destruct (Hq (w_r V) (w_r u) Hhd Hbt Hrt) as (Q1 & Q2 & Q3).
  split; [|split].
  - intros a V1 E. injection E as <- <-. eexists. split; [reflexivity|].
    constructor; cbn [w_s w_c w_r wset_r];
      rewrite ?Pu1, ?Pu2, ?Pu3, ?Pu4, ?Pu5, ?Pu6, ?PV1, ?PV2, ?PV3, ?PV4, ?PV5, ?PV6, ?Q1, ?Q2, ?Q3;
      first [assumption | reflexivity].
  - intros rc V1 E. discriminate E.
  - intros V1 E. discriminate E.
Qed.

Lemma hb_dropbits : forall n, hb_upd (fun r => irset_bits (irset_hold r (Z.shiftr (ir_hold r) n)) (wrap32 (ir_bits r - n))).
Proof.
  intros n. split.
  - intros r. cbn. repeat split.
  - intros r r' Hh Hb Hr. cbn [ir_hold ir_bits ir_ret irset_bits irset_hold]. rewrite Hh, Hb, Hr.
    split; [reflexivity | split; reflexivity].
Qed.

Lemma MonoA_DROPBITS : forall n, MonoA (DROPBITS n).
Proof. intros n. unfold DROPBITS. apply MonoA_ur_hb, hb_dropbits. Qed.

Lemma MonoA_INITBITS : MonoA INITBITS.
Proof.
  unfold INITBITS. apply MonoA_ur_hb. split.
  - intros r. cbn. repeat split.
  - intros r r' Hh Hb Hr. cbn [ir_hold ir_bits ir_ret irset_bits irset_hold]. rewrite Hr.
    split; [reflexivity | split; reflexivity].
Qed.

Lemma MonoA_BYTEBITS : MonoA BYTEBITS.
Proof.
  unfold BYTEBITS. apply MonoA_ur_hb. split.
  - intros r. cbn. repeat split.
  - intros r r' Hh Hb Hr. cbv zeta. cbn [ir_hold ir_bits ir_ret irset_bits irset_hold]. rewrite Hh, Hb, Hr.
    split; [reflexivity | split; reflexivity].
Qed.

Lemma MonoA_set_ret : forall v, MonoA (ur (fun r => irset_ret r v)).
Proof.
  intros v. apply MonoA_ur_hb. split.
  - intros r. cbn. repeat split.
  - intros r r' Hh Hb Hr. cbn [ir_hold ir_bits ir_ret irset_ret]. rewrite Hh, Hb.
    split; [reflexivity | split; reflexivity].
Qed.

(** Reads of hold and bits. *)
Lemma MonoA_gr_hb : forall {A} (f : Z -> Z -> A), MonoA (gr (fun r => f (ir_hold r) (ir_bits r))).
Proof.
  intros A f dI dO V u M. unfold gr. pose proof M as M'. more_open M'. split; [|split].
  - intros a V1 E. injection E as <- <-. rewrite Hhd, Hbt. exists u. split; [reflexivity | exact M].
  - intros rc V1 E. discriminate E.
  - intros V1 E. discriminate E.
Qed.

Lemma MonoA_HOLD : MonoA HOLD.
Proof. unfold HOLD. exact (MonoA_gr_hb (fun h _ => h)). Qed.

Lemma MonoA_bits : MonoA (gr ir_bits).
Proof. exact (MonoA_gr_hb (fun _ b => b)). Qed.

Lemma MonoA_BITS : forall n, MonoA (BITS n).
Proof. intros n. unfold BITS. exact (MonoA_gr_hb (fun h _ => BITSv h n)). Qed.

(** icall updates of the fields [More] keeps equal. *)
Lemma MonoA_set_msg : forall m, MonoA (set_msg m).
Proof.
  intros m dI dO V u M. unfold set_msg, uc. pose proof M as M'. more_open M'. split; [|split].
  - intros a V1 E. injection E as <- <-. eexists. split; [reflexivity|].
    constructor; cbn [w_s w_c w_r wset_c icset_msg ic_input ic_outbuf ic_total_in ic_total_out ic_adler ic_data_type
                      ic_msg]; first [assumption | reflexivity].
  - intros rc V1 E. discriminate E.
  - intros V1 E. discriminate E.
Qed.

Lemma MonoA_set_mode : forall m, MonoA (set_mode m).
Proof. intros m. unfold set_mode. apply MonoA_us. Qed.

Lemma MonoA_go_bad : forall m, MonoA (go_bad m).
Proof. intros m. unfold go_bad. apply MonoA_bind; [apply MonoA_set_msg | intros _; apply MonoA_set_mode]. Qed.

Lemma MonoA_set_adler_check : forall v, MonoA (set_adler_check v).
Proof.
  intros v. unfold set_adler_check. apply MonoA_bind; [apply MonoA_us|]. intros _.
  intros dI dO V u M. unfold uc. pose proof M as M'. more_open M'. split; [|split].
  - intros a V1 E. injection E as <- <-. eexists. split; [reflexivity|].
    constructor; cbn [w_s w_c w_r wset_c icset_adler ic_input ic_outbuf ic_total_in ic_total_out ic_adler ic_data_type
                      ic_msg]; first [assumption | reflexivity].
  - intros rc V1 E. discriminate E.
  - intros V1 E. discriminate E.
Qed.

(** ** PULLBYTE, NEEDBITS, DECODE *)

Lemma MonoA_PULLBYTE : MonoA PULLBYTE.
Proof.
  intros dI dO V u M. destruct (pull_more dI dO V u M) as (P1 & P2 & P3). split; [|split].
  - intros [] V1 E. exact (P1 V1 E).
  - intros rc V1 E. exfalso. exact (P3 rc V1 E).
  - intros V1 E. right. destruct (P2 V1 E) as (-> & H). left. exact H.
Qed.

Lemma MonoA_NEEDBITS_k : forall k n, MonoA (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply MonoA_ret|].
  apply MonoA_bind; [apply MonoA_bits|]. intros bits. apply MonoA_if; [|apply MonoA_ret].
  apply MonoA_bind; [apply MonoA_PULLBYTE | intros _; apply IH].
Qed.

Lemma MonoA_NEEDBITS : forall n, MonoA (NEEDBITS n).
Proof. intros n. apply MonoA_NEEDBITS_k. Qed.

Lemma MonoA_DECODE_k : forall k p index need, MonoA (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k].
  - apply MonoA_bind; [apply MonoA_HOLD | intros hold; apply MonoA_gs].
  - apply MonoA_bind; [apply MonoA_HOLD|]. intros hold.
    apply MonoA_bind; [apply MonoA_bits|]. intros bits.
    apply MonoA_bind; [apply MonoA_gs|]. intros here.
    apply MonoA_if; [apply MonoA_ret|].
    apply MonoA_bind; [apply MonoA_PULLBYTE | intros _; apply IH].
Qed.

Lemma MonoA_DECODE1 : forall p nbits, MonoA (DECODE1 p nbits).
Proof. intros p nbits. apply MonoA_DECODE_k. Qed.

Lemma MonoA_DECODE2 : forall p last, MonoA (DECODE2 p last).
Proof. intros p last. apply MonoA_DECODE_k. Qed.
