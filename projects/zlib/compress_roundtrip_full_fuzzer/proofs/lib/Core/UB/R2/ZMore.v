(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZMore — "the same state with more input and more room" (pc-inflate,           ; Z1's S2)

    [More dI dO V u]: [u] is [V] with [dI] more bytes of input after the cursor and [dO] more bytes of room, the same
    inflate_state, the same registers otherwise, the same input bytes up to [V]'s end, the same output bytes written.
    The primitive lemmas:
    - [pull_more]: a pull that succeeds on [V] succeeds on [u] the same way; one that leaves on [V] left with no
      input ([ir_have = 0]) and changed nothing. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
Import ListNotations.
Local Open Scope Z_scope.

Record More (dI dO : Z) (V u : iw) : Prop := mkMore {
  mo_s : w_s u = w_s V;
  mo_next : ir_next (w_r u) = ir_next (w_r V);
  mo_have : ir_have (w_r u) = ir_have (w_r V) + dI;
  mo_put : ir_put (w_r u) = ir_put (w_r V);
  mo_left : ir_left (w_r u) = ir_left (w_r V) + dO;
  mo_hold : ir_hold (w_r u) = ir_hold (w_r V);
  mo_bits : ir_bits (w_r u) = ir_bits (w_r V);
  mo_in : ir_in (w_r u) = ir_in (w_r V) + dI;
  mo_out : ir_out (w_r u) = ir_out (w_r V) + dO;
  mo_ret : ir_ret (w_r u) = ir_ret (w_r V);
  mo_input : forall i, 0 <= i < ir_next (w_r V) + ir_have (w_r V) ->
               arr_get (ic_input (w_c u)) i = arr_get (ic_input (w_c V)) i;
  mo_outbuf : forall i, arr_get (ic_outbuf (w_c u)) i = arr_get (ic_outbuf (w_c V)) i;
  mo_tin : ic_total_in (w_c u) = ic_total_in (w_c V);
  mo_tout : ic_total_out (w_c u) = ic_total_out (w_c V);
  mo_adler : ic_adler (w_c u) = ic_adler (w_c V);
  mo_dt : ic_data_type (w_c u) = ic_data_type (w_c V);
  mo_msg : ic_msg (w_c u) = ic_msg (w_c V);
  mo_dI : 0 <= dI;
  mo_dO : 0 <= dO;
  mo_haveV : 0 <= ir_have (w_r V);
  mo_leftV : 0 <= ir_left (w_r V);
  mo_nextV : 0 <= ir_next (w_r V);
  mo_putV : 0 <= ir_put (w_r V);
  mo_roomV : ir_put (w_r V) + ir_left (w_r V) <= arr_len (ic_outbuf (w_c V));
  mo_roomu : ir_put (w_r u) + ir_left (w_r u) <= arr_len (ic_outbuf (w_c u))
}.

(** The big run's state that matches a small-run state [V], built on the big run's icall [ub] (its arrays and the
    copies LOAD made), with [V]'s other icall fields. *)
Definition partner (dI dO : Z) (ub V : iw) : iw :=
  let c := w_c ub in let cv := w_c V in let r := w_r V in
  mkW (w_s V)
      (mkIC (ic_input c) (ic_next_in c) (ic_avail_in c) (ic_outbuf c) (ic_next_out c) (ic_avail_out c)
            (ic_total_in cv) (ic_total_out cv) (ic_adler cv) (ic_data_type cv) (ic_msg cv))
      (mkIR (ir_next r) (ir_have r + dI) (ir_put r) (ir_left r + dO) (ir_hold r) (ir_bits r)
            (ir_in r + dI) (ir_out r + dO) (ir_ret r)).

(** Open a [More] into its parts, with [u]'s registers rewritten to [V]'s. *)
Ltac more_open M :=
  let Hs := fresh "Hs" in let Hnx := fresh "Hnx" in let Hhv := fresh "Hhv" in let Hpt := fresh "Hpt" in
  let Hlf := fresh "Hlf" in let Hhd := fresh "Hhd" in let Hbt := fresh "Hbt" in let Hin := fresh "Hin" in
  let Hou := fresh "Hou" in let Hrt := fresh "Hrt" in let Hip := fresh "Hip" in let Hob := fresh "Hob" in
  let Hti := fresh "Hti" in let Hto := fresh "Hto" in let Had := fresh "Had" in let Hdt := fresh "Hdt" in
  let Hms := fresh "Hms" in let HdI := fresh "HdI" in let HdO := fresh "HdO" in let HhV := fresh "HhV" in
  let HlV := fresh "HlV" in let HnV := fresh "HnV" in
  let HpV := fresh "HpV" in let HrV := fresh "HrV" in let Hru := fresh "Hru" in
  destruct M as [Hs Hnx Hhv Hpt Hlf Hhd Hbt Hin Hou Hrt Hip Hob Hti Hto Had Hdt Hms HdI HdO HhV HlV HnV HpV
                 HrV Hru].

(** ** PULLBYTE *)

Definition pull_regs (b : Z) (r : iregs) : iregs :=
  mkIR (ir_next r + 1) ((ir_have r - 1)) (ir_put r) (ir_left r)
       (wrap64 (ir_hold r + shl64 b (ir_bits r))) (wrap32 (ir_bits r + 8)) (ir_in r) (ir_out r) (ir_ret r).

Lemma pull_eq : forall w, ir_have (w_r w) <> 0 ->
  PULLBYTE w = ARun tt (wset_r w (pull_regs (arr_get (ic_input (w_c w)) (ir_next (w_r w))) (w_r w))).
Proof.
  intros w H. unfold PULLBYTE. destruct (Z.eqb_spec (ir_have (w_r w)) 0) as [E|E]; [contradiction|]. reflexivity.
Qed.

Lemma pull_leave : forall w, ir_have (w_r w) = 0 -> PULLBYTE w = ALeave w.
Proof. intros w H. unfold PULLBYTE. rewrite H. reflexivity. Qed.

Lemma pull_more : forall dI dO V u, More dI dO V u ->
  (forall V1, PULLBYTE V = ARun tt V1 -> exists u1, PULLBYTE u = ARun tt u1 /\ More dI dO V1 u1)
  /\ (forall V1, PULLBYTE V = ALeave V1 -> V1 = V /\ ir_have (w_r V) = 0)
  /\ (forall rc V1, PULLBYTE V <> ARet rc V1).
Proof.
  intros dI dO V u M.
  split; [|split].
  - intros V1 E. pose proof M as M'. more_open M'.
    destruct (Z.eqb_spec (ir_have (w_r V)) 0) as [H0|H0].
    { rewrite (pull_leave V H0) in E. discriminate E. }
    rewrite (pull_eq V H0) in E. injection E as <-.
    assert (H1 : ir_have (w_r u) <> 0) by lia.
    rewrite (pull_eq u H1). eexists. split; [reflexivity|].
    rewrite Hnx, (Hip (ir_next (w_r V))) by lia.
    unfold pull_regs.
    constructor; cbn [w_s w_c w_r wset_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
      first [ assumption
            | rewrite ?Hhd, ?Hbt; reflexivity
            | (rewrite ?Hhv, ?Hlf, ?Hin, ?Hou, ?Hpt, ?Hrt; rewrite ?wrap32_id by lia; lia)
            | (intros i Hi; apply Hip; rewrite ?wrap32_id in Hi by lia; lia)
            | apply wrap32_range ].
  - intros V1 E. destruct (Z.eqb_spec (ir_have (w_r V)) 0) as [H0|H0].
    + rewrite (pull_leave V H0) in E. injection E as <-. split; [reflexivity | exact H0].
    + rewrite (pull_eq V H0) in E. discriminate E.
  - intros rc V1 E. unfold PULLBYTE in E. destruct (_ =? 0); discriminate E.
Qed.
