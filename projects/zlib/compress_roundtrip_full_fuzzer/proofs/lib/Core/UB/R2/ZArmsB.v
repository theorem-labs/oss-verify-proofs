(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsB — COPY (the stored block's copy) with more input and room (pc-inflate,           ; Z1's S2)

    COPY copies [min (left, have, length)] bytes from the input to the output per trip.
    - [copy_res w c]: the state after one COPY trip of [c] bytes; [arm_COPY_run] says when a trip is that.
    - [copy_res_add]: [c1] bytes then [c2] bytes is [c1 + c2] bytes (the same sets, in the same order).
    - [more_copy_res]: [More] survives a copy of the same size on both sides.
    - [MonoC_COPY]: the chunk-relaxed property, for any [dsp] that runs COPY at mode COPY. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMono.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsA.
Import ListNotations.
Local Open Scope Z_scope.

Definition copy_res (w : iw) (c : Z) : iw :=
  let r := w_r w in
  mkW (iset_length (w_s w) (wrap32 (is_length (w_s w) - c)))
      (icset_outbuf (w_c w) (arr_blit (ic_outbuf (w_c w)) (ir_put r) (ic_input (w_c w)) (ir_next r) c))
      (irset_put (irset_left (irset_next (irset_have r ((ir_have r - c))) (ir_next r + c))
                             ((ir_left r - c))) (ir_put r + c)).

Definition copy_amt (w : iw) : Z :=
  let c := is_length (w_s w) in
  let c := if ir_have (w_r w) <? c then ir_have (w_r w) else c in
  if ir_left (w_r w) <? c then ir_left (w_r w) else c.

Lemma copy_amt_min : forall w, copy_amt w = Z.min (ir_left (w_r w)) (Z.min (ir_have (w_r w)) (is_length (w_s w))).
Proof.
  intros w. unfold copy_amt. cbv zeta.
  destruct (Z.ltb_spec (ir_have (w_r w)) (is_length (w_s w)));
    match goal with |- context [Z.ltb (ir_left (w_r w)) ?x] => destruct (Z.ltb_spec (ir_left (w_r w)) x) end; lia.
Qed.

Lemma arm_COPY_run : forall w, is_length (w_s w) <> 0 -> copy_amt w <> 0 -> arm_COPY w = ARun tt (copy_res w (copy_amt w)).
Proof.
  intros w H0 H1. unfold arm_COPY, copy_amt in *. cbv [abind gs gr uc ur us aret aleave] in *. cbv zeta in *.
  destruct (Z.eqb_spec (is_length (w_s w)) 0) as [E|E]; [contradiction|]. cbn [negb].
  match goal with |- context [if ?c =? 0 then _ else _] => destruct (Z.eqb_spec c 0) as [E2|E2]; [contradiction|] end.
  reflexivity.
Qed.

Lemma arm_COPY_leave : forall w, is_length (w_s w) <> 0 -> copy_amt w = 0 -> arm_COPY w = ALeave w.
Proof.
  intros w H0 H1. unfold arm_COPY, copy_amt in *. cbv [abind gs gr uc ur us aret aleave] in *. cbv zeta in *.
  destruct (Z.eqb_spec (is_length (w_s w)) 0) as [E|E]; [contradiction|]. cbn [negb].
  rewrite H1. reflexivity.
Qed.

Lemma arm_COPY_done : forall w, is_length (w_s w) = 0 -> arm_COPY w = ARun tt (wset_s w (iset_mode (w_s w) TYPE)).
Proof. intros w H. unfold arm_COPY. cbv [abind gs gr uc ur us aret aleave set_mode]. rewrite H. reflexivity. Qed.

Lemma arr_blit_nat_add : forall {A} n1 n2 (dst : parr A) d src s,
  arr_blit_nat (arr_blit_nat dst d src s n1) (d + Z.of_nat n1) src (s + Z.of_nat n1) n2
  = arr_blit_nat dst d src s (n1 + n2).
Proof.
  induction n1 as [|n1 IH]; intros n2 dst d src s.
  - cbn [arr_blit_nat Nat.add Z.of_nat]. rewrite !Z.add_0_r. reflexivity.
  - cbn [arr_blit_nat Nat.add]. rewrite <- IH. f_equal; lia.
Qed.

Lemma copy_res_add : forall w c1 c2, 0 <= c1 -> 0 <= c2 ->
  c1 + c2 <= ir_have (w_r w) -> c1 + c2 <= ir_left (w_r w) -> c1 + c2 <= is_length (w_s w) ->
  is_length (w_s w) < 2 ^ 32 ->
  copy_res (copy_res w c1) c2 = copy_res w (c1 + c2).
Proof.
  intros w c1 c2 H1 H2 Hh Hl Hn Hn32. destruct w as [s c r].
  cbn [w_s w_c w_r] in *.
  destruct c as [cin cnin cain cob cnout caout ctin ctout cadl cdt cmsg].
  destruct r as [rnx rhv rpt rlf rhd rbt rin rout rret].
  cbn in *.
  unfold copy_res. cbn.
  rewrite ?wrap32_id by lia.
  assert (Eb : arr_blit (arr_blit cob rpt cin rnx c1) (rpt + c1) cin (rnx + c1) c2
               = arr_blit cob rpt cin rnx (c1 + c2)).
  { unfold arr_blit. replace (Z.to_nat (c1 + c2)) with (Z.to_nat c1 + Z.to_nat c2)%nat by lia.
    rewrite <- arr_blit_nat_add. f_equal; lia. }
  rewrite Eb.
  (*           name the five sums directly; unfolding the record setters cost about 25 s here and 70 s and
     12 GiB at Qed. *)
  replace (is_length s - c1 - c2) with (is_length s - (c1 + c2)) by lia;
  replace (rhv - c1 - c2) with (rhv - (c1 + c2)) by lia;
  replace (rnx + c1 + c2) with (rnx + (c1 + c2)) by lia;
  replace (rlf - c1 - c2) with (rlf - (c1 + c2)) by lia;
  replace (rpt + c1 + c2) with (rpt + (c1 + c2)) by lia.
  reflexivity.
Qed.
