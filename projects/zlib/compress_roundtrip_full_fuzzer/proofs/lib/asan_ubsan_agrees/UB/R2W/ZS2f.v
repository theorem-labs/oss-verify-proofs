(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2f — what a call answers, read off its leave state (pc-inflate,           ; Z1's S2, piece 4)

    - [inf_leave_fields]: when the exit does not end in MEM, the call reports the leave state's bytes consumed
      ([ir_next]), its output bytes (the buffer below [ir_put]) and its return code ([ir_ret], or Z_BUF_ERROR for a
      call that did nothing), and keeps the mode.
    - [inflate_p_unf]: inflate_p is the loop from [call_start], then the exit. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Import ListNotations.
Local Open Scope Z_scope.

Lemma uw_core_mode : forall s src e c, is_mode (uw_core s src e c) = is_mode s.
Proof.
  intros s src e c. unfold uw_core. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma uw_fresh_mode : forall s b g, is_mode (uw_fresh s b g) = is_mode s.
Proof. intros s b g. reflexivity. Qed.

Lemma leave_tail_fields : forall fl s c r s1 zr, leave_tail fl s c r = (s1, zr) ->
  zr_consumed zr = ic_next_in c /\ zr_output zr = arr_slice (ic_outbuf c) 0 (ic_next_out c)
  /\ (zr_rc zr = ir_ret r \/ (zr_rc zr = Z_BUF_ERROR /\ ir_ret r = Z_OK)) /\ is_mode s1 = is_mode s.
Proof.
  intros fl s c r s1 zr H. unfold leave_tail in H. cbv zeta in H.
  destruct (negb (Z.land (is_wrap _) 4 =? 0) && negb ((ir_out r - ic_avail_out c) =? 0)) eqn:K;
    injection H as <- <-; cbn [zr_consumed zr_output zr_rc zret_of_icall];
    (split; [reflexivity|]); (split; [reflexivity|]);
    (split; [| reflexivity]);
    match goal with |- context [if ?b then _ else _] => destruct b eqn:Hb end;
    try (right; split; [reflexivity|]; apply andb_prop in Hb; destruct Hb as [_ Hb]; apply Z.eqb_eq; exact Hb);
    left; reflexivity.
Qed.

Lemma inf_leave_fields : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) ->
  is_mode s1 <> MEM -> is_mode (w_s w) <> MEM ->
  zr_consumed zr = ir_next (w_r w) /\ zr_output zr = arr_slice (ic_outbuf (w_c w)) 0 (ir_put (w_r w))
  /\ (zr_rc zr = ir_ret (w_r w) \/ (zr_rc zr = Z_BUF_ERROR /\ ir_ret (w_r w) = Z_OK)) /\ is_mode s1 = is_mode (w_s w).
Proof.
  intros ans fl w s1 zr asked H Hm1 Hm. unfold inf_leave_p in H. cbv zeta in H.
  destruct (leave_need fl _ _ _).
  - destruct (is_window_blk _) as [b|].
    + injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (A1 & A2 & A3 & A4).
      rewrite uw_core_mode in A4. exact (conj A1 (conj A2 (conj A3 A4))).
    + destruct ans as [[b g]|].
      * injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (A1 & A2 & A3 & A4).
        rewrite uw_core_mode, uw_fresh_mode in A4. exact (conj A1 (conj A2 (conj A3 A4))).
      * injection H as <- _ _. exfalso. apply Hm1. reflexivity.
  - injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (A1 & A2 & A3 & A4).
    exact (conj A1 (conj A2 (conj A3 A4))).
Qed.

(** The exit ends in MEM only when no window is there and none was given. *)
Lemma inf_leave_mem : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) ->
  is_mode (w_s w) <> MEM -> (is_window_blk (w_s w) <> None \/ ans <> None) -> is_mode s1 <> MEM.
Proof.
  intros ans fl w s1 zr asked H Hm Hw. unfold inf_leave_p in H. cbv zeta in H.
  destruct (leave_need fl _ _ _).
  - destruct (is_window_blk _) as [b|] eqn:Wb.
    + injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & _ & A4).
      rewrite A4, uw_core_mode. exact Hm.
    + destruct ans as [[b g]|].
      * injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & _ & A4).
        rewrite A4, uw_core_mode, uw_fresh_mode. exact Hm.
      * exfalso. destruct Hw as [Hw | Hw]; apply Hw; [rewrite <- Wb; reflexivity | reflexivity].
  - injection H as H _. destruct (leave_tail_fields _ _ _ _ _ _ H) as (_ & _ & _ & A4). rewrite A4. exact Hm.
Qed.

Lemma inflate_p_unf : forall iv ans s zc fl, inflateStateCheck s = false ->
  inflate_p iv ans s zc fl =
    let '(stop, w) := inf_loop iv fl (call_start s zc) in
    match stop with
    | SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None)
    | SLeave => inf_leave_p ans fl w
    end.
Proof. intros iv ans s zc fl H. unfold inflate_p. rewrite H. reflexivity. Qed.
