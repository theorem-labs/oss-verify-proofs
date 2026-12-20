(*        2026-11-12 (minigzip at zlib 1.4, road (b')): loop_ok and loop_ret take one more premise on RT's start
   state, [gate_ok q] (IGate: bits < 8, or fewer than 48 input bits, or left < 258), and carry it trip by trip
   (IStep.trip_ok's step_okg).  It holds at the start of a call from the fresh state (bits = 0), which is where
   R2/ZB3Top applies them.  RT's side is still 1.3.1's inf_loop.  Edits marked [14]. *)
(** * Bridge.Infl.ILoop — pair I3 of           the [for (;;)] of [inflate], in lockstep.

    If RT's loop leaves with [Z_STREAM_END] after [k] trips, S5's loop run with any fuel of
    at least [k] leaves too, in a state related to RT's by [ifin].  A trip into BAD cannot
    be on the way: BAD's own trip leaves with [Z_DATA_ERROR].  S5's actual fuel is
    reconciled with [k] by [IFuelInfl.fuel_inf_loop] (group R) in [ITop]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateState InflateArms.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base ZBitsIn Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM Require Import IRelArr IRelInfl IFuelInfl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM.Infl Require Import IInv IStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM.Infl Require Import IGate IGateOk.   (* [14] *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition is_bad (q : RI.InfSt) : bool :=
  match RI.q_mode q with RI.M_BAD => true | _ => false end.

Lemma bad_leaves : forall k c q r,
  is_bad q = true -> RI.inf_loop k c q = Some r ->
  exists q', r = RI.InfLeave q' /\ RI.q_ret q' = RI.Z_DATA_ERROR.
Proof.
  intros [|k] c q r Hb Hl; [discriminate Hl|].
  rewrite RI.inf_loop_S in Hl. unfold RI.inf_step in Hl. unfold is_bad in Hb.
  destruct (RI.q_mode q); try discriminate Hb.
  unfold RI.inf_BAD in Hl. injection Hl as <-. eexists. split; [reflexivity|]. reflexivity.
Qed.

Theorem loop_ok : forall k c q w qf,
  ctx_rel FL c -> inv w q -> gate_ok q ->   (* [14] *)
  RI.inf_loop k c q = Some (RI.InfLeave qf) -> RI.q_ret qf = RBa.Z_STREAM_END ->
  forall n, Z.of_nat k <= n ->
  exists wf, inf_loop_n IS.ivar_ref FL n w = (IA.SLeave, wf) /\ ifin wf qf.
Proof.
  induction k as [|k IH]; intros c q w qf Hc Hi Hg Hl Hret n Hn; [discriminate Hl|].
  pose proof (trip_ok c w q Hc Hi Hg) as [T Tg].   (* [14] the trip, and gate_ok for its result *)
  rewrite RI.inf_loop_S in Hl.
  unfold inf_loop_n. rewrite iterZ_step by lia.
  destruct (RI.inf_step c q) as [q'|q'|q' rc|m|] eqn:Es; cbn [step_ok] in T.
  - destruct (is_bad q') eqn:Eb.
    + destruct (bad_leaves k c q' _ Eb Hl) as (q'' & Eq & Hr). injection Eq as <-.
      rewrite Hret in Hr. discriminate Hr.
    + assert (Hnb : RI.q_mode q' <> RI.M_BAD) by (unfold is_bad in Eb; intros E; rewrite E in Eb; discriminate Eb).
      destruct (T Hnb) as (w' & Ew & Hi').
      rewrite Ew.
      destruct (IH c q' w' qf Hc Hi' (Tg Hnb) Hl Hret (n - 1) ltac:(lia)) as (wf & Ef & Hf).   (* [14] *)
      exists wf. split; [exact Ef | exact Hf].
  - injection Hl as <-. destruct (T Hret) as (w' & Ew & Hf).
    rewrite Ew. exists w'. split; [reflexivity | exact Hf].
  - discriminate Hl.
  - discriminate Hl.
  - discriminate Hl.
Qed.

(** A run from a related state never returns [Z_STREAM_END] past the epilogue. *)
Theorem loop_ret : forall k c q w q' rc,
  ctx_rel FL c -> inv w q -> gate_ok q ->   (* [14] *)
  RI.inf_loop k c q = Some (RI.InfRet q' rc) -> rc <> RBa.Z_STREAM_END.
Proof.
  induction k as [|k IH]; intros c q w q' rc Hc Hi Hg Hl; [discriminate Hl|].
  pose proof (trip_ok c w q Hc Hi Hg) as [T Tg].   (* [14] *)
  rewrite RI.inf_loop_S in Hl.
  destruct (RI.inf_step c q) as [q1|q1|q1 rc1|m|] eqn:Es; cbn [step_ok] in T.
  - destruct (is_bad q1) eqn:Eb.
    + destruct (bad_leaves k c q1 _ Eb Hl) as (q'' & Eq & _). discriminate Eq.
    + assert (Hnb : RI.q_mode q1 <> RI.M_BAD) by (unfold is_bad in Eb; intros E; rewrite E in Eb; discriminate Eb).
      destruct (T Hnb) as (w' & _ & Hi').
      exact (IH c q1 w' q' rc Hc Hi' (Tg Hnb) Hl).   (* [14] *)
  - discriminate Hl.
  - injection Hl as <- <-. exact T.
  - discriminate Hl.
  - discriminate Hl.
Qed.
