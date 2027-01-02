(** * BridgeM.Infl.IGateOk — one trip's obligation, with the gate invariant (      , 2026-11-12)

    At zlib 1.4 the zmodel's LEN takes [inflate_fast] only with [bits < 8]; RT's 1.3.1 LEN has no such test.  The
    two stay lock-step on states with [IGate.gate_ok], so the trips that reach LEN by fallthrough (TABLE, LENLENS,
    CODELENS, LEN_) and the dispatch are stated with [step_okg]: [IInv.step_ok], and RT's result keeps [gate_ok]
    ([IGate.gate_res]).  Also here: what [icore] gives the RT lemmas of IGate (nonnegative widths in the codes array,
    nonnegative [have] / [left]), and the bridge form of [IGate.codelens_dist_irrel].

    No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateState InflateArms.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base ZBitsIn Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM Require Import IRelArr IRelInfl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM.Infl Require Import IInv IBits IArmLitKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.BridgeM.Infl Require Import IGate.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition step_okg (sr : IS.ares unit) (rr : RI.InfStep) : Prop := step_ok sr rr /\ gate_res rr.

Lemma step_okg_bad : forall sr q', RI.q_mode q' = RI.M_BAD -> step_okg sr (RI.InfCont q').
Proof.
  intros sr q' H. split; [apply step_ok_bad; exact H|].
  cbn [gate_res]. intros Hn. exfalso. exact (Hn H).
Qed.

Lemma step_okg_leave : forall sr q', RI.q_ret q' = RBa.Z_OK -> step_okg sr (RI.InfLeave q').
Proof. intros sr q' H. split; [apply step_ok_leave_ok; exact H | exact I]. Qed.

Lemma step_okg_fuel : forall sr, step_okg sr RI.InfFuel.
Proof. intros sr. split; exact I. Qed.

(** RT's codes array holds packed-code-ranged entries ([icore]), so every width is nonnegative. *)
Lemma icore_wid : forall w q, icore w q ->
  forall i, 0 <= RBa.c_bits (RI.t_codes (RI.s_tab (RI.q_st q)) i).
Proof.
  intros w q H i. unfold icore in H. cbv zeta in H.
  repeat match type of H with _ /\ (_ /\ (_ /\ _)) => apply proj2 in H end.
  destruct (proj1 H i) as (_ & Hb & _). lia.
Qed.

Lemma icore_pos : forall w q, icore w q ->
  0 <= RB.br_have (RI.q_br q) /\ 0 <= RI.o_left (RI.q_ob q).
Proof.
  intros w q H.
  pose proof (icore_brel w q H) as (_ & _ & _ & Eh & _ & Hh0 & _).
  pose proof (icore_regs w q H) as (_ & El & _ & _ & _ & Hl0 & _).
  split; [rewrite <- Eh; exact Hh0 | rewrite <- El; exact Hl0].
Qed.

(** zlib 1.4's LENLENS stores distcode with lencode; RT 1.3.1's does not.  A CODELENS trip proved against RT's state
    with distcode replaced is a CODELENS trip against RT's own state ([IGate.codelens_dist_irrel]: the results differ
    only where they are BAD or a leave with [q_ret] untouched, and [step_okg] asks nothing there). *)
Lemma step_okg_codelens_dist : forall sr c q d,
  RI.q_ret q = RBa.Z_OK ->
  step_okg sr (RI.inf_CODELENS c (RI.qset_st q (RI.set_distcode (RI.q_st q) d))) ->
  step_okg sr (RI.inf_CODELENS c q).
Proof.
  intros sr c q d Hret [H Hg].
  destruct (codelens_dist_irrel c q d)
    as [E | [(a & b & Ea & Eb & Ma & Mb) | (a & b & Ea & Eb & Ra & Rb)]].
  - rewrite <- E. split; assumption.
  - rewrite Eb. apply step_okg_bad. exact Mb.
  - rewrite Eb. apply step_okg_leave. rewrite Rb. exact Hret.
Qed.
