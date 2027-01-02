(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of             (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.Z5Loop — one call's loops in the two machines end alike (pc-inflate,           ; Z1's 5c)

    [loops_rel]: from two pinv states equal outside their mode's dead fields, the ref machine's inf_loop and the slow
    machine's stop the same way (both leave, or both return the same code), at [DDm]-related states.
    - Each loop ends within its fuel by        's variant-free dispatch_ok (UB.R2W.ZS2a.loop_answers), so no fast-trip
      progress is needed.
    - The ref run is matched by slow trips (UB.R2.Z5Sim.sim_run, with Z5Pre's fast premises); its last trip by the slow
      trip from the matched state (sim_leave / sim_ret); that slow end is the slow loop's end (UB.R2W.ZS2a.end_unique). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateGarb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZTrack.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2W.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Dead.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Dead2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Dead3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Split.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Sim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Pre.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section Loop.
  Variables (NIr NOr WNr TOTr NIs NOs WNs TOTs : Z).
  Hypothesis NIr32 : 0 <= NIr < rt_bud.
  Hypothesis NOr32 : 0 <= NOr < 2 ^ 64.
  Hypothesis NIs32 : 0 <= NIs < rt_bud.
  Hypothesis NOs32 : 0 <= NOs < 2 ^ 64.
  Hypothesis WNr15 : WNr <= 32768.

  Lemma pinv_step_ref : forall r r', pinv NIr NOr WNr TOTr r -> dispatch ivar_ref Z_NO_FLUSH r = ARun tt r' ->
    pinv NIr NOr WNr TOTr r'.
  Proof.
    intros r r' P E. destruct (dispatch_ok ivar_ref Z_NO_FLUSH NIr NOr WNr TOTr NIr32 NOr32 r P) as (_ & A).
    rewrite E in A. exact (proj1 A).
  Qed.

  Theorem loops_rel : forall wr ws, pinv NIr NOr WNr TOTr wr -> pinv NIs NOs WNs TOTs ws -> DDm wr ws ->
    (exists yr ys vr vs, inf_loop ivar_ref Z_NO_FLUSH wr = (SLeave, yr) /\ inf_loop ivar_slow Z_NO_FLUSH ws = (SLeave, ys)
       /\ DDm yr ys
       /\ Steps ivar_ref Z_NO_FLUSH wr vr /\ dispatch ivar_ref Z_NO_FLUSH vr = ALeave yr
       /\ Steps ivar_slow Z_NO_FLUSH ws vs /\ dispatch ivar_slow Z_NO_FLUSH vs = ALeave ys)
    \/ (exists rc yr ys, inf_loop ivar_ref Z_NO_FLUSH wr = (SRet rc, yr)
          /\ inf_loop ivar_slow Z_NO_FLUSH ws = (SRet rc, ys) /\ DDm yr ys).
  Proof.
    intros wr ws Pr Ps D.
    destruct (loop_answers ivar_ref Z_NO_FLUSH NIr NOr WNr TOTr NIr32 NOr32 wr Pr) as (n & ym & SN & _ & Hend).
    destruct (loop_answers ivar_slow Z_NO_FLUSH NIs NOs WNs TOTs NIs32 NOs32 ws Ps) as (m & zm & SNs & _ & Hends).
    destruct (sim_run (pinv NIr NOr WNr TOTr) (H_FAST_of_pinv NIr NOr WNr TOTr NIr32 NOr32 WNr15) pinv_step_ref
                wr ym (StepsN_Steps _ _ _ _ _ SN) Pr ws (Rd_of_DDm _ _ D)) as (v & Sv & Rv & _).
    assert (Ezm : forall a, dispatch ivar_slow Z_NO_FLUSH v = a -> (forall u, a <> ARun tt u) -> zm = v).
    { intros a Ea Ha. apply (end_unique ivar_slow Z_NO_FLUSH m ws zm v SNs); [| exact Sv |].
      - intros x Ex. destruct Hends as [(yf & Ed & _) | (rc & yf & Ed & _)]; rewrite Ed in Ex; discriminate.
      - intros x Ex. rewrite Ea in Ex. exact (Ha x Ex). }
    destruct Hend as [(yf & Ed & El) | (rc & yf & Ed & El)].
    - destruct (sim_leave _ _ _ Rv Ed) as (y' & Ev & Dy).
      pose proof (Ezm _ Ev ltac:(intros u; discriminate)) as ->.
      destruct Hends as [(yf' & Ed' & El') | (rc' & yf' & Ed' & El')]; rewrite Ev in Ed'; [| discriminate Ed'].
      injection Ed' as <-. left. exists yf, y', ym, v. split; [exact El|]. split; [exact El'|]. split; [exact Dy|].
      split; [exact (StepsN_Steps _ _ _ _ _ SN)|]. split; [exact Ed|]. split; [exact Sv | exact Ev].
    - destruct (sim_ret _ _ _ _ Rv Ed) as (y' & Ev & Dy).
      pose proof (Ezm _ Ev ltac:(intros u; discriminate)) as ->.
      destruct Hends as [(yf' & Ed' & El') | (rc' & yf' & Ed' & El')]; rewrite Ev in Ed'; [discriminate Ed'|].
      injection Ed' as <- <-. right. exists rc, yf, y'. split; [exact El|]. split; [exact El' | exact Dy].
  Qed.
End Loop.

End RtBudS.
