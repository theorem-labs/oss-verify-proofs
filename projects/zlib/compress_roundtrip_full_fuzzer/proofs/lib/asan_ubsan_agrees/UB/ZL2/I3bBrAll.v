(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(** * ZL2.I3bBrAll — every state the zmodel ref reaches is paired with a state RT reaches (pc-inflate,           ;
             I3b link 2). NEW.

    BridgeW/Infl/UB.BridgeW.Infl.ILoop.loop_ok pairs the two loops' ends. [loop_all] pairs every state on the way: when RT's loop
    leaves with Z_STREAM_END, every state the zmodel ref reaches from an [inv]-related start is [inv]-related to a
    state RT's loop reaches ([inf_iter]). The proof is loop_ok's, over BridgeW/Infl/UB.BridgeW.Infl.IStep.trip_ok.
    [inv_offset]: [inv] equates the offsets (BridgeM/IRelInfl.cur_rel). So RT's offset bound at its reached states
    bounds the zmodel ref's ([ref_off_all]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateArms.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeM.IFuelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeM.IRelInfl14.   (* [14] *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.IStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.BridgeW.Infl.ILoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma inv_offset : forall w q, inv w q -> IS.is_offset (IS.w_s w) = RI.u_offset (RI.s_cur (RI.q_st q)).
Proof. intros w q [[Hrel _] _]. exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj1 Hrel)))))). Qed.

Theorem loop_all : forall k c q w qf,
  ctx_rel FL c -> inv w q ->
  RI14.inf_loop14 k c q = Some (RI.InfLeave qf) -> RI.q_ret qf = RBa.Z_STREAM_END ->
  forall n r, UB.R2W.ZTrack.StepsN IS.ivar_ref FL n w r -> exists j q', RI14.inf_iter14 j c q = Some q' /\ inv r q'.
Proof.
  induction k as [|k IH]; intros c q w qf Hc Hi Hl Hret n r Sn; [discriminate Hl|].
  destruct n as [|n].
  { inversion Sn; subst. exists O, q. split; [reflexivity | exact Hi]. }
  inversion Sn as [| n' w0 u r0 Ed Su H1 H2 H3]; subst.
  pose proof (trip_ok c w q Hc Hi) as T.
  rewrite RI14.inf_loop14_S in Hl.
  destruct (RI14.inf_step14 c q) as [q1|q1|q1 rc|m|] eqn:Es; cbn [step_ok] in T.
  - destruct (is_bad q1) eqn:Eb.
    + destruct (bad_leaves k c q1 _ Eb Hl) as (q'' & Eq & Hr). injection Eq as <-.
      rewrite Hret in Hr. discriminate Hr.
    + assert (Hnb : RI.q_mode q1 <> RI.M_BAD) by (unfold is_bad in Eb; intros E; rewrite E in Eb; discriminate Eb).
      destruct (T Hnb) as (w' & Ew & Hi').
      rewrite Ed in Ew. injection Ew as <-.
      destruct (IH c q1 u qf Hc Hi' Hl Hret n r Su) as (j & q' & Ej & Hq').
      exists (S j), q'. split; [| exact Hq']. cbn [RI14.inf_iter14]. rewrite Es. exact Ej.
  - injection Hl as <-. destruct (T Hret) as (w' & Ew & _). rewrite Ed in Ew. discriminate Ew.
  - discriminate Hl.
  - discriminate Hl.
  - discriminate Hl.
Qed.

(** RT's offset bound at the states its loop reaches bounds every state the zmodel ref reaches. *)
Corollary ref_off_all : forall W k c q w qf,
  ctx_rel FL c -> inv w q ->
  RI14.inf_loop14 k c q = Some (RI.InfLeave qf) -> RI.q_ret qf = RBa.Z_STREAM_END ->
  (forall j q', RI14.inf_iter14 j c q = Some q' -> RI.u_offset (RI.s_cur (RI.q_st q')) <= W) ->
  forall r, UB.R2.ZSem.Steps IS.ivar_ref FL w r -> IS.is_offset (IS.w_s r) <= W.
Proof.
  intros W k c q w qf Hc Hi Hl Hret HW r Sr.
  destruct (UB.R2W.ZTrack.Steps_StepsN _ _ _ _ Sr) as (n & Sn).
  destruct (loop_all k c q w qf Hc Hi Hl Hret n r Sn) as (j & q' & Ej & Hq').
  rewrite (inv_offset r q' Hq'). exact (HW j q' Ej).
Qed.

End RtBudS.
