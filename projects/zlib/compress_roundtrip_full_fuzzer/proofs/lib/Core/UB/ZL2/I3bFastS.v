(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3bFastS — piece (b6) of IH3 (iii), part 3: RefW from RT's call on a flush-point prefix, which leaves
    with Z_OK (pc-inflate,           ;       ). The Z_OK twins of ZL2/I3bBrAll.loop_all and of
    ZL2/I3bFastZ.refW_of_rt, which read RT's call that leaves with Z_STREAM_END. Two places read that return code:
    - a step to BAD would end in Z_DATA_ERROR (BridgeW ILoop.bad_leaves), which Z_OK excludes as well;
    - at a leave, BridgeW IStep.trip_ok pairs the zmodel's leave with RT's only at Z_STREAM_END. Here that is the
      hypothesis [Hlv]: where RT's loop leaves, the zmodel's trip from an [inv]-related state does not run on. A
      flush-point call gives it from the starving arms (BridgeW/Infl/ILoopS).
    [14] (       ,           , P3 at zlib 1.4): as ZL2/I3bFastZ at 1.4, [ref_fastWS] takes [ir_bits < 8] (RefW's fast
    clause at 1.4) and hands RT's [br_bits < 8] (BridgeW IBits.icore_brel) to I3bRtOk's 1.4 lemmas. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ILoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFastKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLitKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.BridgeW.Infl.IBits.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Split.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Sim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Fast2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZTrack.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3bLoopW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3bSplitM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3bTKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3bTabT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3bFastD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3bRtOk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3bBrAll.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3bBaseW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3bFastZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bRtW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtEntry.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** The zmodel does not run on where RT leaves. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition LVS (c : UB.Spec.PngModel.Inflate.InfCtx) (q0 : UB.Spec.PngModel.Inflate.InfSt) : Prop :=
  forall j q' qL, UB.Spec.PngModel.Inflate14.inf_iter14 j c q0 = Some q' -> UB.Spec.PngModel.Inflate14.inf_step14 c q' =
    UB.Spec.PngModel.Inflate.InfLeave qL ->
    forall r u, inv r q' -> dispatch ivar_ref Z_NO_FLUSH r <> ARun tt u.

Lemma LVS_step : forall c q q1, UB.Spec.PngModel.Inflate14.inf_step14 c q = UB.Spec.PngModel.Inflate.InfCont q1 -> LVS c
  q -> LVS c q1.
Proof.
  intros c q q1 Es H j q' qL Ej. apply (H (S j) q' qL). cbn [UB.Spec.PngModel.Inflate14.inf_iter14]. rewrite Es. exact
    Ej.
Qed.

Lemma cont_not_badS : forall k c q qf, UB.Spec.PngModel.Inflate14.inf_loop14 k c q = Some
  (UB.Spec.PngModel.Inflate.InfLeave qf) ->
  UB.Spec.PngModel.Inflate.q_ret qf = Base.Z_OK ->
  forall q1, UB.Spec.PngModel.Inflate14.inf_step14 c q = UB.Spec.PngModel.Inflate.InfCont q1 ->
    UB.Spec.PngModel.Inflate.q_mode q1 <> UB.Spec.PngModel.Inflate.M_BAD.
Proof.
  intros [|k] c q qf Hl Hret q1 Hs Hb; [discriminate Hl|].
  rewrite UB.Spec.PngModel.Inflate14.inf_loop14_S, Hs in Hl.
  assert (Eb : is_bad q1 = true) by (unfold is_bad; rewrite Hb; reflexivity).
  destruct (bad_leaves k c q1 _ Eb Hl) as (q'' & Eq & Hr). injection Eq as <-.
  rewrite Hret in Hr. discriminate Hr.
Qed.

Theorem loop_allS : forall k c q w qf,
  ctx_rel FL c -> inv w q ->
  UB.Spec.PngModel.Inflate14.inf_loop14 k c q = Some (UB.Spec.PngModel.Inflate.InfLeave qf) ->
    UB.Spec.PngModel.Inflate.q_ret qf = Base.Z_OK -> LVS c q ->
  forall n r, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.R2W.ZTrack.StepsN
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL n w r ->
  exists j q', UB.Spec.PngModel.Inflate14.inf_iter14 j c q = Some q' /\ inv r q'.
Proof.
  induction k as [|k IH]; intros c q w qf Hc Hi Hl Hret Hlv n r Sn; [discriminate Hl|].
  destruct n as [|n].
  { inversion Sn; subst. exists O, q. split; [reflexivity | exact Hi]. }
  inversion Sn as [| n' w0 u r0 Ed Su H1 H2 H3]; subst.
  pose proof (trip_ok c w q Hc Hi) as T.
  rewrite UB.Spec.PngModel.Inflate14.inf_loop14_S in Hl.
  destruct (UB.Spec.PngModel.Inflate14.inf_step14 c q) as [q1|q1|q1 rc|m|] eqn:Es; cbn [step_ok] in T.
  - destruct (is_bad q1) eqn:Eb.
    + destruct (bad_leaves k c q1 _ Eb Hl) as (q'' & Eq & Hr). injection Eq as <-.
      rewrite Hret in Hr. discriminate Hr.
    + assert (Hnb : UB.Spec.PngModel.Inflate.q_mode q1 <> UB.Spec.PngModel.Inflate.M_BAD) by (unfold is_bad in Eb;
      intros E; rewrite E in Eb; discriminate Eb).
      destruct (T Hnb) as (w' & Ew & Hi').
      rewrite Ed in Ew. injection Ew as <-.
      destruct (IH c q1 u qf Hc Hi' Hl Hret (LVS_step c q q1 Es Hlv) n r Su) as (j & q' & Ej & Hq').
      exists (S j), q'. split; [| exact Hq']. cbn [UB.Spec.PngModel.Inflate14.inf_iter14]. rewrite Es. exact Ej.
  - exfalso. exact (Hlv O q q1 eq_refl Es w u Hi Ed).
  - discriminate Hl.
  - discriminate Hl.
  - discriminate Hl.
Qed.

Section RefFastS.
  Variables (W : Z) (c : UB.Spec.PngModel.Inflate.InfCtx) (q0 : UB.Spec.PngModel.Inflate.InfSt) (k : nat) (qf :
    UB.Spec.PngModel.Inflate.InfSt) (w0 : iw).
  Hypothesis HW0 : 0 <= W.
  Hypothesis Hc : ctx_rel FL c.
  Hypothesis Hi0 : inv w0 q0.
  Hypothesis Hl : UB.Spec.PngModel.Inflate14.inf_loop14 k c q0 = Some (UB.Spec.PngModel.Inflate.InfLeave qf).
  Hypothesis Hret : UB.Spec.PngModel.Inflate.q_ret qf = Base.Z_OK.
  Hypothesis Hlv : LVS c q0.
  Hypothesis HD : UB.I3bL1.RtEntry.RtDistW2 W c q0.

  Lemma reached_contS : forall j q', UB.Spec.PngModel.Inflate14.inf_iter14 j c q0 = Some q' -> forall r, inv r q' ->
    (exists u, dispatch ivar_ref Z_NO_FLUSH r = ARun tt u) ->
    exists q1, UB.Spec.PngModel.Inflate14.inf_step14 c q' = UB.Spec.PngModel.Inflate.InfCont q1 /\
      UB.Spec.PngModel.Inflate.q_mode q1 <> UB.Spec.PngModel.Inflate.M_BAD.
  Proof.
    intros j q' Ej r Hi (u & Eu).
    destruct (iter_suffix j k c q0 q' qf Hl Ej) as (k' & Hk').
    destruct (UB.Spec.PngModel.Inflate14.inf_step14 c q') as [q1|q1|q1 rc|m|] eqn:Es.
    - exists q1. split; [reflexivity|]. exact (cont_not_badS k' c q' qf Hk' Hret q1 Es).
    - exfalso. exact (Hlv j q' q1 Ej Es r u Hi Eu).
    - exfalso. destruct k' as [|k']; [discriminate Hk'|]. rewrite UB.Spec.PngModel.Inflate14.inf_loop14_S, Es in Hk'.
      discriminate Hk'.
    - exfalso. destruct k' as [|k']; [discriminate Hk'|]. rewrite UB.Spec.PngModel.Inflate14.inf_loop14_S, Es in Hk'.
      discriminate Hk'.
    - exfalso. exact (step_not_fuel k' c q' qf Hk' Es).
  Qed.

  Theorem ref_fastWS : forall r wm, Steps ivar_ref Z_NO_FLUSH w0 r -> WMIDm r wm -> is_mode (w_s wm) = LEN ->
    6 <= ir_have (w_r wm) -> 258 <= ir_left (w_r wm) ->
    ir_bits (w_r wm) < 8 ->   (* [14] *)
    dispatch ivar_ref Z_NO_FLUSH r = arm_LEN ivar_ref wm ->
    FastZW W wm.
  Proof.
    intros r wm Sr WM Mwm Hh Hlf Hbw E1.
    destruct (UB.R2W.ZTrack.Steps_StepsN _ _ _ _ Sr) as (n & Sn).
    destruct (loop_allS k c q0 w0 qf Hc Hi0 Hl Hret Hlv n r Sn) as (j & q' & Ej & Hi).
    assert (Eu : exists u, dispatch ivar_ref Z_NO_FLUSH r = ARun tt u)
      by (exists (fastres wm); rewrite E1; exact (arm_LEN_room wm Hh Hlf Hbw)).
    destruct (reached_contS j q' Ej r Hi Eu) as (q1 & Es & Hb).
    destruct (HD j q' Ej) as (_ & HF2 & HF3).
    pose proof (inv_mode r q' Hi) as Hm.
    destruct WM as [(Mr & ->) | [(Mr & ->) | (Mr & w2 & M2 & Et & ->)]].
    - (* (a) LEN *)
      assert (Mq : UB.Spec.PngModel.Inflate.q_mode q' = UB.Spec.PngModel.Inflate.M_LEN) by (rewrite Mr in Hm; exact
        (mval_LEN _ Hm)).
      pose proof Hi as [Hc' _].
      pose proof (icore_regs _ _ Hc') as (_ & HL & HH & _).
      assert (H6 : 6 <= ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q')) by (rewrite <- HH; exact Hh).
      assert (H258 : 258 <= UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q')) by (rewrite <- HL; exact
        Hlf).
      pose proof (IBits.icore_brel _ _ Hc') as (_ & HB & _).   (* [14] *)
      assert (Hb8 : ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q') < 8) by (rewrite <- HB; exact Hbw).
      rewrite (step_LEN c q' Mq) in Es.
      destruct (fast_ok_of_LEN q' q1 H6 H258 Hb8 Es Hb) as (rr & Hrr & Hok).
      assert (HFW : UB.ZL2.I3bRtW.FastW W (fast_args q'))
        by (apply (HF2 (fast_args q')); exact (rt_fast_args_eq q' (or_introl Mq) H6 H258 Hb8)).
      exact (fastzw_of_inv W r q' HW0 Hi Mq H6 H258 HFW (ex_intro _ rr (conj Hrr Hok))).
    - (* (b) LEN_ *)
      assert (Mq : UB.Spec.PngModel.Inflate.q_mode q' = UB.Spec.PngModel.Inflate.M_LEN_) by (rewrite Mr in Hm; exact
        (mval_LEN_ _ Hm)).
      pose proof (inv_setLEN r q' Hi Mq) as Hi2.
      pose proof Hi2 as [Hc2 _].
      pose proof (icore_regs _ _ Hc2) as (_ & HL & HH & _).
      assert (H6 : 6 <= ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br (UB.Spec.PngModel.Inflate.qmode q'
        UB.Spec.PngModel.Inflate.M_LEN))) by (rewrite <- HH; exact Hh).
      assert (H258 : 258 <= UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob
        (UB.Spec.PngModel.Inflate.qmode q' UB.Spec.PngModel.Inflate.M_LEN))) by (rewrite <- HL; exact Hlf).
      pose proof (IBits.icore_brel _ _ Hc2) as (_ & HB & _).   (* [14] *)
      assert (Hb8 : ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br (UB.Spec.PngModel.Inflate.qmode q'
        UB.Spec.PngModel.Inflate.M_LEN)) < 8) by (rewrite <- HB; exact Hbw).
      rewrite (step_LEN_ c q' Mq) in Es.
      change (UB.Spec.PngModel.Inflate14.inf_LEN_14 q') with (UB.Spec.PngModel.Inflate14.inf_LEN14
        (UB.Spec.PngModel.Inflate.qmode q' UB.Spec.PngModel.Inflate.M_LEN)) in Es.
      destruct (fast_ok_of_LEN _ q1 H6 H258 Hb8 Es Hb) as (rr & Hrr & Hok).
      assert (HFW : UB.ZL2.I3bRtW.FastW W (fast_args (UB.Spec.PngModel.Inflate.qmode q'
        UB.Spec.PngModel.Inflate.M_LEN))).
      { rewrite fast_args_qmode. apply (HF2 (fast_args q')).
        exact (rt_fast_args_eq q' (or_intror Mq) H6 H258 Hb8). }
      exact (fastzw_of_inv W _ _ HW0 Hi2 eq_refl H6 H258 HFW (ex_intro _ rr (conj Hrr Hok))).
    - (* (c) a TABLE trip's LEN_ state; LENLENS and CODELENS are no trip boundary of the call *)
      destruct Mr as [Mr | [Mr | Mr]].
      2:{ exfalso. rewrite Mr in Hm. pose proof Hi as [_ Hmd]. unfold imode in Hmd.
          rewrite (mval_LENLENS _ Hm) in Hmd. exact Hmd. }
      2:{ exfalso. rewrite Mr in Hm. pose proof Hi as [_ Hmd]. unfold imode in Hmd.
          rewrite (mval_CODELENS _ Hm) in Hmd. exact Hmd. }
      assert (Mq : UB.Spec.PngModel.Inflate.q_mode q' = UB.Spec.PngModel.Inflate.M_TABLE) by (rewrite Mr in Hm; exact
        (mval_TABLE _ Hm)).
      assert (HF : UB.Spec.PngModel.Inflate.n_flush c <> UB.Spec.PngModel.Inflate.Z_TREES).
      { destruct Hc as [Hfl _]. rewrite Hfl. unfold FL. intros E. cbv in E. discriminate E. }
      destruct (dyn_entry_of_table c q' q1 HF Mq Es Hb) as (qx & Edyn & Ex & Mx).
      assert (Hct : ctx_rel ubsan_halts.Z.ZIface.Z_TREES (UB.I3bL1.RtEntry.ctx_trees c))
        by (destruct Hc as [_ Hw]; split; [reflexivity | exact Hw]).
      pose proof (arm_TABLE_okT (UB.I3bL1.RtEntry.ctx_trees c) r q' Hct Hi Mq) as T.
      rewrite <- (step_TABLE (UB.I3bL1.RtEntry.ctx_trees c) q' Mq), Ex in T. cbn [step_okT] in T.
      destruct (T Mx) as (w' & Ew' & Hi').
      rewrite (dispatch_TABLE ivar_ref Z_TREES r Mr) in Et. rewrite Et in Ew'. injection Ew' as <-.
      pose proof (inv_setLEN w2 qx Hi' Mx) as Hi2.
      pose proof Hi2 as [Hc2 _].
      pose proof (icore_regs _ _ Hc2) as (_ & HL & HH & _).
      assert (H6 : 6 <= ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br (UB.Spec.PngModel.Inflate.qmode qx
        UB.Spec.PngModel.Inflate.M_LEN))) by (rewrite <- HH; exact Hh).
      assert (H258 : 258 <= UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob
        (UB.Spec.PngModel.Inflate.qmode qx UB.Spec.PngModel.Inflate.M_LEN))) by (rewrite <- HL; exact Hlf).
      pose proof (IBits.icore_brel _ _ Hc2) as (_ & HB & _).   (* [14] *)
      assert (Hb8 : ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br (UB.Spec.PngModel.Inflate.qmode qx
        UB.Spec.PngModel.Inflate.M_LEN)) < 8) by (rewrite <- HB; exact Hbw).
      rewrite (UB.I3bL1.RtEntry.rt_dyn_entry_step c q' qx HF Edyn) in Es.
      change (UB.Spec.PngModel.Inflate14.inf_LEN_14 qx) with (UB.Spec.PngModel.Inflate14.inf_LEN14
        (UB.Spec.PngModel.Inflate.qmode qx UB.Spec.PngModel.Inflate.M_LEN)) in Es.
      destruct (fast_ok_of_LEN _ q1 H6 H258 Hb8 Es Hb) as (rr & Hrr & Hok).
      assert (HFW : UB.ZL2.I3bRtW.FastW W (fast_args (UB.Spec.PngModel.Inflate.qmode qx
        UB.Spec.PngModel.Inflate.M_LEN))).
      { rewrite fast_args_qmode. apply (HF3 qx (fast_args qx) Edyn).
        exact (rt_fast_args_eq qx (or_intror Mx) H6 H258 Hb8). }
      exact (fastzw_of_inv W _ _ HW0 Hi2 eq_refl H6 H258 HFW (ex_intro _ rr (conj Hrr Hok))).
  Qed.

  (** Every state the zmodel ref reaches is at most W back. *)
  Theorem ref_off_allS : forall r, Steps ivar_ref Z_NO_FLUSH w0 r -> is_offset (w_s r) <= W.
  Proof.
    intros r Sr.
    destruct (UB.R2W.ZTrack.Steps_StepsN _ _ _ _ Sr) as (n & Sn).
    destruct (loop_allS k c q0 w0 qf Hc Hi0 Hl Hret Hlv n r Sn) as (j & q' & Ej & Hq').
    rewrite (inv_offset r q' Hq'). exact (proj1 (HD j q' Ej)).
  Qed.

  (** RefW at the zmodel's start. *)
  Theorem refW_of_rtS : RefW W w0.
  Proof.
    split; [|split].
    - intros r Sr _. exact (ref_off_allS r Sr).
    - intros r r' Sr _ Er _ _. apply ref_off_allS. exact (Steps_trans _ _ _ _ _ Sr (Steps_one _ _ _ _ Er)).
    - exact ref_fastWS.
  Qed.
End RefFastS.

End RtBudS.
