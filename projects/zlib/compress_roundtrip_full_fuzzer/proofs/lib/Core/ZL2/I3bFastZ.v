(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.I3bFastZ — link 2: RefW from RT's one successful call (pc-inflate,           ;        I3b). NEW.

    From RT's successful call (its loop leaves with Z_STREAM_END) and               's link-1 fact at bound W
    (I3bL1/RtEntry.RtDistW2: offsets at reached states, the fast calls at reached LEN / LEN_ states, and the fast call
    a TABLE step makes through its LEN_ state), [refW_of_rt] gives ZL2/I3bBaseW.RefW W at the zmodel's start state,
    for any zmodel start [inv]-related to RT's:
    - offsets (RefW's first two clauses): every state the zmodel ref reaches is [inv]-related to one RT reaches
      (ZL2/I3bBrAll.ref_off_all);
    - fast paths (the third): [ref_fastW], at the trip's LEN state [wm] (ZL2/I3bSplitM.WMIDm):
      (a) at LEN, (b) at LEN_ (mode set to LEN), (c) a TABLE trip's LEN_ state, paired with RT's through the Z_TREES
      twins of the table chain (ZL2/I3bTabT.arm_TABLE_okT) and ZL2/I3bRtOk.dyn_entry_of_table. In every case RT's
      trip from the paired state ends well (InfCont, not BAD), so its fast loop stopped at a guard or an end of block
      (I3bRtOk.fast_ok_of_LEN); [fastzw_of_inv] runs the two fast loops in lockstep (ZL2/I3bFastD.fl_loopD) from
      BridgeW's fast_entry.
    [14] (       ,           , P3 at zlib 1.4): 1.4's LEN takes the fast path only when also [bits < 8], on both
    sides. [arm_LEN_room] and [ref_fastW] (so RefW's fast clause, ZL2/I3bBaseW at 1.4) take [ir_bits < 8]; RT's
    [br_bits] equals it by BridgeW's [brel] (IBits.icore_brel), which feeds I3bRtOk's 1.4 [fast_ok_of_LEN] and
    [rt_fast_args_eq]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.InflateFast Core.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr
  Core.BridgeM.IRelInfl Core.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelInfl14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeW.Infl.IInv
  Core.BridgeW.Infl.IStep Core.BridgeW.Infl.ILoop Core.BridgeW.Infl.IFastKit Core.BridgeW.Infl.IFast
  Core.BridgeW.Infl.IArmLitKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeW.Infl.IBits.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZSem Core.R2.Z5Split
  Core.R2.Z5Sim Core.R2.Z5Fast2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.R2W.ZTrack.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I3bLoopW Core.ZL2.I3bSplitM
  Core.ZL2.I3bTKit Core.ZL2.I3bTabT Core.ZL2.I3bFastD Core.ZL2.I3bRtOk Core.ZL2.I3bBrAll Core.ZL2.I3bBaseW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3bRtW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.I3bL1.RtEntry.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** Small facts *)

Lemma arm_LEN_room : forall w, 6 <= ir_have (w_r w) -> 258 <= ir_left (w_r w) ->
  ir_bits (w_r w) < 8 ->   (* [14] *)
  arm_LEN ivar_ref w = ARun tt (fastres w).
Proof.
  intros w G1 G2 G3.
  assert (G : (6 <=? ir_have (w_r w)) && (258 <=? ir_left (w_r w)) && (ir_bits (w_r w) <? 8) = true)
    by (apply andb_true_intro; split; [apply andb_true_intro; split; apply Z.leb_le | apply Z.ltb_lt];
        assumption).
  unfold arm_LEN. rewrite abind_run. cbn [gr]. cbv beta. change (iv_fast ivar_ref) with true. cbn [andb].
  rewrite G. cbv beta iota delta [abind amodify gs aret]. unfold fastres. cbv zeta.
  destruct (is_mode (w_s (LOAD (inflate_fast (RESTORE w)))) =? TYPE); reflexivity.
Qed.

Lemma mval_LEN : forall m, LEN = Core.Spec.PngModel.Inflate.m_val m -> m = Core.Spec.PngModel.Inflate.M_LEN.
Proof. intros m H. destruct m; cbv in H; first [reflexivity | discriminate H]. Qed.

Lemma mval_LEN_ : forall m, LEN_ = Core.Spec.PngModel.Inflate.m_val m -> m = Core.Spec.PngModel.Inflate.M_LEN_.
Proof. intros m H. destruct m; cbv in H; first [reflexivity | discriminate H]. Qed.

Lemma mval_TABLE : forall m, TABLE = Core.Spec.PngModel.Inflate.m_val m -> m = Core.Spec.PngModel.Inflate.M_TABLE.
Proof. intros m H. destruct m; cbv in H; first [reflexivity | discriminate H]. Qed.

Lemma mval_LENLENS : forall m, LENLENS = Core.Spec.PngModel.Inflate.m_val m -> m = Core.Spec.PngModel.Inflate.M_LENLENS.
Proof. intros m H. destruct m; cbv in H; first [reflexivity | discriminate H]. Qed.

Lemma mval_CODELENS : forall m, CODELENS = Core.Spec.PngModel.Inflate.m_val m -> m =
  Core.Spec.PngModel.Inflate.M_CODELENS.
Proof. intros m H. destruct m; cbv in H; first [reflexivity | discriminate H]. Qed.

(** LEN_ falls into LEN with only the mode set, in both models. *)
Lemma inv_setLEN : forall w q, inv w q -> Core.Spec.PngModel.Inflate.q_mode q = Core.Spec.PngModel.Inflate.M_LEN_ -> inv
  (setLEN w) (Core.Spec.PngModel.Inflate.qmode q Core.Spec.PngModel.Inflate.M_LEN).
Proof.
  intros w q [H Ht] Hmode. unfold imode in Ht. rewrite Hmode in Ht. unfold setLEN.
  apply inv_blk; [|left; reflexivity].
  apply B_mode; [split; assumption | | reflexivity].
  apply (icore_not_head _ _ H). rewrite Hmode. discriminate.
Qed.

(** ** One fast path, against RT's *)

Lemma fastzw_of_inv : forall W w q, 0 <= W -> inv w q -> Core.Spec.PngModel.Inflate.q_mode q =
  Core.Spec.PngModel.Inflate.M_LEN ->
  6 <= ZBitsIn.br_have (Core.Spec.PngModel.Inflate.q_br q) -> 258 <= Core.Spec.PngModel.Inflate.o_left
    (Core.Spec.PngModel.Inflate.q_ob q) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3bRtW.FastW W (fast_args q) ->
  (exists r, Core.Spec.PngModel.InflateFast.if_loop (S (Z.to_nat (Core.Spec.PngModel.InflateFast.f_end
    (Core.Spec.PngModel.InflateFast.if_ctx (fast_args q)) - Core.Spec.PngModel.InflateFast.f_out
    (Core.Spec.PngModel.InflateFast.if_st0 (fast_args q)))))
               (Core.Spec.PngModel.InflateFast.if_ctx (fast_args q)) (Core.Spec.PngModel.InflateFast.if_st0 (fast_args
                 q)) = Some r
     /\ match r with Core.Spec.PngModel.InflateFast.IfStop _ | Core.Spec.PngModel.InflateFast.IfEob _ => True | _ =>
       False end) ->
  FastZW W w.
Proof.
  intros W w q HW0 [Hc Ht] Hm H6 H258 HF (r & Hl & Hr).
  unfold imode in Ht. rewrite Hm in Ht.
  assert (Hbn : ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) <= 8 *
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)).
  { pose proof Hc as Hc'. unfold icore in Hc'. cbv zeta in Hc'.
    destruct Hc' as (_ & _ & _ & _ & Hbn & _). exact Hbn. }
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.BridgeW.Infl.IFast.fast_entry w q Hc Ht
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.BridgeW.Infl.IFast.xviews_of_tviews w q Ht) Hbn Hm H6
    H258)
    as (HX & HF0 & HR0 & Hg1 & Hg2 & _ & _).
  unfold FastZW. intros n.
  change (fx_of (RESTORE w)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.BridgeW.Infl.IFast.fx
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)).
  change (f0_of (RESTORE w)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.BridgeW.Infl.IFast.ff0
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)).
  assert (HD : ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.BridgeW.Infl.IFast.ff0
    (ubsan_halts.ZlibSpec.zmodel.InflateState.RESTORE w)) <= W) by (unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.BridgeW.Infl.IFast.ff0; cbn
    [ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist]; lia).
  exact (fl_loopD _ _ _ _ W HX _ _ _ _ HF0 HR0 Hg1 Hg2 HD HF Hl Hr n).
Qed.

(** ** Along RT's successful call *)

Section RefFast.
  Variables (W : Z) (c : Core.Spec.PngModel.Inflate.InfCtx) (q0 : Core.Spec.PngModel.Inflate.InfSt) (k : nat) (qf :
    Core.Spec.PngModel.Inflate.InfSt) (w0 : iw).
  Hypothesis HW0 : 0 <= W.
  Hypothesis Hc : ctx_rel FL c.
  Hypothesis Hi0 : inv w0 q0.
  Hypothesis Hl : Core.Spec.PngModel.Inflate14.inf_loop14 k c q0 = Some (Core.Spec.PngModel.Inflate.InfLeave qf).
  Hypothesis Hret : Core.Spec.PngModel.Inflate.q_ret qf = Base.Z_STREAM_END.
  Hypothesis HD : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.I3bL1.RtEntry.RtDistW2 W c q0.

  (** A reached state whose zmodel trip runs on: RT's step from it ends well. *)
  Lemma reached_cont : forall j q', Core.Spec.PngModel.Inflate14.inf_iter14 j c q0 = Some q' -> forall r, inv r q' ->
    (exists u, dispatch ivar_ref Z_NO_FLUSH r = ARun tt u) ->
    exists q1, Core.Spec.PngModel.Inflate14.inf_step14 c q' = Core.Spec.PngModel.Inflate.InfCont q1 /\
      Core.Spec.PngModel.Inflate.q_mode q1 <> Core.Spec.PngModel.Inflate.M_BAD.
  Proof.
    intros j q' Ej r Hi (u & Eu).
    destruct (iter_suffix j k c q0 q' qf Hl Ej) as (k' & Hk').
    pose proof (trip_ok c r q' Hc Hi) as T. unfold FL in T.
    destruct (Core.Spec.PngModel.Inflate14.inf_step14 c q') as [q1|q1|q1 rc|m|] eqn:Es.
    - exists q1. split; [reflexivity|]. exact (cont_not_bad k' c q' qf Hk' Hret q1 Es).
    - exfalso. destruct k' as [|k']; [discriminate Hk'|]. rewrite Core.Spec.PngModel.Inflate14.inf_loop14_S, Es in Hk'.
      injection Hk' as <-.
      cbn [step_ok] in T. destruct (T Hret) as (w' & Ew & _). rewrite Eu in Ew. discriminate Ew.
    - exfalso. destruct k' as [|k']; [discriminate Hk'|]. rewrite Core.Spec.PngModel.Inflate14.inf_loop14_S, Es in Hk'.
      discriminate Hk'.
    - exfalso. destruct k' as [|k']; [discriminate Hk'|]. rewrite Core.Spec.PngModel.Inflate14.inf_loop14_S, Es in Hk'.
      discriminate Hk'.
    - exfalso. exact (step_not_fuel k' c q' qf Hk' Es).
  Qed.

  Theorem ref_fastW : forall r wm, Steps ivar_ref Z_NO_FLUSH w0 r -> WMIDm r wm -> is_mode (w_s wm) = LEN ->
    6 <= ir_have (w_r wm) -> 258 <= ir_left (w_r wm) ->
    ir_bits (w_r wm) < 8 ->   (* [14] *)
    dispatch ivar_ref Z_NO_FLUSH r = arm_LEN ivar_ref wm ->
    FastZW W wm.
  Proof.
    intros r wm Sr WM Mwm Hh Hlf Hbw E1.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.R2W.ZTrack.Steps_StepsN _ _ _ _ Sr) as (n &
      Sn).
    destruct (loop_all k c q0 w0 qf Hc Hi0 Hl Hret n r Sn) as (j & q' & Ej & Hi).
    assert (Eu : exists u, dispatch ivar_ref Z_NO_FLUSH r = ARun tt u)
      by (exists (fastres wm); rewrite E1; exact (arm_LEN_room wm Hh Hlf Hbw)).
    destruct (reached_cont j q' Ej r Hi Eu) as (q1 & Es & Hb).
    destruct (HD j q' Ej) as (_ & HF2 & HF3).
    pose proof (inv_mode r q' Hi) as Hm.
    destruct WM as [(Mr & ->) | [(Mr & ->) | (Mr & w2 & M2 & Et & ->)]].
    - (* (a) LEN *)
      assert (Mq : Core.Spec.PngModel.Inflate.q_mode q' = Core.Spec.PngModel.Inflate.M_LEN) by (rewrite Mr in Hm; exact
        (mval_LEN _ Hm)).
      pose proof Hi as [Hc' _].
      pose proof (icore_regs _ _ Hc') as (_ & HL & HH & _).
      assert (H6 : 6 <= ZBitsIn.br_have (Core.Spec.PngModel.Inflate.q_br q')) by (rewrite <- HH; exact Hh).
      assert (H258 : 258 <= Core.Spec.PngModel.Inflate.o_left (Core.Spec.PngModel.Inflate.q_ob q')) by (rewrite <- HL;
        exact Hlf).
      pose proof (IBits.icore_brel _ _ Hc') as (_ & HB & _).   (* [14] *)
      assert (Hb8 : ZBitsIn.br_bits (Core.Spec.PngModel.Inflate.q_br q') < 8) by (rewrite <- HB; exact Hbw).
      rewrite (step_LEN c q' Mq) in Es.
      destruct (fast_ok_of_LEN q' q1 H6 H258 Hb8 Es Hb) as (rr & Hrr & Hok).
      assert (HFW : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3bRtW.FastW W (fast_args q'))
        by (apply (HF2 (fast_args q')); exact (rt_fast_args_eq q' (or_introl Mq) H6 H258 Hb8)).
      exact (fastzw_of_inv W r q' HW0 Hi Mq H6 H258 HFW (ex_intro _ rr (conj Hrr Hok))).
    - (* (b) LEN_ *)
      assert (Mq : Core.Spec.PngModel.Inflate.q_mode q' = Core.Spec.PngModel.Inflate.M_LEN_) by (rewrite Mr in Hm; exact
        (mval_LEN_ _ Hm)).
      pose proof (inv_setLEN r q' Hi Mq) as Hi2.
      pose proof Hi2 as [Hc2 _].
      pose proof (icore_regs _ _ Hc2) as (_ & HL & HH & _).
      assert (H6 : 6 <= ZBitsIn.br_have (Core.Spec.PngModel.Inflate.q_br (Core.Spec.PngModel.Inflate.qmode q'
        Core.Spec.PngModel.Inflate.M_LEN))) by (rewrite <- HH; exact Hh).
      assert (H258 : 258 <= Core.Spec.PngModel.Inflate.o_left (Core.Spec.PngModel.Inflate.q_ob
        (Core.Spec.PngModel.Inflate.qmode q' Core.Spec.PngModel.Inflate.M_LEN))) by (rewrite <- HL; exact Hlf).
      pose proof (IBits.icore_brel _ _ Hc2) as (_ & HB & _).   (* [14] *)
      assert (Hb8 : ZBitsIn.br_bits (Core.Spec.PngModel.Inflate.q_br (Core.Spec.PngModel.Inflate.qmode q'
        Core.Spec.PngModel.Inflate.M_LEN)) < 8) by (rewrite <- HB; exact Hbw).
      rewrite (step_LEN_ c q' Mq) in Es.
      change (Core.Spec.PngModel.Inflate14.inf_LEN_14 q') with (Core.Spec.PngModel.Inflate14.inf_LEN14
        (Core.Spec.PngModel.Inflate.qmode q' Core.Spec.PngModel.Inflate.M_LEN)) in Es.
      destruct (fast_ok_of_LEN _ q1 H6 H258 Hb8 Es Hb) as (rr & Hrr & Hok).
      assert (HFW : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3bRtW.FastW W (fast_args
        (Core.Spec.PngModel.Inflate.qmode q' Core.Spec.PngModel.Inflate.M_LEN))).
      { rewrite fast_args_qmode. apply (HF2 (fast_args q')).
        exact (rt_fast_args_eq q' (or_intror Mq) H6 H258 Hb8). }
      exact (fastzw_of_inv W _ _ HW0 Hi2 eq_refl H6 H258 HFW (ex_intro _ rr (conj Hrr Hok))).
    - (* (c) a TABLE trip's LEN_ state; LENLENS and CODELENS are no trip boundary of a successful call *)
      destruct Mr as [Mr | [Mr | Mr]].
      2:{ exfalso. rewrite Mr in Hm. pose proof Hi as [_ Hmd]. unfold imode in Hmd.
          rewrite (mval_LENLENS _ Hm) in Hmd. exact Hmd. }
      2:{ exfalso. rewrite Mr in Hm. pose proof Hi as [_ Hmd]. unfold imode in Hmd.
          rewrite (mval_CODELENS _ Hm) in Hmd. exact Hmd. }
      assert (Mq : Core.Spec.PngModel.Inflate.q_mode q' = Core.Spec.PngModel.Inflate.M_TABLE) by (rewrite Mr in Hm;
        exact (mval_TABLE _ Hm)).
      assert (HF : Core.Spec.PngModel.Inflate.n_flush c <> Core.Spec.PngModel.Inflate.Z_TREES).
      { destruct Hc as [Hfl _]. rewrite Hfl. unfold FL. intros E. cbv in E. discriminate E. }
      destruct (dyn_entry_of_table c q' q1 HF Mq Es Hb) as (qx & Edyn & Ex & Mx).
      assert (Hct : ctx_rel ubsan_halts.Z.ZIface.Z_TREES
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.I3bL1.RtEntry.ctx_trees c))
        by (destruct Hc as [_ Hw]; split; [reflexivity | exact Hw]).
      pose proof (arm_TABLE_okT (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.I3bL1.RtEntry.ctx_trees
        c) r q' Hct Hi Mq) as T.
      rewrite <- (step_TABLE (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.I3bL1.RtEntry.ctx_trees c)
        q' Mq), Ex in T. cbn [step_okT] in T.
      destruct (T Mx) as (w' & Ew' & Hi').
      rewrite (dispatch_TABLE ivar_ref Z_TREES r Mr) in Et. rewrite Et in Ew'. injection Ew' as <-.
      pose proof (inv_setLEN w2 qx Hi' Mx) as Hi2.
      pose proof Hi2 as [Hc2 _].
      pose proof (icore_regs _ _ Hc2) as (_ & HL & HH & _).
      assert (H6 : 6 <= ZBitsIn.br_have (Core.Spec.PngModel.Inflate.q_br (Core.Spec.PngModel.Inflate.qmode qx
        Core.Spec.PngModel.Inflate.M_LEN))) by (rewrite <- HH; exact Hh).
      assert (H258 : 258 <= Core.Spec.PngModel.Inflate.o_left (Core.Spec.PngModel.Inflate.q_ob
        (Core.Spec.PngModel.Inflate.qmode qx Core.Spec.PngModel.Inflate.M_LEN))) by (rewrite <- HL; exact Hlf).
      pose proof (IBits.icore_brel _ _ Hc2) as (_ & HB & _).   (* [14] *)
      assert (Hb8 : ZBitsIn.br_bits (Core.Spec.PngModel.Inflate.q_br (Core.Spec.PngModel.Inflate.qmode qx
        Core.Spec.PngModel.Inflate.M_LEN)) < 8) by (rewrite <- HB; exact Hbw).
      rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.I3bL1.RtEntry.rt_dyn_entry_step c q' qx HF
        Edyn) in Es.
      change (Core.Spec.PngModel.Inflate14.inf_LEN_14 qx) with (Core.Spec.PngModel.Inflate14.inf_LEN14
        (Core.Spec.PngModel.Inflate.qmode qx Core.Spec.PngModel.Inflate.M_LEN)) in Es.
      destruct (fast_ok_of_LEN _ q1 H6 H258 Hb8 Es Hb) as (rr & Hrr & Hok).
      assert (HFW : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3bRtW.FastW W (fast_args
        (Core.Spec.PngModel.Inflate.qmode qx Core.Spec.PngModel.Inflate.M_LEN))).
      { rewrite fast_args_qmode. apply (HF3 qx (fast_args qx) Edyn).
        exact (rt_fast_args_eq qx (or_intror Mx) H6 H258 Hb8). }
      exact (fastzw_of_inv W _ _ HW0 Hi2 eq_refl H6 H258 HFW (ex_intro _ rr (conj Hrr Hok))).
  Qed.

  (** RefW at the zmodel's start. *)
  Theorem refW_of_rt : RefW W w0.
  Proof.
    assert (HO : forall r, Steps ivar_ref Z_NO_FLUSH w0 r -> is_offset (w_s r) <= W).
    { intros r Sr. apply (ref_off_all W k c q0 w0 qf Hc Hi0 Hl Hret); [|exact Sr].
      intros j q' Ej. exact (proj1 (HD j q' Ej)). }
    split; [|split].
    - intros r Sr _. exact (HO r Sr).
    - intros r r' Sr _ Er _ _. apply HO. exact (Steps_trans _ _ _ _ _ Sr (Steps_one _ _ _ _ Er)).
    - exact ref_fastW.
  Qed.
End RefFast.
