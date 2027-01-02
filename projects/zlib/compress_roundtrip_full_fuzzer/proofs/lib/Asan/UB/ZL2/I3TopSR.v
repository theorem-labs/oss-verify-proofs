(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3TopSR — piece (b) of IH3 (iii): the reference call and the slow machine's distance bound on a
    flush-point prefix, at raw windowBits (pc-inflate,           ;       ). As ZL2/I3TopSGen, with the HEAD trip
    first (ZL2/I3Raw): the zmodel's first trip sets TYPEDO ([dispatch_w0R]), then runs in lockstep from
    [w1R] with RT from the TYPEDO start [qT] (I3Raw.entry_invR); the stall may be at TYPE or TYPEDO
    ([disp_td_leave], [loop_td_leave], [loop_len_leave2]); RefW moves back over the HEAD trip
    (ZL2/I3bComp.refW_back); FutOK by ZL2/I3bBaseS2.futS2 (a leave at TYPE, TYPEDO or LEN). *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateInvApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateInvC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateInvLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.BridgeM.IFuelInflT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IFixed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTypeKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLitKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBitsL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTypeL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmLenL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ILoopS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.ILoopSL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.Inflate14.
  

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.GzI.IRealSU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZRun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2f.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.ZTrack.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2W.ZWinD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3TopS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3TopS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I3Raw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.J1FrameE2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I4bS2l31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bComp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.UB.ZL2.I3TopSZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bFastS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bBaseS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bBaseW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bBrAll.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.I3bOffS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZReproL0E.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZReproQ6I.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZReproQ6A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Q6AsmSupport.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtEntry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtStall.   (*          UB twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.UB.I3bL1.RtStall2.   (*          UB twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.UB.I3bL1.RtStall3.   (*          UB twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.UB.I3bL1.RtStallTD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtTopZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.I3bL1.RtInit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** The starving exits from TYPE or TYPEDO *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma disp_td_leave : forall c q w b', ctx_rel FL c -> inv w q ->
  (UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TYPE \/ UB.Spec.PngModel.Inflate.q_mode q =
    UB.Spec.PngModel.Inflate.M_TYPEDO) ->
  UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) = 0 ->
    UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q) = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w = ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (wbr w b')
    /\ brel (wbr w b') b'.
Proof.
  intros c q w b' Hc Hi [Hm|Hm] Hl Enb Hv; pose proof (inv_mode w q Hi) as HM; rewrite Hm in HM.
  - destruct (arm_TYPE_leave c w q b' Hc (proj1 Hi) Hl Enb Hv) as (E & Hb).
    assert (D : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w =
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPE
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w) by (dispatch_to UB.Spec.PngModel.Inflate.M_TYPE;
      reflexivity).
    rewrite D, E. split; [reflexivity | exact Hb].
  - destruct (arm_TYPEDO_leave c w q b' Hc (proj1 Hi) Hl Enb Hv) as (E & Hb).
    assert (D : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w =
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPEDO
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w)
      by (dispatch_to UB.Spec.PngModel.Inflate.M_TYPEDO; reflexivity).
    rewrite D, E. split; [reflexivity | exact Hb].
Qed.

Lemma loop_td_leave : forall c q w b' n, ctx_rel FL c -> inv w q ->
  (UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_TYPE \/ UB.Spec.PngModel.Inflate.q_mode q =
    UB.Spec.PngModel.Inflate.M_TYPEDO) ->
  UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) = 0 ->
    UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q) = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 -> 1 <= n ->
  inf_loop_n ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL n w = (ubsan_halts.ZlibSpec.zmodel.InflateArms.SLeave,
    wbr w b') /\ brel (wbr w b') b'.
Proof.
  intros c q w b' n Hc Hi Hm Hl Enb Hv Hn.
  destruct (disp_td_leave c q w b' Hc Hi Hm Hl Enb Hv) as (D & Hb). split; [|exact Hb].
  unfold inf_loop_n. rewrite iterZ_step by lia. rewrite D. reflexivity.
Qed.

Lemma loop_len_leave2 : forall c q w q2 b' n, ctx_rel FL c -> inv w q ->
  Inflate14.inf_step14 c q = UB.Spec.PngModel.Inflate.InfCont q2 -> UB.Spec.PngModel.Inflate.q_mode q2 =
    UB.Spec.PngModel.Inflate.M_LEN_ -> ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q2) < 6 ->
  UB.Spec.PngModel.Inflate.inf_fetch (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q2)
    (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2))))
    (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2)))
      (UB.Spec.PngModel.Inflate.q_br q2) = UB.Spec.PngModel.Inflate.FetchLeave b' -> ZBitsIn.br_have b' = 0 -> 2 <= n ->
  exists w2 wl, inf_loop_n ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL n w =
    (ubsan_halts.ZlibSpec.zmodel.InflateArms.SLeave, wl) /\ brel wl b' /\ ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    wl = ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w2
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w2) /\
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w2) /\ inv w2 q2
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.LEN.
Proof.
  intros c q w q2 b' n Hc Hi Es Hm2 Hv6 Ef Hv Hn.
  pose proof (trip_ok c w q Hc Hi) as T. rewrite Es in T. cbn [step_ok] in T.
  destruct (T ltac:(rewrite Hm2; discriminate)) as (w2 & Ew & Hi2).
  pose proof Hi2 as [H2 Ht2]. unfold imode in Ht2. rewrite Hm2 in Ht2.
  assert (Hi3 : inv (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w2
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2)
    ubsan_halts.ZlibSpec.zmodel.InflateState.LEN)) (UB.Spec.PngModel.Inflate.qmode q2 UB.Spec.PngModel.Inflate.M_LEN)).
  { apply inv_blk; [|left; reflexivity].
    apply B_mode; [split; assumption | | reflexivity].
    apply (icore_not_head _ _ H2). rewrite Hm2. discriminate. }
  destruct (arm_LEN_leave _ (UB.Spec.PngModel.Inflate.qmode q2 UB.Spec.PngModel.Inflate.M_LEN) b' Hi3 eq_refl Hv6 Ef Hv)
    as (E3 & Hb3).
  eexists w2, _. split; [| split; [exact Hb3 | split; [reflexivity | split; [reflexivity | split; [reflexivity |
    split; [exact Hi2 | reflexivity]]]]]].
  unfold inf_loop_n. rewrite iterZ_step by lia.
  assert (D : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w = ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt w2) by
    (rewrite <- Ew; reflexivity).
  rewrite D. cbv beta iota. rewrite iterZ_step by lia.
  pose proof (inv_mode w2 q2 Hi2) as HM2. rewrite Hm2 in HM2.
  assert (D2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w2 =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN_
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w2) by (dispatch_to UB.Spec.PngModel.Inflate.M_LEN_; reflexivity).
  rewrite D2. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN_. cbn
    [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
    ubsan_halts.ZlibSpec.zmodel.InflateState.us].
  rewrite E3. reflexivity.
Qed.

Lemma lvs_td : forall c q0 K q' qL0 b', ctx_rel FL c -> Inflate14.inf_iter14 K c q0 = Some q' ->
  Inflate14.inf_step14 c q' = UB.Spec.PngModel.Inflate.InfLeave qL0 -> (UB.Spec.PngModel.Inflate.q_mode q' =
    UB.Spec.PngModel.Inflate.M_TYPE \/ UB.Spec.PngModel.Inflate.q_mode q' = UB.Spec.PngModel.Inflate.M_TYPEDO) ->
  UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q')) = 0 ->
    UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q') = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 -> LVSb c q0.
Proof.
  intros c q0 K q' qL0 b' Hc EK Es0 Hm Hl Enb Hv j q'' qL Ej Es r u Hi.
  pose proof (iter_leave_same j c q0 q'' qL K q' qL0 Ej Es EK Es0) as <-.
  rewrite (proj1 (disp_td_leave c q'' r b' Hc Hi Hm Hl Enb Hv)). discriminate.
Qed.

(** ** The zmodel's run from the fresh raw handle *)

Lemma s5_flush_td_raw : forall iwb F room k q' b', iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> 0 <= room < 2 ^ 64 ->
  Inflate14.inf_iter14 k (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room)) (UB.Spec.PngModel.Inflate.qmode
    (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room)) UB.Spec.PngModel.Inflate.M_TYPEDO) = Some q' ->
  (UB.Spec.PngModel.Inflate.q_mode q' = UB.Spec.PngModel.Inflate.M_TYPE \/ UB.Spec.PngModel.Inflate.q_mode q' =
    UB.Spec.PngModel.Inflate.M_TYPEDO) -> UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr
    (UB.Spec.PngModel.Inflate.q_st q')) = 0 ->
  UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q') = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 ->
  exists w', inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wbr w' b') /\ brel (wbr w' b') b' /\ inv w' q'.
Proof.
  intros iwb F room k q' b' Hr Hb Hlen Hn HI Hm Hl Enb Hv.
  assert (Hk : iwb_ok iwb) by (right; left; exact Hr).
  pose proof (entry_invR iwb F room Hr Hb Hlen ltac:(lia)) as Hinv.   (*          the U form's room < 2^64 *)
  pose proof (entry_ctxW iwb F room) as Hc.
  set (fu := inf_loop_fuel (w0W iwb F room)).
  set (m := Z.of_nat k + 2 + Z.abs fu).
  assert (NB : UB.Spec.PngModel.Inflate.q_mode q' <> UB.Spec.PngModel.Inflate.M_BAD) by (destruct Hm as [E|E]; rewrite
    E; discriminate).
  destruct (iter_ok k _ _ _ q' Hc Hinv HI NB (fu + m - 1) ltac:(unfold m; lia)) as (w' & E' & Hi').
  destruct (loop_td_leave _ q' w' b' (fu + m - 1 - Z.of_nat k) Hc Hi' Hm Hl Enb Hv ltac:(unfold m; lia)) as (EL & Hbr).
  exists w'. split; [| split; [exact Hbr | exact Hi']].
  apply (s5_loopS iwb F room m (wbr w' b') Hk Hb Hlen Hn ltac:(unfold m; lia)).
  unfold inf_loop_n at 1. rewrite iterZ_step by lia. rewrite (dispatch_w0R iwb F room Hr).
  exact (eq_trans E' EL).
Qed.

Lemma s5_flush_len_raw : forall iwb F room k q' q2 b', iwb_raw iwb ->
  Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud -> 0 <= room < 2 ^ 64 ->
  Inflate14.inf_iter14 k (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room)) (UB.Spec.PngModel.Inflate.qmode
    (UB.Spec.PngModel.Inflate.inf_st0 (rt_argsW iwb F room)) UB.Spec.PngModel.Inflate.M_TYPEDO) = Some q' ->
  (UB.Spec.PngModel.Inflate.q_mode q' = UB.Spec.PngModel.Inflate.M_TYPE \/ UB.Spec.PngModel.Inflate.q_mode q' =
    UB.Spec.PngModel.Inflate.M_TYPEDO) ->
  Inflate14.inf_step14 (UB.Spec.PngModel.Inflate.inf_ctx (rt_argsW iwb F room)) q' = UB.Spec.PngModel.Inflate.InfCont q2
    -> UB.Spec.PngModel.Inflate.q_mode q2 = UB.Spec.PngModel.Inflate.M_LEN_ ->
  ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q2) < 6 ->
  UB.Spec.PngModel.Inflate.inf_fetch (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q2)
    (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2))))
    (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2)))
      (UB.Spec.PngModel.Inflate.q_br q2) = UB.Spec.PngModel.Inflate.FetchLeave b' -> ZBitsIn.br_have b' = 0 ->
  exists w2 wl, inf_loop ivar_ref Z_NO_FLUSH (w0W iwb F room) = (SLeave, wl) /\ brel wl b'
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.w_c wl = ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w2 /\
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w2)
    /\ ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w2) /\ inv w2 q2 /\
      ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s wl) =
      ubsan_halts.ZlibSpec.zmodel.InflateState.LEN.
Proof.
  intros iwb F room k q' q2 b' Hr Hb Hlen Hn HI Hm Es Hm2 Hv6 Ef Hv.
  assert (Hk : iwb_ok iwb) by (right; left; exact Hr).
  pose proof (entry_invR iwb F room Hr Hb Hlen ltac:(lia)) as Hinv.   (*          the U form's room < 2^64 *)
  pose proof (entry_ctxW iwb F room) as Hc.
  set (fu := inf_loop_fuel (w0W iwb F room)).
  set (m := Z.of_nat k + 3 + Z.abs fu).
  assert (NB : UB.Spec.PngModel.Inflate.q_mode q' <> UB.Spec.PngModel.Inflate.M_BAD) by (destruct Hm as [E|E]; rewrite
    E; discriminate).
  destruct (iter_ok k _ _ _ q' Hc Hinv HI NB (fu + m - 1) ltac:(unfold m; lia)) as (w' & E' & Hi').
  destruct (loop_len_leave2 _ q' w' q2 b' (fu + m - 1 - Z.of_nat k) Hc Hi' Es Hm2 Hv6 Ef Hv ltac:(unfold m; lia))
    as (w2 & wl & EL & Hbr & Ec & Ep & Er & Hi2 & Hml).
  exists w2, wl. split; [| split; [exact Hbr | split; [exact Ec | split; [exact Ep | split; [exact Er |
    split; [exact Hi2 | exact Hml]]]]]].
  apply (s5_loopS iwb F room m wl Hk Hb Hlen Hn ltac:(unfold m; lia)).
  unfold inf_loop_n at 1. rewrite iterZ_step by lia. rewrite (dispatch_w0R iwb F room Hr).
  exact (eq_trans E' EL).
Qed.

End RtBudS.
