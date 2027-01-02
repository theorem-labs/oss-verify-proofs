(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                        (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * BridgeW.Infl.ILoopSL — piece (b6) of IH3 (iii), part 5: where RT's call on a flush-point prefix leaves, the
    zmodel's trip from any [inv]-related state leaves too (pc-inflate,           ;       ). The dispatch-level
    forms of BridgeW/Infl/ILoopS's starving trips ([disp_type_leave], [disp_len__leave]), and RT's loop leaves
    only once ([iter_leave_last]), so the leave hypothesis of ZL2/I3bFastS ([LVS]) holds for a run that stalls at
    TYPE ([lvs_type]) or at LEN_ ([lvs_len_]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.Spec.PngModel.Inflate14.
  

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
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma disp_type_leave : forall c q w b', ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q =
  UB.Spec.PngModel.Inflate.M_TYPE ->
  UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) = 0 ->
    UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q) = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w = ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (wbr w b').
Proof.
  intros c q w b' Hc Hi Hm Hl Enb Hv.
  pose proof (inv_mode w q Hi) as HM. rewrite Hm in HM.
  destruct (arm_TYPE_leave c w q b' Hc (proj1 Hi) Hl Enb Hv) as (E & _).
  assert (D : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_TYPE
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w) by (dispatch_to UB.Spec.PngModel.Inflate.M_TYPE;
    reflexivity).
  rewrite D, E. reflexivity.
Qed.

Lemma disp_len__leave : forall q2 w2 b', inv w2 q2 -> UB.Spec.PngModel.Inflate.q_mode q2 =
  UB.Spec.PngModel.Inflate.M_LEN_ -> ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q2) < 6 ->
  UB.Spec.PngModel.Inflate.inf_fetch (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q2)
    (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2))))
    (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2)))
      (UB.Spec.PngModel.Inflate.q_br q2) = UB.Spec.PngModel.Inflate.FetchLeave b' -> ZBitsIn.br_have b' = 0 ->
  exists wl, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w2 = ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave wl.
Proof.
  intros q2 w2 b' Hi2 Hm2 Hv6 Ef Hv.
  pose proof Hi2 as [H2 Ht2]. unfold imode in Ht2. rewrite Hm2 in Ht2.
  assert (Hi3 : inv (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w2
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w2)
    ubsan_halts.ZlibSpec.zmodel.InflateState.LEN)) (UB.Spec.PngModel.Inflate.qmode q2 UB.Spec.PngModel.Inflate.M_LEN)).
  { apply inv_blk; [|left; reflexivity].
    apply B_mode; [split; assumption | | reflexivity].
    apply (icore_not_head _ _ H2). rewrite Hm2. discriminate. }
  destruct (arm_LEN_leave _ (UB.Spec.PngModel.Inflate.qmode q2 UB.Spec.PngModel.Inflate.M_LEN) b' Hi3 eq_refl Hv6 Ef Hv)
    as (E3 & _).
  pose proof (inv_mode w2 q2 Hi2) as HM2. rewrite Hm2 in HM2.
  assert (D2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w2 =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN_
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w2) by (dispatch_to UB.Spec.PngModel.Inflate.M_LEN_; reflexivity).
  rewrite D2. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_LEN_. cbn
    [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
    ubsan_halts.ZlibSpec.zmodel.InflateState.us].
  rewrite E3. eexists. reflexivity.
Qed.

(** RT's loop leaves from one state only. *)
Lemma iter_leave_last : forall j c q0 q'' qL j0 q0', Inflate14.inf_iter14 j c q0 = Some q'' ->
  Inflate14.inf_step14 c q'' = UB.Spec.PngModel.Inflate.InfLeave qL -> Inflate14.inf_iter14 j0 c q0 = Some q0' -> (j0 <=
    j)%nat.
Proof.
  induction j as [|j IH]; intros c q0 q'' qL j0 q0' Ej Es Ej0.
  - cbn [Inflate14.inf_iter14] in Ej. injection Ej as <-. destruct j0 as [|j0]; [lia|].
    cbn [Inflate14.inf_iter14] in Ej0. rewrite Es in Ej0. discriminate Ej0.
  - cbn [Inflate14.inf_iter14] in Ej. destruct (Inflate14.inf_step14 c q0) as [q1|q1|q1 rc|m|] eqn:E0; try discriminate Ej.
    destruct j0 as [|j0]; [lia|]. cbn [Inflate14.inf_iter14] in Ej0. rewrite E0 in Ej0.
    pose proof (IH c q1 q'' qL j0 q0' Ej Es Ej0). lia.
Qed.

Lemma iter_leave_same : forall j c q0 q'' qL j0 q0' qL0, Inflate14.inf_iter14 j c q0 = Some q'' ->
  Inflate14.inf_step14 c q'' = UB.Spec.PngModel.Inflate.InfLeave qL -> Inflate14.inf_iter14 j0 c q0 = Some q0' ->
    Inflate14.inf_step14 c q0' = UB.Spec.PngModel.Inflate.InfLeave qL0 ->
  q'' = q0'.
Proof.
  intros j c q0 q'' qL j0 q0' qL0 Ej Es Ej0 Es0.
  pose proof (iter_leave_last j c q0 q'' qL j0 q0' Ej Es Ej0).
  pose proof (iter_leave_last j0 c q0 q0' qL0 j q'' Ej0 Es0 Ej).
  assert (j = j0) by lia. subst j0. rewrite Ej in Ej0. injection Ej0 as E. exact E.
Qed.

(** The leave hypothesis for a run that stalls at TYPE, and for one that stalls at LEN_. *)
Definition LVSb (c : UB.Spec.PngModel.Inflate.InfCtx) (q0 : UB.Spec.PngModel.Inflate.InfSt) : Prop :=
  forall j q' qL, Inflate14.inf_iter14 j c q0 = Some q' -> Inflate14.inf_step14 c q' = UB.Spec.PngModel.Inflate.InfLeave
    qL ->
    forall r u, inv r q' ->
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.dispatch
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL r <> ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt u.

Lemma lvs_type : forall c q0 K q' qL0 b', ctx_rel FL c -> Inflate14.inf_iter14 K c q0 = Some q' ->
  Inflate14.inf_step14 c q' = UB.Spec.PngModel.Inflate.InfLeave qL0 -> UB.Spec.PngModel.Inflate.q_mode q' =
    UB.Spec.PngModel.Inflate.M_TYPE -> UB.Spec.PngModel.Inflate.h_last (UB.Spec.PngModel.Inflate.s_hdr
    (UB.Spec.PngModel.Inflate.q_st q')) = 0 ->
  UB.Spec.PngModel.Inflate.inf_nb 3 (UB.Spec.PngModel.Inflate.q_br q') = UB.Spec.PngModel.Inflate.NBLeave b' ->
    ZBitsIn.br_have b' = 0 -> LVSb c q0.
Proof.
  intros c q0 K q' qL0 b' Hc EK Es0 Hm Hl Enb Hv j q'' qL Ej Es r u Hi.
  pose proof (iter_leave_same j c q0 q'' qL K q' qL0 Ej Es EK Es0) as <-.
  rewrite (disp_type_leave c q'' r b' Hc Hi Hm Hl Enb Hv). discriminate.
Qed.

Lemma lvs_len_ : forall c q0 K q2 qL0 b', Inflate14.inf_iter14 K c q0 = Some q2 ->
  Inflate14.inf_step14 c q2 = UB.Spec.PngModel.Inflate.InfLeave qL0 -> UB.Spec.PngModel.Inflate.q_mode q2 =
    UB.Spec.PngModel.Inflate.M_LEN_ -> ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q2) < 6 ->
  UB.Spec.PngModel.Inflate.inf_fetch (UB.Spec.PngModel.Inflate.tbl_of (UB.Spec.PngModel.Inflate.q_st q2)
    (UB.Spec.PngModel.Inflate.t_lencode (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2))))
    (UB.Spec.PngModel.Inflate.t_lenbits (UB.Spec.PngModel.Inflate.s_tab (UB.Spec.PngModel.Inflate.q_st q2)))
      (UB.Spec.PngModel.Inflate.q_br q2) = UB.Spec.PngModel.Inflate.FetchLeave b' -> ZBitsIn.br_have b' = 0 -> LVSb c
      q0.
Proof.
  intros c q0 K q2 qL0 b' EK Es0 Hm2 Hv6 Ef Hv j q'' qL Ej Es r u Hi.
  pose proof (iter_leave_same j c q0 q'' qL K q2 qL0 Ej Es EK Es0) as <-.
  destruct (disp_len__leave q'' r b' Hi Hm2 Hv6 Ef Hv) as (wl & E). rewrite E. discriminate.
Qed.

End RtBudS.
