(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_hsiteS RuntimeInsertionA DriverRuntimeKitA DriverCloseSiteA
 DriverCloseDepthA SpillFrameAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferPendingAU BufferFileAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Definition frame FB (lo mid:list BvBase.byte) (sv:list word) := CB 96 lo::C8 (wz FB)::CB 16 mid::map C8 sv.
Lemma frame_size FB lo mid sv : length sv=13%nat -> cells_size (frame FB lo mid sv)=224%nat.
Proof. intros len; do 13 (destruct sv as [|? sv];[discriminate len|]);destruct sv;[reflexivity|discriminate len]. Qed.
Section Outcome.
 Context {rc:runConstT}.
 Variables (F:actxA) (FB:Z) (d0:dstate AsanCtrl.aptr zt zobj) (m0:mem) (lo mid:list BvBase.byte) (sv:list word).
 Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
 #[local] Abbreviation G := (arm_ctxA F FB).
 #[local] Abbreviation sp := (ac_s1 F).
 Definition returned_with (frame_post : mem -> Prop -> Prop) (r:unit*dstate AsanCtrl.aptr zt zobj) s R ms :=
  exists (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) FR fc m c,
  ms=MS (mkR ra' (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    FR (ret_pc ra) fc None m (seg_rom psegsAUS) /\ frm0 fc /\ MemInvAc lr hp AI G R (snd r) s m c /\
    dframeA F FB lo mid sv m /\ frame_post m (mfSA GzCloseM.GZCLOSE_TICKS_S d0 (snd r) /\ dinv (snd r)).
 Definition returned := returned_with (fun m k => dfkA FB m /\ presFA AI G (winArmSAU F FB) m0 m /\ k).
 Definition preserved := returned_with (fun m k => presFA AI G (winVA G) m0 m /\ k).
 Lemma restore R0 d s m c r s' R' ms' :
  actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> MemInvAc lr hp AI G R0 d s m c -> m=m0 -> dfkA FB m ->
  preserved r s' R' ms' -> returned r s' R' ms'.
 Proof.
  intros ctx fake closed -> fk (orig & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & fc & mx & cx & E & f0 & after & cells & keep & tail).
  exists orig,u0,u1,u2,b0,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fr,fc,mx,cx.
  split;[exact E|];split;[exact f0|];split;[exact after|];split;[exact cells|];split.
  - destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) closed) as (LA & LBL & er & inv).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dfkA_presSA AI F FB);[eapply (proj2 (arm_fb_apartSA _ _ _ F FB R0 d s m0 c LA LBL er ctx inv))| |exact fk|exact keep].
    exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake))).
  - split;[|exact tail]. eapply presFA_weakenSA;[|exact keep];intros x H;now right.
 Qed.
 Lemma from_file R d s m c LA LBL er kind bs o q slot after s' R' ms' :
  actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  MemInvAo (DriverAstrRetainedPendingAU.view bs q) hp AI G R d s m c LA LBL er -> dinv d -> mfSA 0 d0 d ->
  presFA AI G (winVA G) m0 m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.hinsA_postA lr hp AI G d m LA sp (frame FB lo mid sv) kind o q (zlength bs) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (slot,after) s' R' ms' ->
  preserved (tt,after) s' R' ms'.
 Proof.
  intros ctx fake inv di initial kept
    (orig & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & f0 & mx & dk & cx &
    E & fc & closed & cells & pres & chosen & killed & dk_ok & filed & di' & tail).
  exists orig,u0,u1,u2,b0,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fr,f0,mx,cx. split;[exact E|]. split;[exact fc|].
  split;[exact closed|]. split;[exact cells|]. split.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact kept|exact pres].
  - split;[|exact di']. change (mfSA (0+GzCloseM.GZCLOSE_TICKS_S) d0 after). eapply mf_transA;[exact initial| |lia|unfold GzCloseM.GZCLOSE_TICKS_S;lia].
      rewrite filed. apply FilingModel.filed;[pose proof (vw_cur _ (di_wf _ di));lia|].
      replace (FilingModel.cursor d) with (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d))
       by (unfold FilingModel.cursor,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA;destruct (d_fe d<=?d_pc d);reflexivity).
      exact killed.
 Qed.
End Outcome.
