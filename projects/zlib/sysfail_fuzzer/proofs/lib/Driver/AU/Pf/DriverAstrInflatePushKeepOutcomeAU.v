(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushKeepSupportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedOutcomeAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferOutcomeAU InflatePushKeepTrackerA.
Module Track := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepTrackerA.
Module Outcome := DriverAstrRetainedOutcomeAU.
Definition active pv (d:dstate AsanCtrl.aptr zt zobj) ps := pv mod 8=0 /\ exists j z ist,(j<16)%nat /\
  nth j ps 0=pv /\ h_p (nth j (d_h d) h_empty)=Some (ZO_inf z ist).

Lemma lift {rc:runConstT} F R d s m c pv : active pv d (pws c) -> MemInvAc lr hp AI F R d s m c ->
  MemInvAc (DriverAstrInflatePushKeepSupportAU.filed pv) hp AI F R d s m c.
Proof.
  intros (aligned & j & z & ist & small & word & stream)
    (la & lbl & err & cells & rel & wf & chain & scratch & heap & [(ha & library) string] & tail).
  exists la,lbl,err. do 6 (split;[assumption|]);split;[|exact tail].
  exists ha;split;[exact (conj library string)|eapply Track.of_selected;eassumption].
Qed.
Lemma forget {rc:runConstT} F R d s m c pv :
  MemInvAc (DriverAstrInflatePushKeepSupportAU.filed pv) hp AI F R d s m c -> MemInvAc lr hp AI F R d s m c.
Proof.
  intros (la & lbl & err & cells & rel & wf & chain & scratch & heap & (ha & library & _) & tail).
  exists la,lbl,err. do 6 (split;[assumption|]);split;[split;[exists ha;exact (proj1 library)|exact (proj2 library)]|exact tail].
Qed.
Section Retained.
 Context {rc:runConstT}.
 Variables (F:actxA) (FB:Z) (d0:dstate AsanCtrl.aptr zt zobj) (m0:mem) (lo mid:list BvBase.byte) (sv:list word).
 Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
 #[local] Abbreviation G := (arm_ctxA F FB).
 #[local] Abbreviation sp := (ac_s1 F).

 Variable old:Z.
 Definition post (r:unit*dstate AsanCtrl.aptr zt zobj) s R ms :=
  Outcome.preserved F FB d0 m0 lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s R ms /\
  exists c, MemInvAc (DriverAstrInflatePushKeepSupportAU.filed old) hp AI G R (snd r) s (ms_mem ms) c.
 Lemma complete d m LA kind (bs:list Z) o q slot after s' R' ms' :
  actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  dinv d -> mfSA 0 d0 d ->
  presFA AI G (winVA G) m0 m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.hinsA_postA (DriverAstrInflatePushKeepSupportAU.filed old) hp AI G d m LA sp (Outcome.frame FB lo mid sv) kind o q (zlength bs) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (slot,after) s' R' ms' ->
  post (tt,after) s' R' ms'.
 Proof.
  intros ctx fake di initial kept
    (orig & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & f0 & mx & dk & cx &
    E & fc & closed & cells & pres & chosen & killed & dk_ok & filed & di' & tail).
  split;[|exists cx;rewrite E;exact closed].
  exists orig,u0,u1,u2,b0,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fr,f0,mx,cx. split;[exact E|]. split;[exact fc|].
  split;[eapply forget;exact closed|]. split;[exact cells|]. split.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact kept|exact pres].
  - split;[|exact di']. change (mfSA (0+GzCloseM.GZCLOSE_TICKS_S) d0 after). eapply mf_transA;[exact initial| |lia|unfold GzCloseM.GZCLOSE_TICKS_S;lia].
      rewrite filed. apply FilingModel.filed;[pose proof (vw_cur _ (di_wf _ di));lia|].
      replace (FilingModel.cursor d) with (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d))
       by (unfold FilingModel.cursor,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA;destruct (d_fe d<=?d_pc d);reflexivity).
      exact killed.
 Qed.
End Retained.
