(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFdFilingAU DriverAstrFinishAU DriverAstrNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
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
 DriverCloseDepthA SpillFrameAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RuntimeHandleA FdHandleAU FdSlotAU FdInsertAU BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FdPrintAU FdFilingAU FdOpenWalkAU GzipNoteAU GzipFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverDispatchA.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferContractAU.
Module W:=FdOpenWalkAU.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Section Report.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Local Notation kill := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
 Local Notation g := (fun F FB=>arm_ctxA F FB).
 Definition finish acc fb fd en :=
   bindD (znote psa_so set_so_psa (SU_A33_proof.fdopen_lineSU acc fb fd (if fd<?0 then en else 0)))
     (fun _ => if fd<?0 then retD DSL_LIBERR else bindD (dsl_hput DslZlib.Lz kill K_FD (Some (ZO_fd fd)) fd) (fun _=>retD DSL_OK)).
 Lemma report (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) F FB R (d0 d:DS) s m0 m c sv acc fb fd en
    (t0 t1 t2 a6 a7 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m ->
  dinv d -> 0<zlength (d_prog d) -> d_out_bytes d+239<2^63 -> d_alloc_n d+1+GzCloseM.GZCLOSE_TICKS_S<2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> frm0 fc ->
  mfSA 0 d0 d -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
  Z.of_N acc<3 -> 0<=fb<64 -> 0<=en<256 -> fd= -1 \/ FD_BASE<=fd<FD_BASE+NFD ->
  let seen:=if fd<?0 then en else 0 in let ret:=if fd<?0 then W.ret_bad else W.ret_good in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (finish acc fb fd en d) s
    (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
      arm_postSAU lr hp AI F FB 33%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' R' ms')
    (MS (arm_regsSAU F FB (wz RERRNO_A) (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz W.fmt)
        (wz (Z.of_N acc)) (wz fb) (wz fd) (wz seen) a6 a7 (wz fd) (wz fb) (wz (Z.of_N acc)) (wz (V_A F)) (wz (shadow_of RERRNO_A)) (wz (V_A F)) t3 t4 t5 t6)
      FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
 Proof.
  intros OK EQ BK LEN FP MC DF DK DI PL OB AT RSV RT FC MF0 PR0 AC FBITS ER RR seen ret.
  unfold finish. fold seen. pose proof (vw_cur _ (di_wf _ DI)) as PC.
  assert (FRANGE: -2^31<=fd<2^31) by (unfold FD_BASE,NFD in RR;lia).
  assert (DISPLAY:0<=seen<256) by (unfold seen;destruct (fd<?0);lia).
  eapply B.implMDA_bindD37.
  { eapply (DriverAstrNoteAU.note F FB R d s m c sv ret W.fmt SU_A33_proof.FMT_fdopenSU
     (SU_A33_proof.fdopen_lineSU acc fb fd seen) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FdPrintAU.args acc fb fd seen));
    [unfold ret;destruct (fd<?0);apply bv_eq;vm_compute;reflexivity|exact OK|exact EQ|exact BK|exact LEN|exact FP|exact MC|exact DF|exact DK|exact DI|lia
    |exact OB|exact FC|exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FdPrintAU.format|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FdPrintAU.arguments;lia|apply SU_A33_proof.line_fdopenSU;lia|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FdPrintAU.print_calls
    |apply SU_A33_proof.fdopen_lineSU_len;exact FBITS|apply SU_A33_proof.fdopen_lineSU_bytes;exact FBITS]. }
  cbv beta. intros [] dn sn Rn msn POST. cbn [fst snd] in POST.
  destruct POST as (grown & an & fn & mn & cn & regn & FCn & FPn & MCn & DFn & DKn & PR & MFn & DIn).
  destruct regn as (ran & u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & frn & ->).
  pose proof (B.presFA_trans37 AI _ _ _ _ _ PR0 PR) as PRn.
  pose proof (mf_transA 0 1 _ _ _ MF0 MFn ltac:(lia) ltac:(lia)) as MF.
  unfold ret. destruct (fd<?0) eqn:C.
  - apply (B.implMDA_run37 Rn _ (fun x:DS=>(DSL_LIBERR,x)));[intros;reflexivity|].
    unfold arm_regsSAU. apply W.return_error. apply ExecF.evtF_done.
    eapply (DriverAstrFinishAU.post 33%N F FB R Rn d0 dn sn m0 mn sv 1);[exact grown|exact FCn|unfold DSL_LIBERR;lia|now exists cn|exact DFn|exact DKn|exact PRn|exact MF|lia].
  - apply Z.ltb_ge in C. assert (FRD:FD_BASE<=fd<FD_BASE+NFD) by (destruct RR;lia).
    assert (RTn:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mn).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F FB) _ m mn RT PR).
      destruct MCn as (la & lb & er & minv);unfold MemInvAo in *;tauto. }
    eapply B.implMDA_bindD37.
    { apply B.implMDA_prefix37. unfold arm_regsSAU. eapply W.insert_args;[unfold FD_BASE,NFD in FRD;lia|]. apply ExecF.evtF_done.
      eapply (DriverAstrFdFilingAU.call resv native F FB Rn dn sn mn cn sv fd W.ret_hput);
        [exact OK|exact EQ|exact BK|exact LEN|exact FPn|exact MCn|exact DFn|exact DKn|exact DIn|rewrite (mf_progA _ _ _ MFn);exact PL
        |exact FRD|exact RTn|exact RSV|pose proof (mf_alloc_nA _ _ _ MFn);lia|unfold W.ret_hput;lia|reflexivity|apply bv_eq;vm_compute;reflexivity|exact FCn]. }
    cbv beta. intros slot dx sx Rx msx POSTx. cbn [fst snd] in POSTx.
    destruct POSTx as (grown' & ax & fx & mx & cx & regs & FCx & MCx & DFx & DKx & PRx & MFx & DIx).
    destruct regs as (rad & k0 & k1 & k2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & k3 & k4 & k5 & k6 & frx & ->).
    apply (B.implMDA_run37 Rx _ (fun x:DS=>(DSL_OK,x)));[intros;reflexivity|].
    unfold arm_regsSAU. apply W.return_ok. apply ExecF.evtF_done.
    eapply (DriverAstrFinishAU.post 33%N F FB R Rx d0 dx sx m0 mx sv 16);
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption|exact FCx|unfold DSL_OK;lia|now exists cx|exact DFx|exact DKx
      |eapply B.presFA_trans37;[exact PRn|exact PRx]|apply (mf_transA 1 15 _ _ _ MF MFx);lia|lia].
 Qed.
End Report.
