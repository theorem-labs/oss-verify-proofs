(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFileReadPrintAU DriverAstrFinishAU DriverAstrRetainedKeepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileReadPrintAU FileReadWalkAU BufferKeepAU BufferOutcomeAU BufferContractAU GzipFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FileReadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferContractAU.
Module W:=FileReadWalkAU.
Local Notation pc ofs := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+ofs)) (only parsing).
Local Notation P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_file.
Local Notation cap := (Z.of_N DslZlibS.FILE_GET_MAX).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Section Filing.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Definition body p z kind bs :=
  bindD (FileReadModel.note30SA p z) (fun _=>
  bindD (FileReadModel.report30SA bs) (fun _=>
  bindD (ZArmsD.keep_capD (amallocD resv) afreeD kind DslZlibS.FILE_GET_MAX bs) (fun _=>retD DSL_OK))).
 Theorem run (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) F FB R (d0 d:DS) s m0 m c sv p z kind bs
    (t0 t1 t2 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> List.length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  dinv d -> 0<zlength(d_prog d) -> d_out_bytes d+478<2^63 -> d_alloc_n d+2+GzCloseM.GZCLOSE_TICKS_S<2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> frm0 fc ->
  mfSA 0 d0 d -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
  -2^31<=p<2^31 -> 0<=z<2^64 -> kind=DslZlib.K_RAW \/ kind=DslZlib.K_ZBUF -> Forall (fun b=>0<=b<256) bs ->
  0<=zlength bs<=cap -> bytes_at psegsAUS m P (to_bytes bs) -> s11=W.vm11 F ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (body p z kind bs d) s
    (fun r sx Rx ms=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ arm_postSAU lr hp AI F FB 30%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r sx Rx ms)
    (MS (arm_regsSAU F FB (wz kind) (wz (pc 0x2414)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d___str__83)
      (wz p) (wz z) a4 a5 a6 a7 (wz P) (wz (zlength bs)) (wz p) s9 s10 s11 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
 Proof.
  intros OK EQ BK LEN FP MC DF DK DI PG OUT ALLOC RSV RT FC MF0 PR0 PB SZ KINDS B8 BS DATA VM.
  unfold body. eapply B.implMDA_bindD37.
  { eapply DriverAstrFileReadPrintAU.note;first [exact OK|exact EQ|exact BK|exact LEN|exact FP|exact MC|exact DF|exact DK|exact DI|exact BS|exact DATA|exact FC|exact PB|exact SZ|lia]. }
  cbv beta;intros [] dn sn Rn msn (POST & DATA1). cbn [fst snd] in POST.
  destruct POST as (grow1 & an & fn & mn & cn & rn & FCn & FPn & MCn & DFn & DKn & PR1 & MF1 & DIn).
  destruct rn as (ran & n0 & n1 & n2 & n11 & n12 & n13 & n14 & n15 & n16 & n17 & n3 & n4 & n5 & n6 & frn & ->).
  assert (OUT1:d_out_bytes dn+239<2^63) by (pose proof (mf_out_bytesA _ _ _ MF1);lia).
  eapply B.implMDA_bindD37.
  { apply B.implMDA_prefix37. eapply ExecF.evtF_cut;[eapply W.note_to_report30SA;exact VM|]. intros ms <-. apply ExecF.evtF_done.
    eapply DriverAstrFileReadPrintAU.report;first [exact OK|exact EQ|exact BK|exact LEN|exact FPn|exact MCn|exact DFn|exact DKn|exact DIn|exact OUT1|exact BS|exact DATA1|exact FCn|exact B8]. }
  cbv beta;intros [] dk sk Rk msk (POST & DATA2). cbn [fst snd] in POST.
  destruct POST as (grow2 & ak & fk & mk & ck & rk & FCk & FPk & MCk & (lo & mid & DFk) & DKk & PR2 & MF2 & DIk).
  destruct rk as (rak & k0 & k1 & k2 & k11 & k12 & k13 & k14 & k15 & k16 & k17 & k3 & k4 & k5 & k6 & frk & ->).
  pose proof (B.presFA_trans37 AI _ _ _ _ _ PR1 PR2) as PR.
  assert (RTk:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mk) by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F FB) _ m mk RT PR);destruct MCk as (la & lb & er & inv);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in inv;tauto).
  eapply B.implMDA_bindD37.
  { apply B.implMDA_prefix37. eapply ExecF.evtF_cut;[eapply W.report_to_keep_cap30SA;exact VM|]. intros ms <-. apply ExecF.evtF_done.
    unfold arm_regsSAU. eapply (DriverAstrRetainedKeepAU.run true resv F FB Rk sk dk mk ck kind bs lo mid sv);first [exact native|exact OK|exact EQ|exact BK|exact LEN|exact FPk|exact MCk|exact DIk|
     rewrite (mf_progA _ _ _ MF2),(mf_progA _ _ _ MF1);exact PG|exact DFk|exact DKk|change (zlength bs<=65536);change cap with 16384 in BS;lia|exact DATA2|
     exact KINDS|exact B8|exact RTk|exact RSV|pose proof (mf_alloc_nA _ _ _ MF2);pose proof (mf_alloc_nA _ _ _ MF1);lia|reflexivity|exact FCk]. }
  cbv beta;intros [] dx sx Rx msx (grow3 & ra & v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & frx & fx & mx & cx &
   -> & FCx & MCx & DFx & DKx & PR3 & MF3 & DIx). cbn [fst snd] in *.
  rewrite (ret_pc_even (pc 0x2440)) by (vm_compute;repeat split;congruence).
  apply (B.implMDA_run37 Rx _ (fun state:DS=>(DSL_OK,state)));[intros;reflexivity|].
  eapply ExecF.evtF_cut;[eapply W.keep_cap_to_exit30SA|]. intros ms <-. apply ExecF.evtF_done.
  eapply (DriverAstrFinishAU.post 30%N F FB R Rx d0 dx sx m0 mx sv 17).
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact grow1|];eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption.
  - exact FCx.
  - unfold DSL_OK;lia.
  - now exists cx.
  - now exists lo,mid.
  - exact DKx.
  - eapply B.presFA_trans37;[exact PR0|];eapply B.presFA_trans37;[exact PR|exact PR3].
  - apply (mf_transA 2 15 d0 dk dx);[apply (mf_transA 1 1 d0 dn dk);[apply (mf_transA 0 1 d0 d dn);[exact MF0|exact MF1|lia|lia]|exact MF2|lia|lia]|exact MF3|lia|lia].
  - lia.
 Qed.
End Filing.
