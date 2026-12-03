(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRdOpsM GzReadFuel StrError GzErrorS GzRdSFuel GzReadM
   GzBoundS SysState SysAbsentOk GzipUngetcOperation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Module W := SAU_A42_walk.
Module FP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Section Site.
Context {rc:runConstT}.
Definition push resv ch g := ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0
  (fun hk=>GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL) hk (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch g).
Definition after F FB R (d:DS) m (sv:list word) idx number p ch s9 s10
    (res:(Z*gzst)*DS) (sx:PStateA) (Rx:ExecF.footprint) (ms:machine_state) :=
  let '((r,g'),dx):=res in let filed:=GzipUngetcOperation.filed dx idx number g' in
  exists k cx mx fc fr ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6,
    ms=MS (arm_regsSAU F FB (wz (FB+224)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7
        (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz W.SA42_RET_UNG) fc None mx (seg_rom psegsAUS) /\
    frm0 fc /\ -2^31<=r<2^31 /\ FP.fpk (ac_L F) R Rx /\ fpA F Rx /\
    MemInvAc lr hp AI (arm_ctxA F FB) Rx filed sx mx cx /\ (exists lo mid,dframeA F FB lo mid sv mx) /\ dfkA FB mx /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ ArmKitPA.mfSA k d filed /\ 0<=k<64 /\ dinv filed /\
    DslBytes.nthN idx (pws cx) 0=p.
Definition call resv (cases:Z->gzst->Prop) := forall F FB R (d:DS) s m c sv idx e g p ch
   (t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> SA_A37_proof.src37 d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  cases ch g ->
  impl R (push resv ch g d) s (after F FB R d m sv idx (DslState.h_n e) p ch s9 s10)
    (MS (arm_regsSAU F FB (wz (FB+224)) (wz W.SA42_RET_UNG) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
      (wz ch) (wz p) a2 a3 a4 a5 a6 a7 (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
      fr (wz AddrAUS.f_gzungetc) fc None m (seg_rom psegsAUS)).
End Site.
