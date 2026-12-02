(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverSlotsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst PropExec MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzReadM GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS SysState GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition read (v:N) g := ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (fun hk=>
  let fuel:=GzReadM.GZ_RD_FUEL in
  let sfuel:=GzRdSFuel.GZ_RD_SFUEL g in
  if (v=?0)%N then GzRdOpsM.gzgetc_macro_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
         (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel sfuel fuel g
  else GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
         (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel sfuel fuel g).
Definition after F FB R (d:DS) m sv idx n p bit (x:(Z*gzst)*DS) s' R' ms :=
  let '(val,g',dr):=x in let filed:=SA_A37_proof.hs37 idx n g' dr in
  exists k c' m' fy fr' (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6:word),
    ms=MS (arm_regsSAU F FB (wz bit) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz p) (wz val) s8 (wz (V_A F)) s10 s11 t3 t4 t5 t6) fr' (pc 0x3954) fy None m' (seg_rom image) /\
    frm0 fy /\ -2^31<=val<2^31 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\ MemInvAc lr hp AI (arm_ctxA F FB) R' filed s' m' c' /\
    (exists lo mid,dframeA F FB lo mid sv m') /\ dfkA FB m' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\
    ArmKitPA.mfSA k d filed /\ 0<=k<64 /\ dinv filed /\ DslState.h_p (DslBytes.nthN idx (d_h filed) DslState.h_empty)=Some (ZO_gz g') /\
    DslBytes.nthN idx (pws c') 0=p.
Definition call_with (scope:SysState.sysS->list (DslState.handle zobj)->Prop) := forall F FB R (d:DS) s m (c:vmc) sv idx e g p bit
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverSlotsA.slot F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  dinv d -> d_pc d<=d_fe d -> d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> 0<=bit<2 -> SA_A37_proof.src37 d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> scope (zt_sys (d_t d)) (d_h d) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  impl R (read (Z.to_N bit) g d) s (after F FB R d m sv idx (DslState.h_n e) p bit)
    (MS (arm_regsSAU F FB (wz bit) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      (wz p) s7 s8 s9 (wz ShadowA.SHB) (wz (V_A F)) t3 t4 t5 t6) fr (pc (if bit=?0 then 0x17d8 else 0x314c)) fc None m (seg_rom image)).
Definition capped s := SysState.sysm_file_size s<=SysState.FILE_MAX.
Definition read_file s := capped s /\ SysAbsentOk.sys_absent_ok s.
End Call.
