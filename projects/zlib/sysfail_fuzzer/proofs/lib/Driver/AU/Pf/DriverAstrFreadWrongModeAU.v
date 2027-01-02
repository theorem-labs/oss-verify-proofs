(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadCallAU DriverAstrFreadFinishAU DriverAstrFreadInertAU DriverAstrFreadOutputAU DriverAstrFreadReturnAU DriverAstrRepAU GzipFreadInertAU.
From Stdlib Require Import List ZArith Lia Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk RunConst MState PropExec ZBridge Image Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadFinishAU DriverAstrFreadReturnAU DriverAstrFreadOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFreadInertAU DriverAstrFreadCallAU GzipGetcCallerAU GzErrorCallAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU ArmGzLeafRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A04_cur.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation buf := AddrAUS.d_sc_io.
Local Notation what := (DslBytes.s "  data"%string).
Local Notation image := psegsAUS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:word->option byte) (c:vmc) (sv:list word).
Variables (idx:N) (e:DslState.handle zobj) (g:gzst) (p:Z) (overflow:bool) (size items:Z).
Local Notation shown n := (if overflow then 0 else n).
Theorem read a4 a5 a6 a7 rresult rerr t0 t1 t2 t3 t4 t5 t6 fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R -> length sv=13%nat ->
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d ->
  ShadowGzipHandle.source d c idx e g p -> frm0 fc -> gz_mode g<>GZ_READ -> DriverAstrFreadCallAU.spills F overflow size items m ->
  impl R (GzipFreadModel.read resv size items g d) s (DriverAstrFreadCallAU.returned F FB sv idx (DslState.h_n e) p overflow size items R d m)
    (MS (arm_regsSAU F FB (wz (FB+256)) (pc 0x3a6c) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz buf) (wz size)
      (wz items) (wz p) a4 a5 a6 a7 (wz (Z.b2z overflow)) (wz p) (wz (shown items)) (wz (shown size)) rerr rresult t3 t4 t5 t6) fr (wz AddrAUS.f_gzfread) fc None m (seg_rom image)).
Proof.
  intros ok sp block fp len mem (lo & mid & frame) fake inv src frm mode saved.
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem)) as ordinary.
  destruct (GzipFreadInertAU.native_frame F FB R d s m c idx e g p ok sp block fp ordinary inv src)
    as (mapping & represented & mem0 & st & geometry & footprint & below & shadow & blk & gzfp & lit & pl).
  unfold impl. rewrite GzipFreadModel.wrong_mode by exact mode. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
  unfold arm_regsSAU. eapply ExecF.evtF_cut.
  { eapply (GzRdOpsNrLeafPfAU.gzfread_nr_walkAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA) with (p:=p)(g:=g)(lo:=ac_lo F);
      try solve [exact pl|exact mode|exact represented|exact mem0|rewrite lit;assumption|rewrite lit;left;lia|right;exact (conj shadow gzfp)]. }
  intros ms (b4 & b5 & b6 & b7 & mm & -> & changed & mem' & stack' & writable).
  rewrite lit in changed,stack'. replace (ret_pc _) with (pc 0x3a6c) by (apply bv_eq;vm_compute;reflexivity).
  assert (changes:munch [(ac_s1 F-64,ac_s1 F)] m mm) by (intros x outside;apply changed;exact (proj1 outside)).
  apply ExecF.evtF_done. eapply (DriverAstrFreadInertAU.restore_state F FB R d s m c sv idx e g p overflow size items mm);
    try solve [eassumption|now exists lo,mid].
Qed.
End Call.
