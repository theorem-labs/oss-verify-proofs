(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCloseSiteAU DriverAstrRuntimeHandleAU DriverAstrStreamInsertionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_inf_tail_stmtOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA A_wdsegA A_nsiteS A_nsiteA PendingStreamA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AcquireReturnA RuntimeInsertionA DriverCloseDepthA DriverCloseSiteA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RuntimeHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteA.
Module Words := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_inf_tail_stmtOSU_proof.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section File.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:ExecF.footprint) (s:PStateA) (d:DS) (m:mem) (c:vmc).
Variables (LA LBL:list (AsanCtrl.aptr*Z*Z)) (er:word) (frame:list cell).
Variables (z:ZIface.zstrm) (ds:InflateState.inflate_state) (nb:list (N*(AsanCtrl.aptr*Z))).
Variables (hn q wb:Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F + -64).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation n := (wb + 64).
#[local] Abbreviation o := (ZO_inf z ds).
#[local] Abbreviation rep := (DriverAstrStreamLawsAU.pending o q n nb).
#[local] Abbreviation LR := (DriverAstrRepAU.rep).
#[local] Abbreviation ret := (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wantinfWA.A_WI_RET_HPUT).
#[local] Abbreviation killD := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
Definition entry := MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz hn) (wz q) a0 a1 a2 a3 a4 a5 a6 a7
    (wz V) (wz wb) (wz 0) (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wantinfWA.A_WI_RET_NOTE)) fc None m (seg_rom psegsAUS).
Definition post r s' R' ms' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
  RuntimeInsertionA.hinsA_postA LR hp AI G d m LA sp frame 4 o q n ret (wz hn) (wz q)
    (wz V) (wz n) (wz 0) (wz SHB) s6 s7 s8 s9 s10 s11 r s' R' ms'.
Theorem call (native:DriverCloseSiteA.close_spec resv) : actx_okA F -> ac_sp F = ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  fpA F R -> MemInvAo rep hp AI G R d s m c LA LBL er -> ArmSpecSA.dinv d -> 0 < zlength (d_prog d) ->
  rw_cells psegsAUS m sp frame -> sp+Z.of_nat (cells_size frame)=ac_sp F -> 0 < q < 2^64 -> 0<=n<2^64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.LOCALE_OK_SAU m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  d_alloc_n d + GzCloseM.GZCLOSE_TICKS_S < 2^31 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (DslPrimD.dsl_hput DslZlib.Lz killD 4 (Some o) n d) s post entry.
Proof.
  intros ctx top fake fp inv di prog cells size ptr range loc kit reserved ticks f0.
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site. pose proof ctx as (align & _).
  unfold SAU_DS_FRAME in top. unfold entry. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  replace (ret_pc (wz A_wantinfWA.A_WI_RET_NOTE)) with (wz A_wantinfWA.A_WI_RET_NOTE) by (apply bv_eq;vm_compute;reflexivity).
  eapply A_wantinfWA.wi_putA. apply ExecF.evtF_done. unfold post.
  eapply (DriverAstrRuntimeHandleAU.insert_handle resv DriverCloseDepthA.depth rep G R d s m c LA LBL er 4 o q n sp frame);
    first [exact (DriverAstrStreamInsertionAU.laws resv DriverCloseDepthA.depth (DriverAstrCloseSiteAU.fixed resv native) o q n nb ptr)|exact site|exact fp|exact inv|exact di|exact prog|exact cells|exact size|exact loc|exact kit|exact reserved|exact ticks|exact f0|exact range|reflexivity|idtac].
  - change (sp<=ac_sp F-32);lia.
  - Z.div_mod_to_equations;lia.
  - change (ac_sp F-131072+Z.max OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.KILL_STACK_SAU DriverCloseDepthA.depth+64<=sp).
    change (Z.max OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.KILL_STACK_SAU DriverCloseDepthA.depth) with 49152. lia.
  - discriminate.
  - intros bytes [E|E];discriminate.
Qed.
End File.
