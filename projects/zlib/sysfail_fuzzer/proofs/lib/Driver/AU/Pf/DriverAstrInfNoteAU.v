(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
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
Theorem note_pending {rc:runConstT} o pv n nb : Note.note_siteA_stmt (DriverAstrStreamLawsAU.pending o pv n nb) hp AI.
Proof. apply Native.note_siteA;first [exact (DriverAstrStreamLawsAU.pending_frame o pv n nb)|exact (DriverAstrStreamLawsAU.pending_vm o pv n nb)|solve [CoreCallsAU.note_laws]|CoreCallsAU.operation_cell]. Qed.
Theorem note_fixed {rc:runConstT} HA : Note.note_siteA_stmt (DriverAstrStreamLawsAU.fixed HA) hp AI.
Proof. apply Native.note_siteA;first [exact (DriverAstrStreamLawsAU.fixed_frame HA)|exact (DriverAstrStreamLawsAU.fixed_vm HA)|solve [CoreCallsAU.note_laws]|CoreCallsAU.operation_cell]. Qed.
Section Print.
Context {rc:runConstT}.
Variable rep : mem -> DS -> list Z -> list (AsanCtrl.aptr*Z*Z) -> list (AsanCtrl.aptr*Z*Z) -> Prop.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (s:PStateA) (d:DS) (m:mem) (c:vmc).
Variables (hn q wb ret:Z) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation sp := (ac_s1 F + -64).
#[local] Abbreviation line := (Words.wi_lineO wb ret).
#[local] Abbreviation saved_k := (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wantinfWA.A_WI_RET_NOTE).
Definition entry := MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz hn) (wz q) (wz ret) a1 a2 a3 a4 a5 a6 a7
  (wz V) (wz wb) s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR
  (ret_pc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wantinfWA.A_WI_RET_I2)) fc None m (seg_rom psegsAUS).
Definition post r s' R' ms' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
  Note.note_postA rep hp AI G d c line m sp saved_k (wz hn) (wz q) (wz V) (wz wb) (wz ret) (wz SHB) s6 s7 s8 s9 s10 s11 r s' R' ms'.
Theorem call : Note.note_siteA_stmt rep hp AI -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
  MemInvAc rep hp AI G R d s m c -> frm0 fc -> d_out_bytes d + 239 < 2^63 ->
  -2^31<=wb<2^31 -> -2^31<=ret<2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (znote psa_so set_so_psa line d) s post entry.
Proof.
  intros write ctx top fake fp inv fc0 room wbr rcr. destruct (arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
  pose proof ctx as (align & low & depth & height & ceil & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. pose proof (@ATOP_lo rc).
  unfold entry. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  replace (ret_pc (wz A_wantinfWA.A_WI_RET_I2)) with (wz A_wantinfWA.A_WI_RET_I2) by (apply bv_eq;vm_compute;reflexivity).
  eapply A_wantinfWA.wi_noteA. apply ExecF.evtF_done. unfold post.
  eapply (write G R d s m c Printf_zfmts.ZF_want_inf_wb line [Note.PL.PA_i wb;Note.PL.PA_i ret] A_wantinfWA.A_WI_FMT sp []);
    first [exact site|exact fp|exact inv|exact free0|exact free3|exact fc0|exact room|apply Words.wi_lineO_len|apply Words.wi_lineO_bytes|idtac].
  - change (ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=sp). unfold ARM_STACK_A,Note.NOTE_STACK_A;lia.
  - change (sp+8*0<=ac_sp F-32);lia.
  - Z.div_mod_to_equations;lia.
  - apply Mem.bytes_at_nil;lia.
  - vm_compute;reflexivity.
  - cbn [Note.args_staticA app]. refine (conj _ (conj _ I)). all: cbn [Note.arg_staticA];
     split;[lia|rewrite Z_to_bv_unsigned;change (bv_modulus 64) with (2^64);apply Words.mod64_mod32_IO].
  - apply Words.zline_want_infO;assumption.
  - vm_compute;reflexivity.
Qed.
End Print.
