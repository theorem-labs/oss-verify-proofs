(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_def_tail_stmtOSU_proof.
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
Module Words := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_def_tail_stmtOSU_proof.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel DeflateNewLine.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require U_zlinesD.
Section Print.
Context {rc:runConstT}.
Variable rep : mem -> DS -> list Z -> list (AsanCtrl.aptr*Z*Z) -> list (AsanCtrl.aptr*Z*Z) -> Prop.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (lv wb ml st pl ret:Z) (ra t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (FR:bvmap 5 word) (fc:bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation line := (DeflateNewModel.line lv wb ml st pl ret).
Theorem call : Note.note_siteA_stmt rep hp AI -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> fpA F R ->
  MemInvAc rep hp AI G R d s m c -> frm0 fc -> d_out_bytes d+239<2^63 ->
  -2^31<=lv<2^31 -> -2^31<=wb<2^31 -> -2^31<=ml<2^31 -> -2^31<=st<2^31 -> -2^31<=pl<2^31 -> -2^31<=ret<2^31 ->
  ImplA.implMDA R (znote psa_so set_so_psa line d) s
    (fun r s' R' ms' => AFpZone.fpk (ac_L F) R R' /\ Note.note_postA rep hp AI G d c line m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' R' ms')
    (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz (V_A F)) (wz 0x22720)
       (wz lv) (wz wb) (wz ml) (wz st) (wz pl) (wz ret) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)).
Proof.
 intros write ctx top fake fp inv fc0 room lvr wbr mlr str plr rcr.
 destruct (arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
 pose proof ctx as (align & low & depth & height & ceil & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. pose proof (@ATOP_lo rc).
 eapply (write G R d s m c Printf_zfmts.ZF_def_new_lvl line [Note.PL.PA_i lv;Note.PL.PA_i wb;Note.PL.PA_i ml;Note.PL.PA_i st;Note.PL.PA_i pl;Note.PL.PA_i ret] 0x22720 sp []);
    first [exact site|exact fp|exact inv|exact free0|exact free3|exact fc0|exact room|apply DeflateNewLine.length_bound|apply DeflateNewLine.bytes|idtac].
  - change (ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=sp). unfold ARM_STACK_A,Note.NOTE_STACK_A;lia.
  - change (sp+8*0<=ac_sp F-32);lia.
  - Z.div_mod_to_equations;lia.
  - apply Mem.bytes_at_nil;lia.
  - vm_compute;reflexivity.
  - cbn [Note.args_staticA app]. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I)))))). all: cbn [Note.arg_staticA];
     split;[lia|rewrite Z_to_bv_unsigned;change (bv_modulus 64) with (2^64);apply Words.mod64_mod32_WO].
  - apply U_zlinesD.zline_def_new;assumption.
  - vm_compute;reflexivity.
Qed.
End Print.
