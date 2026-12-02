(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS ArmKit25SA AFpZoneSA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hget0_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A54_cl SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA SA_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzEntA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SlotOutputA ErrnoSlotA GzipNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MessageStringA SlotNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require WriteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_rkzsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Section Report.
 Context {rc:runConstT}.
 Lemma report F FB RNG (d:DS) (s:PStateA) m c (sv:list word) off sb w ret tag P rv what str
      (rcw t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) FR fc :
    ret_pc (wz ret)=wz ret -> actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> ABase.ablk FB (FB+1024) ->
    length sv=13%nat -> off mod 8=0 -> ArmLocalKitSA.slot_okA off 4 (off/8) 1 ->
    ErrnoSlotA.at_slot F FB RNG d s c sv off m sb w -> dinv d -> d_pc d<=d_fe d -> d_out_bytes d+239<2^63 ->
    A_nsiteS.strs_hasA tag what=true -> (length what<=64)%nat -> -2^31<=rv<2^31 -> frm0 fc -> MessageStringA.string_data RNG m P str ->
    ImplA.implMDA RNG (zreport psa_so set_so_psa what rv str d) s
      (fun x s' RNG' ms'=>SlotNoteA.post F FB RNG d s m sv ret rcw s6 s7 s8 s9 s10 s11 off sb w c
        (firstn 239 (report_line what rv str)) (snd x) s' RNG' ms')
      (MS (arm_regsSA F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz tag)
        (wz rv) (wz P) (wz (zlength str)) a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAS.f_dsl_report) fc None m (seg_rom psegsAS)).
 Proof.
    intros RPC AOK ESP BK LSV O8 SLOT ES DI PCD OB TAG LL RV FRM (P0 & BY & slack & BA & PAD & TOP & SHZ & WIN & RSTR & SR).
    pose proof ES as (FP & MC & _). destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & SF0 & SF3 & _).
    pose proof AOK as (A32 & LO & DEPTH & AB & HI & _). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (NN:0<=zlength str /\ 0<=zlength slack) by (unfold zlength;lia).
    eapply ImplAKit.implMDA_mono.
    { unfold arm_regsSA. eapply (report_call (arm_ctxA F FB) RNG d s m c what str tag P rv (ac_s1 F));
       try eassumption;cbn [arm_ctxA push_fkA ac_sp ac_lo].
      - unfold ARM_STACK_A,A_nsiteS.NOTE_STACK_A,SA_DS_FRAME in *;lia.
      - unfold SA_DS_FRAME in ESP;lia.
      - unfold SA_DS_FRAME in ESP;Z.div_mod_to_equations;lia.
      - eapply Forall_impl;[|exact BY];cbn;intros;lia.
      - exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BA)).
      - lia.
      - unfold ATOP_MAX in AH;lia.
      - left;lia.
      - intros _. eapply ExecF.rng_sub;[exact RSTR|lia|lia].
      - intros H. unfold CalleeF6a.win_shad_rng in SR. eapply ExecF.rng_sub;[exact SR| |].
        all: unfold shad,ASHOFF,shadow_of,SHB,nshz;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;try rewrite Z2Nat.id by (Z.div_mod_to_equations;lia);Z.div_mod_to_equations;lia.
      - intros H. eapply WriteKitA.wk_shz_sub;[| | | | |exact SHZ];unfold ATOP_MAX in AH;lia. }
    cbv beta. intros [u d'] s' RNG' ms' (FPK & PO).
    eapply SlotNoteA.after;try eassumption;unfold zlength;rewrite length_firstn;lia.
 Qed.
End Report.
