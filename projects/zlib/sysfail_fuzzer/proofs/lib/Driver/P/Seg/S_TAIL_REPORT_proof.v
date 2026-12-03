(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import note_siteGS report_siteGPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_TAIL_REPORT.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Local Ltac wzU := unfold MallocRep.wz, KLink.wz in *.

 
Lemma rw_cells_nilS : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Section TailReportProof.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LRF : LR_FRAME_lawS librep.
  Hypothesis LRV : LR_VM_lawS librep.
  Hypothesis TW : towrite_stmt.
  Hypothesis REPORT : report_siteGPS_stmt.

   
  Lemma spd_rangeS : forall F, sactx_ok F -> 0 <= ac_sp F - S_DS_FRAME <= 2^47.
  Proof using.
    intros F (_ & HLO & HST & HAB & HAB47 & _). pose proof (@ATOP_lo rc) as HA.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *. lia.
  Qed.

  Lemma S_TAIL_REPORT_E2_proof : S_TAIL_REPORT_E2_stmt librep hp.
  Proof using LRF LRV TW REPORT.
    unfold S_TAIL_REPORT_E2_stmt.
    intros F d st m c W rv P what p x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FR fc.
    cbv zeta. intros AOK MI A16 ROOM STR WL RV PB U8 P0 PE OB FRM.
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    pose proof (spd_rangeS F AOK) as SPB.
     
    eapply implM_evt; [| intros ms' HP; exact HP].
    unfold S_TAIL_E2. wzU.
    zstep.
    apply evt_done.
    eapply implM_post_evt.
    { eapply (REPORT librep hp LRF LRV TW F SPD d st m c what p W P rv []);
        [ exact AOK | exact MI | apply rw_cells_nilS; unfold SPD in *; lia
        | cbn [cells_size Z.of_nat]; unfold SPD in *; unfold S_DS_FRAME in *; lia
        | exact A16 | unfold SPD in *; lia | exact ROOM | exact STR | exact WL | exact RV | exact PB | exact U8 | exact P0
        | exact PE | exact OB | exact FRM ]. }
    intros [u d'] st' ms' PO. destruct u.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & -> & FRM'
                    & ED & MC & _ & PR & MU & WM).
     
    rewrite ret_pc_even by first [lia | reflexivity].
    wzU.
     
    zstep. zstep. zstep.
    apply evt_done. unfold tail_report_postS.
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [| exact (conj FRM' (conj ED (conj MC (conj PR (conj MU WM)))))].
    unfold S_DEPI, S_TAIL_RA. wzU. reflexivity.
  Qed.

  Lemma S_TAIL_REPORT_E1_proof : S_TAIL_REPORT_E1_stmt librep hp.
  Proof using LRF LRV TW REPORT.
    unfold S_TAIL_REPORT_E1_stmt.
    intros F d st m c W rv P what p x1 x5 x6 x7 x8 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FR fc.
    cbv zeta. intros AOK MI A16 ROOM STR WL RV PB U8 P0 PE OB FRM.
    eapply implM_evt; [| intros ms' HP; exact HP].
    unfold S_TAIL_E1. wzU.
     
    zstep. zstep.
    apply evt_done.
    pose proof (S_TAIL_REPORT_E2_proof F d st m c W rv P what p x1 x5 x6 x7 x8 (Z_to_bv 64 P) x15 x16 x17 x18 x19 x20 x21
                  x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK MI A16 ROOM STR WL RV PB U8 P0 PE OB FRM) as K.
    unfold S_TAIL_E2 in K. wzU. exact K.
  Qed.
End TailReportProof.
