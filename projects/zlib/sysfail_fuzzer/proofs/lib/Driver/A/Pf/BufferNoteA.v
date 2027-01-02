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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A54_cl SA_A37_proof SA_A37_tab_rng GzErrorCallA BufferSlotsA.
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
Section Buffer.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Lemma buffer_fmt : A_nsiteS.fmt_staticA SA37_FMT SU_A37_note.ZF_gz_buffer37 = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma arg_i (i : Z) : -2^31 <= i < 2^31 -> A_nsiteS.arg_staticA (wz i) (PA_i i).
  Proof. intros H. cbn [A_nsiteS.arg_staticA]. split; [exact H|]. rewrite Z_to_bv_unsigned. exact (SU_A37_note.mod64_mod32_37n i). Qed.

  Lemma buffer_note : ltac:(let T := type of (BufferSlotsA.body resv) in BufferSlotsA.premise 7%nat T).
  Proof.
    intros F FB RNG d0 d s m sv sel r g1 rcw t0 t1 t2 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           CTX ST RM SEL RR ER FRM.
    destruct CTX as (AOK & ESP & BK & F64 & LSV & RSV).
    destruct ST as (c & FPA & MC & (lo & mid & DF) & DK).
    destruct RM as (ROOM0 & GZR0 & MF & DI & CAP).
    destruct (ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & SM0 & SM3 & INF).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (sz := nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0).
    set (e := GzStateS.gz_err g1).
    destruct (SA_A37_tab_rng.tbl37_rangeA sel SEL) as (SZ & _ & LOW).
    change (0 <= sz <= 2^31) in SZ. 
    pose proof (SU_A37_note.gb37_line_len sz r e) as LL.
    assert (OB : d_out_bytes d + 239 < 2^63).
    { destruct ROOM0 as ((HPC & HAN & HOB) & _). destruct MF. unfold ARM_OUT_MAX, ARM_NOTES_MAX in HOB. lia. }
    assert (PCD : d_pc d <= d_fe d) by (destruct MF; lia).
    unfold SA_A37_proof.mNT37.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    { unfold arm_regsSA.
      eapply (note_call (arm_ctxA F FB) RNG d s m c SU_A37_note.ZF_gz_buffer37 (SU_A37_note.gb37_line sz r e)
                (SU_A37_note.gb37_args sz r e) SA37_FMT (ac_s1 F) []).
      - exact SITE.
      - exact FPA.
      - exact MC.
      - exact SM0.
      - exact SM3.
      - unfold arm_ctxA, push_fkA. cbn [ac_sp].
        unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.NOTE_STACK_A, SA_DS_FRAME in *. lia.
      - change (zlength (@nil word)) with 0. unfold arm_ctxA, push_fkA. cbn [ac_sp]. unfold SA_DS_FRAME in *. lia.
      - clear - A32 ESP. unfold SA_DS_FRAME in *. Z.div_mod_to_equations. lia.
      - cbn [u64s]. apply bytes_at_nil. unfold ARM_STACK_A, SA_DS_FRAME in *. lia.
      - exact buffer_fmt.
      - unfold SU_A37_note.gb37_args; cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA].
        split; [split; [lia|exact LOW]|]. split; [apply arg_i; exact RR|]. split; [apply arg_i; exact ER|exact I].
      - apply SU_A37_note.gb37_renders_args; lia.
      - apply SU_A37_note.gb37_fp_calls_args.
      - exact LL.
      - apply SU_A37_note.gb37_line_bytes.
      - exact OB.
      - exact FRM. }
     
    cbv beta. intros [u d'] s' RNG' ms' (FPK & PO).
    pose proof (ArmNoteRetSA.arm_note_retSA librep hp AI) as NR.
    unfold ArmNoteRetStmtSA.arm_note_ret_stmtSA in NR.
    destruct (NR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AOK ESP BK FPA FPK LSV DF DK PO)
      as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m'
          & EMS & FRM' & ED & MC' & DF' & DK' & PR' & FPA').
    cbn [fst snd] in ED, MC' |- *.
    assert (RP : ret_pc (wz SA37_RET_NOTE) = wz SA37_RET_NOTE) by (apply bv_eq; vm_compute; reflexivity).
    rewrite RP in EMS.
    unfold SA_A37_proof.nt_post37. split; [exact FPK|].
    exists b0, fc', m'.
    split.
    { unfold SA_A37_proof.ret37.
      exists (wz SA37_RET_NOTE), u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR'. exact EMS. }
    split; [exact FRM'|].
    split.
    { eexists. split; [exact FPA'|]. split; [exact MC'|]. split; [exists lo, mid; exact DF'| exact DK']. }
    split; [exact PR'|].
    rewrite ED.
    split; [exact ROOM0|]. split; [exact GZR0|]. split.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA 0 1 d0 d _ MF
               (ArmNoteRetSA.mf_vnoteA _ d (proj2 LL) (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL)) PCD)
               ltac:(lia) ltac:(lia)).
    - split; [|exact CAP]. apply ArmNoteRetSA.dinv_vnoteA; [split; [exact (Z.le_trans 0 1 _ ltac:(lia) (proj1 LL))| exact (proj2 LL)]| exact OB| exact DI].
  Qed.
End Buffer.
