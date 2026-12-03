(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require H_wantdefP P_vnote P_mut_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_def_tail_stmtOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_WD_NOTED : Z := (addr! (AddrPS.f_want_def + 0x264)).    
Definition P_WD_PUT : Z := (addr! (AddrPS.f_want_def + 0x2b4)).      
Definition P_FMT_WD : Z := AddrPS.a_want_def_2.                       

 
Lemma wdP_ai : forall (Q : machine_state -> Prop) (SP vA level wb ml st0 : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 P_WD_NOTED) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P_FMT_WD) (Z_to_bv 64 level) (Z_to_bv 64 wb)
                   (Z_to_bv 64 ml) (Z_to_bv 64 st0) rc x17 (Z_to_bv 64 vA) (Z_to_bv 64 level) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0) rc
                   x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_vnote.P_DSL_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) (Z_to_bv 64 level) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 want_def_tail_stmtOS.S_WD_RET_INIT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold P_WD_NOTED, want_def_tail_stmtOS.S_WD_RET_INIT, P_vnote.P_DSL_NOTE, P_FMT_WD in *.
   
  do 10 zstep. exact K.
Qed.

 
Lemma wdP_noted_ok : forall (Q : machine_state -> Prop) (SP vA wb pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 P_WD_PUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 vA) (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 (wb + 64))
                   x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 (wb + 64)) (Z_to_bv 64 wb) x21 x22 (Z_to_bv 64 0) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_mut_lib.P_DSL_HPUT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) x19 (Z_to_bv 64 wb) x21 x22 (Z_to_bv 64 0) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_NOTED) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold P_WD_NOTED, P_WD_PUT, P_mut_lib.P_DSL_HPUT in *.
   
  zstep. br_t B0. try clear B0. do 6 zstep.
  exact K.
Qed.

 
Lemma wdP_noted_fail : forall (Q : machine_state -> Prop) (SP : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  bv_unsigned rc <> 0 ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 rc x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 H_wantdefP.P_WD_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 rc x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_NOTED) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC K. unfold P_WD_NOTED, H_wantdefP.P_WD_EXIT in *.
   
  zstep. br_f B0. try clear B0. zstep. exact K.
Qed.

 
Lemma wdP_put0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 H_wantdefP.P_WD_EXIT) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_PUT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold P_WD_PUT, H_wantdefP.P_WD_EXIT in *.
  zstep. br_f B0. try clear B0. zstep. exact K.
Qed.

 
Lemma wdP_putN : forall (Q : machine_state -> Prop) (hn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  1 <= hn < 2^64 ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 H_wantdefP.P_WD_STORE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_PUT) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros HN K. unfold P_WD_PUT, H_wantdefP.P_WD_STORE in *.
  zstep. br_t B0. try clear B0. exact K.
Qed.
