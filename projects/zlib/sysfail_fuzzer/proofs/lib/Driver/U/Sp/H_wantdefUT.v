(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_WD_RET_INIT_U : Z := (addr! (AddrUS.f_want_def + 0x190)).   
Definition P_WD_NOTED : Z := (addr! (AddrUS.f_want_def + 0x1b8)).    
Definition P_WD_PUT : Z := (addr! (AddrUS.f_want_def + 0x208)).      
Definition P_WD_EXIT_U : Z := (addr! (AddrUS.f_want_def + 0x1c0)).   
Definition P_WD_STORE_U : Z := (addr! (AddrUS.f_want_def + 0x58)).   
Definition P_FMT_WD : Z := AddrUS.a_want_def_3.                       
Definition P_DSL_NOTE_U : Z := AddrUS.f_dsl_note.
Definition P_DSL_HPUT_U : Z := AddrUS.f_dsl_hput.

 
Lemma wdP_ai : forall (Q : machine_state -> Prop) (SP vA level wb ml st0 : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 P_WD_NOTED) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P_FMT_WD) (Z_to_bv 64 level) (Z_to_bv 64 wb)
                   (Z_to_bv 64 ml) (Z_to_bv 64 st0) rc x17 (Z_to_bv 64 vA) (Z_to_bv 64 wb) (Z_to_bv 64 level) (Z_to_bv 64 ml) (Z_to_bv 64 st0) rc
                   x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_NOTE_U) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) (Z_to_bv 64 wb) (Z_to_bv 64 level) (Z_to_bv 64 ml) (Z_to_bv 64 st0) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_RET_INIT_U) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold P_WD_NOTED, P_WD_RET_INIT_U, P_DSL_NOTE_U, P_FMT_WD in *.
   
  do 10 zstep. exact K.
Qed.

 
Lemma wdP_noted_ok : forall (Q : machine_state -> Prop) (SP vA wb pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 P_WD_PUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 vA) (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 (wb + 64))
                   x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 (wb + 64)) x20 x21 x22 (Z_to_bv 64 0) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_HPUT_U) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) (Z_to_bv 64 wb) x20 x21 x22 (Z_to_bv 64 0) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_NOTED) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold P_WD_NOTED, P_WD_PUT, P_DSL_HPUT_U in *.
   
  zstep. br_t B0. try clear B0. do 6 zstep.
  exact K.
Qed.

 
Lemma wdP_noted_fail : forall (Q : machine_state -> Prop) (SP : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  bv_unsigned rc <> 0 ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 rc x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_EXIT_U) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 rc x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_NOTED) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RC K. unfold P_WD_NOTED, P_WD_EXIT_U in *.
   
  zstep. br_f B0. try clear B0. zstep. exact K.
Qed.

 
Lemma wdP_put0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_EXIT_U) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_PUT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold P_WD_PUT, P_WD_EXIT_U in *.
  zstep. br_t B0. try clear B0. exact K.
Qed.

 
Lemma wdP_putN : forall (Q : machine_state -> Prop) (hn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  1 <= hn < 2^64 -> hn mod 8 = 0 ->
  (forall y10 : word,
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 y10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_WD_STORE_U) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_PUT) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros HN A8 K. unfold P_WD_PUT, P_WD_STORE_U in *.
  zstep. br_f B0. try clear B0.
  zstep. rewrite (land7_mod8 hn) by lia.
  zstep. br_t B1. try clear B1. apply K.
Qed.
