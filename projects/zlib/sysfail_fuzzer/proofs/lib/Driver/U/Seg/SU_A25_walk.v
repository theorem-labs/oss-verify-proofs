(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition SU_E_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0xe54)).         
Definition SU_E_RET_FLAG : Z := (addr! (AddrUS.f_dsl_step + 0xe5c)).      
Definition SU_E_RET_HDROP : Z := (addr! (AddrUS.f_dsl_step + 0xe70)).     
Definition SU_E_RET_NOTE : Z := (addr! (AddrUS.f_dsl_step + 0x245c)).     
Definition SU_E_FLAG : Z := AddrUS.f_dsl_flag.
Definition SU_E_HDROP : Z := AddrUS.f_dsl_hdrop.
Definition SU_E_NOTE : Z := AddrUS.f_dsl_note.
Definition SU_FMT_END : Z := AddrUS.a_dsl_step_65.    
Definition SU_STR_DEF : Z := AddrUS.a_dsl_step_26.    
Definition SU_STR_INF : Z := AddrUS.a_dsl_step_64.    
 
Definition kind25U (w : Z) : Z := if w =? 0 then 4 else 3.
Definition str25SU (w : Z) : Z := if w =? 0 then SU_STR_INF else SU_STR_DEF.

Lemma SU_E_ENTRY_arm : SU_E_ENTRY = SU_ARM_ENTRY 25.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Lemma su25_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_E_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_E_FLAG) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_E_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K. unfold SU_E_ENTRY, SU_E_RET_FLAG, SU_E_FLAG in *.
   
  zstep. zstep. exact K.
Qed.

 
 
 
Lemma su25_s1 : forall (Q : machine_state -> Prop) (w : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  w = 0 \/ w = 1 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_E_RET_HDROP) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 (kind25U w)) x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 w) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_E_HDROP) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 w) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_E_RET_FLAG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros W K. unfold SU_E_RET_FLAG, SU_E_RET_HDROP, SU_E_HDROP, kind25U in *.
   
  destruct W as [-> | ->]; cbn [Z.eqb] in K; zstep; zstep; zstep; zstep; zstep; exact K.
Qed.

 
 
 
Lemma su25_s2 : forall (Q : machine_state -> Prop) (w r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  w = 0 \/ w = 1 -> r = 0 \/ r = 1 ->
  evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_E_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x8 (Z_to_bv 64 SU_FMT_END)
                   (Z_to_bv 64 (str25SU w)) (Z_to_bv 64 r) x14 x15 x16 x17
                   (Z_to_bv 64 w) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_E_NOTE) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 w) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_E_RET_HDROP) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros W RR K. unfold SU_E_RET_HDROP, SU_E_RET_NOTE, SU_E_NOTE, SU_FMT_END, str25SU, SU_STR_DEF, SU_STR_INF in *.
  destruct W as [-> | ->]; cbn [Z.eqb] in K.
  -  
    zstep. zstep. br_f B0. try clear B0.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  -  
    zstep. zstep. br_t B0. try clear B0.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
 
 
Lemma su25_s3 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  r = 0 \/ r = 1 ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (if r =? 0 then 2 else 0)) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_DEPI) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 r) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SU_E_RET_NOTE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RR K. unfold SU_DEPI, SU_E_RET_NOTE in *.
   
  destruct RR as [-> | ->]; cbn [Z.eqb] in K; zstep; zstep; zstep; exact K.
Qed.
