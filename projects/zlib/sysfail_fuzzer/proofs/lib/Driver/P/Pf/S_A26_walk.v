(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S26_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1ae0)).         
Definition S26_RET_STAGE : Z := (addr! (AddrPS.f_dsl_step + 0x1b00)).     
Definition S26_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x1b0c)).       
Definition S26_RET_C1 : Z := (addr! (AddrPS.f_dsl_step + 0x1b34)).        
Definition S26_RET_C2 : Z := (addr! (AddrPS.f_dsl_step + 0x1b44)).        
Definition S26_RET_C3 : Z := (addr! (AddrPS.f_dsl_step + 0x1b58)).        
Definition S26_RET_C4 : Z := (addr! (AddrPS.f_dsl_step + 0x1b64)).        
Definition S26_RET_C5 : Z := (addr! (AddrPS.f_dsl_step + 0x1b78)).        
Definition S26_RET_C6 : Z := (addr! (AddrPS.f_dsl_step + 0x1b84)).        
Definition S26_RET_C7 : Z := (addr! (AddrPS.f_dsl_step + 0x1b98)).        
Definition S26_RET_C8 : Z := (addr! (AddrPS.f_dsl_step + 0x1ba4)).        
Definition S26_RET_C9 : Z := (addr! (AddrPS.f_dsl_step + 0x1bb8)).        
Definition S26_RET_C10 : Z := (addr! (AddrPS.f_dsl_step + 0x1bc4)).       
Definition S26_RET_C11 : Z := (addr! (AddrPS.f_dsl_step + 0x1bdc)).       
Definition S26_RET_C12 : Z := (addr! (AddrPS.f_dsl_step + 0x1bf4)).       
Definition S26_RET_C13 : Z := (addr! (AddrPS.f_dsl_step + 0x1c0c)).       
Definition S26_RET_C14 : Z := (addr! (AddrPS.f_dsl_step + 0x1c18)).       
Definition S26_RET_C15 : Z := (addr! (AddrPS.f_dsl_step + 0x1c2c)).       
Definition S26_RET_C16 : Z := (addr! (AddrPS.f_dsl_step + 0x1c3c)).       
Definition S26_RET_C17 : Z := (addr! (AddrPS.f_dsl_step + 0x1c50)).       
Definition S26_RET_C18 : Z := (addr! (AddrPS.f_dsl_step + 0x1c64)).       
Definition S26_RET_C19 : Z := (addr! (AddrPS.f_dsl_step + 0x1c70)).       
Definition S26_RET_C20 : Z := (addr! (AddrPS.f_dsl_step + 0x1c84)).       
Definition S26_ADLER_COMB : Z := AddrPS.f_adler32_combine.
Definition S26_CRC_COMB : Z := AddrPS.f_crc32_combine.
Definition S26_CRC_COMB_GEN : Z := AddrPS.f_crc32_combine_gen.
Definition S26_CRC_COMB_OP : Z := AddrPS.f_crc32_combine_op.
Definition S26_ADLER_Z : Z := AddrPS.f_adler32_z.
Definition S26_CRC : Z := AddrPS.f_crc32.
Definition S26_CRC_Z : Z := AddrPS.f_crc32_z.
Definition S26_STAGE : Z := AddrPS.f_stage_bytes.
Definition S26_U16 : Z := AddrPS.f_dsl_u16.
Definition S26_ADLER : Z := AddrPS.f_adler32.
Definition S26_S3 : Z := PDSL_STATICS + 8 - 864.                           

Lemma S26_ENTRY_arm : S26_ENTRY = S_ARM_ENTRY 26.
Proof. vm_compute. reflexivity. Qed.

 
Lemma c26_s0 : forall (Q : machine_state -> Prop) (D : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= D < 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  (D = 0 ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 D) x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS))) ->
  (D <> 0 ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 D) (Z_to_bv 64 8192) (Z_to_bv 64 1)
                      x14 x15 x16 x17 x18 (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S26_STAGE) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros DR MI SC KS KC.
  unfold S26_ENTRY, S26_RET_STAGE, S26_STAGE, S26_S3, S_DEPI, PDSL_STATICS in *.
  replace (AddrPS.d_dsl_alloc_armed + 8) with AddrPS.d_sc_in in SC by reflexivity.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec D 0) as [DZ|DNZ].
  - subst D. br_f B0. try clear B0.   zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
     
    zstep. zstep. zstep. zstep. exact (KC DNZ).
Qed.

 
Lemma c26_s1 : forall (Q : machine_state -> Prop) (n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_U16) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x8 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_U16) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_STAGE) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_STAGE, S26_RET_U16, S26_U16 in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma v_remuw_small26 : forall x y, 0 <= x < 2^31 -> 0 < y < 2^31 -> v_remuw (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold v_remuw. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ Z.of_N 64) with (2^64).
  rewrite !(Z.mod_small y) by lia. rewrite !(Z.mod_small x) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)). rewrite swrap32_id by lia. reflexivity.
Qed.

 
Lemma c26_s2 : forall (Q : machine_state -> Prop) (n u : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n <= 8192 -> 0 <= u < 65536 ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C1) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                   x13 x14 x15 x16 x17 (Z_to_bv 64 (u mod (n + 1))) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_ADLER) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR UR K. unfold S26_RET_U16, S26_RET_C1, S26_ADLER in *.
   
  zstep. zstep. zstep. br_t B0. try clear B0.
   
  zstep. zstep.
  rewrite (v_remuw_small26 u (n + 1)) by lia.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Ltac s3lit := unfold S26_S3, PDSL_STATICS in *;
  let t := eval vm_compute in (AddrPS.d_dsl_alloc_armed + 8 - 864) in change (AddrPS.d_dsl_alloc_armed + 8 - 864) with t in *;
  let u := eval vm_compute in (AddrPS.d_dsl_alloc_armed + 8) in change (AddrPS.d_dsl_alloc_armed + 8) with u in *.

 
Lemma c26_c1 : forall (Q : machine_state -> Prop) (n D r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n <= 8192 -> 0 <= D < 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C2) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 r) (Z_to_bv 64 D) (Z_to_bv 64 n)
                   x13 x14 x15 x16 x17 x18 (Z_to_bv 64 S26_S3) x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_ADLER) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros NR DR MI SC K. unfold S26_RET_C1, S26_RET_C2, S26_ADLER in *. s3lit.
   
  zstep. zstep. replace (bv_swrap 32 (n + 0)) with n by (rewrite Z.add_0_r, swrap32_id by lia; reflexivity).
  zstep. zstep. exact K.
Qed.

 
Lemma c26_c2 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C3) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 r) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_ADLER_Z) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_C2, S26_RET_C3, S26_ADLER_Z in *.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c3 : forall (Q : machine_state -> Prop) (n D r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= D < 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C4) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 r) (Z_to_bv 64 D) (Z_to_bv 64 n)
                   x13 x14 x15 x16 x17 x18 (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_ADLER_Z) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C3) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros DR MI SC K. unfold S26_RET_C3, S26_RET_C4, S26_ADLER_Z in *. s3lit.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c4 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C5) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 r) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_CRC) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C4) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_C4, S26_RET_C5, S26_CRC in *.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c5 : forall (Q : machine_state -> Prop) (n D r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= D < 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C6) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) (Z_to_bv 64 D) (Z_to_bv 64 n)
                   x13 x14 x15 x16 x17 x18 (Z_to_bv 64 S26_S3) x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_CRC) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 S26_S3) x20 (Z_to_bv 64 n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C5) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros DR MI SC K. unfold S26_RET_C5, S26_RET_C6, S26_CRC in *. s3lit.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c6 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C7) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 r) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_CRC_Z) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C6) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_C6, S26_RET_C7, S26_CRC_Z in *.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c7 : forall (Q : machine_state -> Prop) (n D r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= D < 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C8) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 r) (Z_to_bv 64 D) (Z_to_bv 64 n)
                   x13 x14 x15 x16 x17 x18 (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_CRC_Z) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C7) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros DR MI SC K. unfold S26_RET_C7, S26_RET_C8, S26_CRC_Z in *. s3lit.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c8 : forall (Q : machine_state -> Prop) (SP r : Z) (w56 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 56) [C8 w56] ->
  (forall m', rw_cells psegsS m' (SP + 56) [C8 (Z_to_bv 64 r)] -> munch [(SP + 56, SP + 64)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C9) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S26_ADLER) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C8) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB MI FR K. unfold S26_RET_C8, S26_RET_C9, S26_ADLER in *.
  pose proof (munch_refl [(SP + 56, SP + 64)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep.
  eapply (K _); [| exact MU| exact WM|]; assumption.
Qed.

 
Lemma c26_c9 : forall (Q : machine_state -> Prop) (cut D r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= D < 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C10) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) (Z_to_bv 64 D) (Z_to_bv 64 cut)
                   x13 x14 x15 x16 x17 (Z_to_bv 64 cut) (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_ADLER) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 cut) (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C9) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros DR MI SC K. unfold S26_RET_C9, S26_RET_C10, S26_ADLER in *. s3lit.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c10 : forall (Q : machine_state -> Prop) (SP r : Z) (w48 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 48) [C8 w48] ->
  (forall m', rw_cells psegsS m' (SP + 48) [C8 (Z_to_bv 64 r)] -> munch [(SP + 48, SP + 56)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C11) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                      x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 r) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S26_ADLER) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C10) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB MI FR K. unfold S26_RET_C10, S26_RET_C11, S26_ADLER in *.
  pose proof (munch_refl [(SP + 48, SP + 56)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (K _); [| exact MU| exact WM|]; assumption.
Qed.

 
Lemma c26_c11 : forall (Q : machine_state -> Prop) (n cut D r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= cut <= n -> n <= 8192 -> 0 <= D -> D + n < 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C12) x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 r) (Z_to_bv 64 (D + cut))
                   (Z_to_bv 64 (n - cut)) x13 x14 x15 x16 x17 (Z_to_bv 64 cut) (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25
                   (Z_to_bv 64 (n - cut)) (Z_to_bv 64 (n - cut)) x28 x29 x30 x31)
        F (Z_to_bv 64 S26_ADLER) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 cut) (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C11) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros CR NR DR DNR MI SC K. unfold S26_RET_C11, S26_RET_C12, S26_ADLER in *. s3lit.
   
  zstep. zstep. zstep. zstep.
  replace (n + - cut) with (n - cut) by lia.
  replace (bv_swrap 32 (n - cut)) with (n - cut) by (rewrite swrap32_id by lia; reflexivity).
  zstep. zstep. exact K.
Qed.

 
Lemma c26_c12 : forall (Q : machine_state -> Prop) (SP r : Z) (w40 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 40) [C8 w40] ->
  (forall m', rw_cells psegsS m' (SP + 40) [C8 (Z_to_bv 64 r)] -> munch [(SP + 40, SP + 48)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C13) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                      x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 r) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S26_CRC) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C12) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB MI FR K. unfold S26_RET_C12, S26_RET_C13, S26_CRC in *.
  pose proof (munch_refl [(SP + 40, SP + 48)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (K _); [| exact MU| exact WM|]; assumption.
Qed.

 
Lemma c26_c13 : forall (Q : machine_state -> Prop) (cut D r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= D < 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C14) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) (Z_to_bv 64 D) (Z_to_bv 64 cut)
                   x13 x14 x15 x16 x17 (Z_to_bv 64 cut) (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_CRC) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 cut) (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C13) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros DR MI SC K. unfold S26_RET_C13, S26_RET_C14, S26_CRC in *. s3lit.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c14 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C15) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 r) x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_CRC) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C14) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_C14, S26_RET_C15, S26_CRC in *.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c15 : forall (Q : machine_state -> Prop) (cut D r : Z) (w10 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  0 <= cut -> 0 <= D -> D + cut < 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C16) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) (Z_to_bv 64 (D + cut)) w10
                   x13 x14 x15 x16 x17 (Z_to_bv 64 cut) (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 w10 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_CRC) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 cut) (Z_to_bv 64 S26_S3) x20 x21 x22 x23 x24 x25 w10 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C15) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros CR DR DCR MI SC K. unfold S26_RET_C15, S26_RET_C16, S26_CRC in *. s3lit.
   
  zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c16 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C17) x2 x3 x4 x5 x6 x7 x8 x9 x20 x21 x27
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 r) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_ADLER_COMB) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_C16, S26_RET_C17, S26_ADLER_COMB in *.
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c17 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C18) x2 x3 x4 x5 x6 x7 x8 x9 x25 x26 x27
                   x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 r) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_CRC_COMB) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C17) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_C17, S26_RET_C18, S26_CRC_COMB in *.
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c18 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C19) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12
                   x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 r) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_CRC_COMB_GEN) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C18) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_C18, S26_RET_C19, S26_CRC_COMB_GEN in *.
   
  zstep. zstep. zstep. exact K.
Qed.

 
Lemma c26_c19 : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_C20) x2 x3 x4 x5 x6 x7 x8 x9 x25 x26 (Z_to_bv 64 r)
                   x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 r) x28 x29 x30 x31)
        F (Z_to_bv 64 S26_CRC_COMB_OP) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C19) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_C19, S26_RET_C20, S26_CRC_COMB_OP in *.
   
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

 
Lemma agree26_flag : forall a az c cz ac cc cg, 0 <= a -> 0 <= az -> 0 <= c -> 0 <= cz -> 0 <= ac -> 0 <= cc -> 0 <= cg ->
  Z.b2z (Z.lor (Z.lor (Z.lor (Z.lxor a az) (Z.lxor c cz)) (Z.lxor a ac)) (Z.lor (Z.lxor c cc) (Z.lxor c cg)) <? 1)
  = if ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool then 1 else 0.
Proof.
  intros a az c cz ac cc cg H1 H2 H3 H4 H5 H6 H7.
  assert (N : forall x y, 0 <= x -> 0 <= y -> 0 <= Z.lxor x y) by (intros x y Hx Hy; apply Z.lxor_nonneg; tauto).
  assert (M : forall x y, 0 <= x -> 0 <= y -> 0 <= Z.lor x y) by (intros x y Hx Hy; apply Z.lor_nonneg; tauto).
  remember (Z.lor (Z.lor (Z.lor (Z.lxor a az) (Z.lxor c cz)) (Z.lxor a ac)) (Z.lor (Z.lxor c cc) (Z.lxor c cg))) as X eqn:EX.
  assert (XN : 0 <= X) by (subst X; repeat first [apply M | apply N | assumption]).
  destruct ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool eqn:AG.
  - rewrite !Bool.andb_true_iff in AG. destruct AG as [[[[E1 E2] E3] E4] E5].
    apply Z.eqb_eq in E1, E2, E3, E4, E5. rewrite <- E1, <- E2, <- E3, <- E4, <- E5 in EX.
    rewrite !Z.lxor_nilpotent in EX. cbn in EX. subst X. reflexivity.
  - assert (XNZ : X <> 0).
    { intros X0. rewrite EX in X0. apply Z.lor_eq_0_iff in X0. destruct X0 as [E E45]. apply Z.lor_eq_0_iff in E.
      destruct E as [E E3]. apply Z.lor_eq_0_iff in E. destruct E as [E1 E2]. apply Z.lor_eq_0_iff in E45. destruct E45 as [E4 E5].
      apply (proj1 (Z.lxor_eq_0_iff _ _)) in E1. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E2.
      apply (proj1 (Z.lxor_eq_0_iff _ _)) in E3. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E4.
      apply (proj1 (Z.lxor_eq_0_iff _ _)) in E5.
      assert (T : (a =? az) = true /\ (c =? cz) = true /\ (a =? ac) = true /\ (c =? cc) = true /\ (c =? cg) = true)
        by (repeat split; apply Z.eqb_eq; assumption).
      destruct T as (T1 & T2 & T3 & T4 & T5). rewrite T1, T2, T3, T4, T5 in AG. discriminate. }
    rewrite (proj2 (Z.ltb_ge X 1)) by lia. reflexivity.
Qed.

Definition S26_NOTE : Z := AddrPS.f_dsl_note.
Definition S26_FMT1 : Z := AddrPS.a_dsl_step_40.    
Definition S26_RET_N1 : Z := (addr! (AddrPS.f_dsl_step + 0x1cd8)).        

 
Lemma c26_c20 : forall (Q : machine_state -> Prop) (SP n cut a az c cz ac cc cg : Z) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32) (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> mem_inv psegsS m -> rw_cells psegsS m (SP + 56) [C8 (Z_to_bv 64 cz)] ->
  0 <= a < 2^64 -> 0 <= az < 2^64 -> 0 <= c < 2^64 -> 0 <= cz < 2^64 -> 0 <= ac < 2^64 -> 0 <= cc < 2^64 -> 0 <= cg < 2^64 ->
  (evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_N1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x8 (Z_to_bv 64 S26_FMT1)
                      (Z_to_bv 64 n) (Z_to_bv 64 cut) (Z_to_bv 64 a) (Z_to_bv 64 c)
                      (Z_to_bv 64 (if ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool then 1 else 0)) x17
                      (Z_to_bv 64 cut) (Z_to_bv 64 cg) (Z_to_bv 64 ac) (Z_to_bv 64 cc) (Z_to_bv 64 c) (Z_to_bv 64 az) (Z_to_bv 64 cz)
                      x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 S26_NOTE) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) (Z_to_bv 64 cg) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 cut) x19 (Z_to_bv 64 ac) (Z_to_bv 64 cc) (Z_to_bv 64 c) (Z_to_bv 64 a) (Z_to_bv 64 az)
                   x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_C20) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB MI FR AR AZR CR CZR ACR CCR CGR K. unfold S26_RET_C20, S26_RET_N1, S26_NOTE, S26_FMT1 in *.
   
  do 14 zstep.
  rewrite (agree26_flag a az c cz ac cc cg) by lia.
   
  do 7 zstep. exact K.
Qed.

Definition S26_FMT2 : Z := AddrPS.a_dsl_step_41.    
Definition S26_FMT3 : Z := AddrPS.a_dsl_step_42.    
Definition S26_RET_N2 : Z := (addr! (AddrPS.f_dsl_step + 0x1cf8)).        
Definition S26_RET_N3 : Z := (addr! (AddrPS.f_dsl_step + 0x1d20)).        

 
Lemma c26_n2 : forall (Q : machine_state -> Prop) (SP : Z) (w48 w40 : word) (m : word -> option byte) (F : bvmap 5 word)
    (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP -> SP + 336 <= 2^64 -> mem_inv psegsS m ->
  rw_cells psegsS m (SP + 48) [C8 w48] -> rw_cells psegsS m (SP + 40) [C8 w40] ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_N2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S26_FMT2)
                   x23 w48 w40 x20 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_N1) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB MI R48 R40 K. unfold S26_RET_N1, S26_RET_N2, S26_NOTE, S26_FMT2 in *.
   
  do 8 zstep. exact K.
Qed.

 
Lemma c26_n3 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR (Z_to_bv 64 S26_RET_N3) x2 x3 x4 x5 x6 x7 x8 x9 x8 (Z_to_bv 64 S26_FMT3)
                   x24 x25 x26 x21 x27 x19 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_NOTE) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_N2) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_N2, S26_RET_N3, S26_NOTE, S26_FMT3 in *.
   
  do 10 zstep. exact K.
Qed.

 
Lemma c26_t : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S_DEPI) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 S26_RET_N3) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold S26_RET_N3, S_DEPI in *.
   
  do 3 zstep. exact K.
Qed.
