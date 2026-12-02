(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).



Definition gzv_to_error_machineU_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> 0 < p -> p mod 8 = 0 -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_mode g) -> gz_s32 (gz_err g) -> gz_s32 (gz_again g) ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p ->
  mem_inv psegsUS m ->
  gz_mode g = GZ_WRITE -> (gz_err g = 0 \/ gz_again g <> 0) ->
  (forall (a3' a4' : word) (j : list byte) (m1 : mem),
     munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 ->
     mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp - 48) ->
     rw_cells psegsUS m1 (bv_unsigned sp - 48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     rw_cells psegsUS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 100)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 a0 a1
                a0 (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4' a5 a6 a7 a2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_error) fc None m1 (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 AddrUS.f_gzvprintf) fc None m (seg_rom psegsUS)).



Definition gzv_after_error_machineU_stmt : Prop :=
  forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_u32 (gz_size g) -> gz_size g < 2^31 ->
  (gz_size g = 0 ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 116)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_init) fc None m (seg_rom psegsUS))) ->
  (forall a0' : word, gz_size g <> 0 ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 100)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 124)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 100)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                      a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 100))) fc None m (seg_rom psegsUS)).



Definition gzv_after_m1_machineU_stmt : Prop :=
  forall (k next : Z)
    (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (r : Z) (P : machine_state -> Prop),
  (k = 116 /\ next = 124) \/ (k = 140 /\ next = 148) ->
  bv_unsigned a0 = r mod 2^64 -> -2^31 <= r < 2^31 ->
  (r = -1 -> forall a1' : word,
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + k)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 672)) fc None m (seg_rom psegsUS))) ->
  (r <> -1 -> forall a1' : word,
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + k)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + next)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + k)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                      a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + k))) fc None m (seg_rom psegsUS)).



Definition gzv_skip_test_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_skip g < 2^63 ->
  (gz_skip g <> 0 ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 140)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_zero) fc None m (seg_rom psegsUS))) ->
  (forall a0' : word, gz_skip g = 0 ->
     P (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 148)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                      a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrUS.f_gzvprintf + 124)) fc None m (seg_rom psegsUS)).

 
Definition gzv_ret_err_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rac s0c s1c s2c s3c : word) (j : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_err g) ->
  rw_cells psegsUS m (bv_unsigned sp - 48) [CB 8 j; C8 s3c; C8 s2c; C8 s1c; C8 s0c; C8 rac] ->
  stk psegsUS m lo (bv_unsigned sp - 48) -> 0 <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p ->
  mem_inv psegsUS m ->
  (stk psegsUS m lo (bv_unsigned sp) ->
     P (MS (mkR rac sp gp tp t0 t1 t2 s0c s1c (Z_to_bv 64 (gz_err g)) a1 a2 (Z_to_bv 64 (gz_err g)) a4 a5 a6 a7
                s2c s3c s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc rac) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                      s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrUS.f_gzvprintf + 672)) fc None m (seg_rom psegsUS)).

 
Definition gzv_epilogue_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rac s0c s1c s2c s3c : word) (j : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z)
    (P : machine_state -> Prop),
  rw_cells psegsUS m (bv_unsigned sp - 48) [CB 8 j; C8 s3c; C8 s2c; C8 s1c; C8 s0c; C8 rac] ->
  stk psegsUS m lo (bv_unsigned sp - 48) -> 0 <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  mem_inv psegsUS m ->
  (stk psegsUS m lo (bv_unsigned sp) ->
     P (MS (mkR rac sp gp tp t0 t1 t2 s0c s1c a3 a1 a2 a3 a4 a5 a6 a7 s2c s3c s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc rac) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                      s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrUS.f_gzvprintf + 676)) fc None m (seg_rom psegsUS)).
