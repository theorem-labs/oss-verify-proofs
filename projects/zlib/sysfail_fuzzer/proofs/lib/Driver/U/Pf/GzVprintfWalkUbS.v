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



Definition gzv_vac_skip_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_avail_in g < 2^31 -> 0 <= gz_size g < 2^31 ->
  (let nv := (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in
   nv = 0 \/ (0 < nv /\ nv + gz_avail_in g < 2^47 /\ 0 <= ia /\ ia + gz_size g < 2^47 /\ (0 < ia \/ gz_size g = 0)
              /\ nv + gz_avail_in g <= ia + gz_size g)) ->
  (forall (a0' a1' a3' a5' a6' s3' : word),
     bv_unsigned a0' = (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) -> bv_unsigned s3' = 1 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3' a4 a5' a6' a7 s2 s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 268)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrUS.f_gzvprintf + 148)) fc None m (seg_rom psegsUS)).



Definition gzv_vac_to_comp_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_avail_in g < 2^31 -> 0 <= gz_size g < 2^31 ->
  (let nv := (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in
   0 < nv /\ nv + gz_avail_in g < 2^47 /\ 0 <= ia /\ ia + gz_size g < 2^47 /\ (0 < ia \/ gz_size g = 0)
   /\ ia + gz_size g < nv + gz_avail_in g) ->
  (forall (a0' a1' a3' a5' a6' s3' : word),
     bv_unsigned a0' = p -> bv_unsigned a1' = 0 -> bv_unsigned s3' = 1 ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 224)) sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3' a4 a5' a6' a7
                s2 s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrUS.f_gzvprintf + 148)) fc None m (seg_rom psegsUS)).



Definition gzv_vac_avail0_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_avail_in g = 0 -> 0 <= ia < 2^64 -> gz_s32 (gz_err g) ->
  mem_inv psegsUS m ->
  (gz_err g <> 0 -> forall (a0' a2' a3' a4' : word) (m' : mem),
     bv_unsigned a0' = ia -> bv_unsigned a2' = bv_unsigned s1 -> bv_unsigned a3' = gz_err g mod 2^64 ->
     bv_unsigned a4' = bv_unsigned s2 ->
     munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ia no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1 a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 284)) fc None m' (seg_rom psegsUS))) ->
  (gz_err g = 0 -> forall (a0' a2' a3' a4' : word) (m' : mem),
     bv_unsigned a0' = ia -> bv_unsigned a2' = bv_unsigned s1 -> bv_unsigned a4' = bv_unsigned s2 ->
     munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ia no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1 a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 332)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 224))) fc None m (seg_rom psegsUS)).



Definition gzv_vac_to_memmove_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 < gz_avail_in g < 2^31 -> 0 <= ia < 2^64 -> 0 <= gz_ptr_val ia (gz_next_in g) < 2^64 ->
  mem_inv psegsUS m ->
  (forall (a0' a1' a2' : word),
     bv_unsigned a0' = ia -> bv_unsigned a1' = gz_ptr_val ia (gz_next_in g) -> bv_unsigned a2' = gz_avail_in g ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 244)) sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_memmove) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 224))) fc None m (seg_rom psegsUS)).



Definition gzv_vac_after_memmove_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 < gz_avail_in g < 2^31 -> 0 <= gz_size g < 2^31 -> 0 <= ia < 2^64 -> 0 <= gz_ptr_val ia (gz_next_in g) < 2^64 ->
  mem_inv psegsUS m ->
  (forall (a0' a1' a2' s3' : word) (m' : mem),
     bv_unsigned a0' = ia -> bv_unsigned s3' = (if gz_size g <? gz_avail_in g then 0 else 1) ->
     munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (gz_set_next_in (GpBuf 0) g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 268)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 244))) fc None m (seg_rom psegsUS)).

 
Definition gzv_err_test_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_err g) ->
  (gz_err g = 0 -> forall (a2' a3' a4' : word), bv_unsigned a2' = bv_unsigned s1 -> bv_unsigned a4' = bv_unsigned s2 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 332)) fc None m (seg_rom psegsUS))) ->
  (gz_err g <> 0 -> forall (a2' a3' a4' : word), bv_unsigned a2' = bv_unsigned s1 -> bv_unsigned a4' = bv_unsigned s2 ->
     bv_unsigned a3' = gz_err g mod 2^64 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 284)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrUS.f_gzvprintf + 268)) fc None m (seg_rom psegsUS)).



Definition gzv_stall_test_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_again g) -> (bv_unsigned s3 = 0 \/ bv_unsigned s3 = 1) ->
  (bv_unsigned s3 = 0 -> gz_again g <> 0 -> forall a1' : word, bv_unsigned a1' = gz_again g mod 2^64 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 296)) fc None m (seg_rom psegsUS))) ->
  (gz_again g = 0 -> forall a1' : word,
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 676)) fc None m (seg_rom psegsUS))) ->
  (bv_unsigned s3 = 1 -> gz_again g <> 0 -> forall a1' : word,
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 332)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrUS.f_gzvprintf + 284)) fc None m (seg_rom psegsUS)).



Definition gzv_stall_call_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : machine_state -> Prop),
  (forall (a0' a1' a2' : word), bv_unsigned a0' = bv_unsigned s0 -> bv_unsigned a1' = (-5) mod 2^64 ->
     bv_unsigned a2' = AddrUS.a_gzvprintf_1 ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 316)) sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrUS.f_gzvprintf + 296)) fc None m (seg_rom psegsUS)).

 
Definition gzv_stall_machineU_stmt : Prop :=
  forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_err g) ->
  (forall a3' : word, bv_unsigned a3' = gz_err g mod 2^64 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrUS.f_gzvprintf + 676)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 316))) fc None m (seg_rom psegsUS)).
