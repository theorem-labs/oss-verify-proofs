(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
Import ListNotations.
Open Scope bv_scope.

Definition strerrorSU_post (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (e : Z) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegsUS)
    /\ (AddrUS.d_errmsgstr <= bv_unsigned a0)%Z
    /\ (bv_unsigned a0 + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr)%Z
    /\ bytes_at psegsUS m (bv_unsigned a0) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0%Z])).

 
Definition strerrorSU_stmt : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (e : Z) (L c : word),
  a0 = Z_to_bv 64 e -> (- 2 ^ 31 <= e < 2 ^ 31)%Z ->
  (48 <= bv_unsigned tp)%Z ->
  ro_cells psegsUS m (bv_unsigned tp - 48) [C8 L] ->
  ro_cells psegsUS m (bv_unsigned L + 40) [C8 c] ->
  mem_inv psegsUS m ->
  evt psegsUS (strerrorSU_post ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m e)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_strerror) fc None m (seg_rom psegsUS)).
