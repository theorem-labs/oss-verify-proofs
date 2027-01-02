(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Import ListNotations.
Open Scope bv_scope.

 
Definition STRERROR_DEPTH_AU : Z := 32.
 
Definition lsan_cnt (tp : word) : Z := (bv_unsigned tp + 16)%Z.



Definition strerror_cellsSAU (m : word -> option byte) (tp cnt : word) : Prop :=
  rw_cells asegs m AddrAUS.d__ZN14__interception13real_strerrorE [C8 (Z_to_bv 64 AddrAUS.f_strerror)]
  /\ rw_cells asegs m AddrAUS.a__ZN6__lsan19DisableInThisThreadEv_1 [C8 (Z_to_bv 64 16)]
  /\ rw_cells asegs m (lsan_cnt tp) [C4 cnt]
  /\ (bv_unsigned cnt + 1 < 2 ^ 32)%Z.

Definition strerrorSAU_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : word -> option byte) (e : Z) (cnt : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ (AddrAUS.d_errmsgstr <= bv_unsigned a0)%Z
    /\ (bv_unsigned a0 + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr)%Z
    /\ bytes_at asegs m' (bv_unsigned a0) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0%Z]))
    /\ munch [(bv_unsigned sp - STRERROR_DEPTH_AU, bv_unsigned sp); (lsan_cnt tp, lsan_cnt tp + 4)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rt_inited m'
    /\ rw_cells asegs m' (lsan_cnt tp) [C4 cnt].

Definition strerrorSAU_stmt {rc : runConstT} : Prop :=
  forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (e : Z) (L c cnt : word) (lo : Z),
  a0 = Z_to_bv 64 e -> (- 2 ^ 31 <= e < 2 ^ 31)%Z ->
  (48 <= bv_unsigned tp)%Z ->
  ro_cells asegs m (bv_unsigned tp - 48) [C8 L] ->
  ro_cells asegs m (bv_unsigned L + 40) [C8 c] ->
  c = Z_to_bv 64 0 ->
  mem_inv asegs m ->
   
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STRERROR_DEPTH_AU)%Z -> (KHIGH <= lo)%Z ->
   
  rt_inited m ->
  strerror_cellsSAU m tp cnt ->
   
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (lsan_cnt tp) 4 -> rng RNG (bv_unsigned tp - 48) 8 -> rng RNG (bv_unsigned L + 40) 8 ->
  evtF asegs RNG (strerrorSAU_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m e cnt)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_strerror) fc None m (seg_rom asegs)).
