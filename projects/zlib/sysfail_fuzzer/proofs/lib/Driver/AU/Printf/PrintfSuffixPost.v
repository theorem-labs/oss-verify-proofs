(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep Image FP ITree Nodes Decode ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Bytes PropExec Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kitI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_pop_arg F_printf_iface F_pop_argL F_printf_iface3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg F_snfileA F_vfprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_printf_commonG F_vsnprintf_snA I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2 Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_vsnprintf_hA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzVprintfIcvA. Context {rc : runConstT}.
   
  Variable FOK : list Z -> list parg -> list Z -> Z -> Prop.

Definition vfprintf_snA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (Fp D n0 bufp : Z) (icf : list cell) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) (original : list byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (modew : word) (m' : mem),
    let k := Z.min (zlength o) n0 in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ munch [(lo, Fp + 248); (D, D + n0 + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells asegs m' (bv_unsigned sp) icf
    /\ rw_cells asegs m' Fp (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 modew (Fp + 232))
    /\ rw_cells asegs m' (Fp + 232) [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]
    /\ rw_cells asegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) (skipn (Z.to_nat k) original)].

Definition icvf_snA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n0 bufp : Z) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) (original : list byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (modew : word) (m' : mem),
    let k := Z.min (zlength o) n0 in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp + 248); (D, D + n0 + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells asegs m' (bv_unsigned sp) (snfile_cells (Z_to_bv 64 0) 0 0 0 bufp 0 modew (bv_unsigned sp + 232))
    /\ rw_cells asegs m' (bv_unsigned sp + 232) [C8 (Z_to_bv 64 (D + k)); C8 (Z_to_bv 64 (n0 - k))]
    /\ rw_cells asegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n0 - k)) (skipn (Z.to_nat k) original)].

Definition vsnA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n : Z) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) (original : list byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
    let k := Z.min (zlength o) (n - 1) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (D, D + n)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells asegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - k)) (skipn (Z.to_nat k) (skipn 1 original))].

   
  Definition gzv_icv_ifaceA : Prop :=
    forall RNG (rstk rpfx RDst : region)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem)
           (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (out : list Z) (r : Z)
           (lo : Z) (canary : word),
      a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
      rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 ->
      pc_str RNG m A fmt -> (A + zlength fmt + 1 <= STATIC_SPLIT) ->
      FOK fmt args out r ->
      va_area m VA slots -> pc_argsH RNG m slots args -> args_ok3 0 0 0 D n RNG m lo (bv_unsigned sp) 0 slots args ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - ICVSN_DEPTH) -> (KHIGH <= lo) -> bv_unsigned sp < 2^47 ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      (GLOBALS_TOP <= D) -> (D + n <= 2^47) -> (D + n <= lo \/ bv_unsigned sp <= D) ->
      (bv_unsigned sp <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
      ashenv m ->
      rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
      rclean m rpfx -> inreg rpfx AddrAUS.a_printf_core_3 9 -> rclean m RDst -> inreg RDst D n ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D n ->
      rrng RNG rstk -> rrng RNG rpfx -> rrng RNG RDst ->
      evtF asegs RNG (vsnA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r out lo canary m junk)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f____interceptor_vsnprintf) fc None m (seg_rom asegs)).
End GzVprintfIcvA.
