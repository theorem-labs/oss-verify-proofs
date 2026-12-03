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
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section HSTR. Context {rc : runConstT}.



Definition pc_strH (RNG : footprint) (m : mem) (a : Z) (s : list Z) : Prop :=
  bytes_at asegs m a (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ 0 < a /\ a + zlength s + 1 <= 2^47
  /\ (exists RLO RHI, shclean m a (a + zlength s + 1) RLO RHI /\ rng RNG (shad RLO) (shad RHI - shad RLO))
  /\ rng RNG a (zlength s + 1) /\ zlength s + 1 <= 2^40.

Definition pc_argH (RNG : footprint) (m : mem) (w : word) (a : parg) : Prop :=
  match a with
  | PA_s s => pc_strH RNG m (bv_unsigned w) s
  | _ => True
  end.
Fixpoint pc_argsH (RNG : footprint) (m : mem) (slots : list word) (args : list parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => pc_argH RNG m w a /\ pc_argsH RNG m slots' args'
                  end
  end.

 
Definition icvsnH_stmt : Prop :=
  forall RNG (rstk rpfx RDst : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 ->
    pc_str RNG m A fmt -> (A + zlength fmt + 1 <= STATIC_SPLIT) ->
    pass1_ok (fmt ++ [0]) = true -> printf_pieces (fmt ++ [0]) args = Some (ps, r) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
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
    evtF asegs RNG (icvsn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f____interceptor_vsnprintf) fc None m (seg_rom asegs)).

 
Definition vsnAH_stmt : Prop :=
  forall RNG (rstk rpfx RDst : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 ->
    pc_str RNG m A fmt -> (A + zlength fmt + 1 <= STATIC_SPLIT) ->
    pass1_ok (fmt ++ [0]) = true -> printf_pieces (fmt ++ [0]) args = Some (ps, r) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    va_area m VA slots -> pc_argsH RNG m slots args -> args_ok3 0 0 0 D n RNG m lo (bv_unsigned sp) 0 slots args ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - VSN_DEPTH) -> (KHIGH <= lo) -> bv_unsigned sp < 2^47 ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (GLOBALS_TOP <= D) -> (D + n <= 2^47) -> (D + n <= lo \/ bv_unsigned sp <= D) ->
    (bv_unsigned sp <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
    ashenv m ->
    rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
    rclean m rpfx -> inreg rpfx AddrAUS.a_printf_core_3 9 -> rclean m RDst -> inreg RDst D n ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D n ->
    rrng RNG rstk -> rrng RNG rpfx -> rrng RNG RDst ->
    evtF asegs RNG (vsnA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 VSNPRINTF) fc None m (seg_rom asegs)).

End HSTR.
