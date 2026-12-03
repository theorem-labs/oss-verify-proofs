(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr SysStep ITree Nodes Decode FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow ExecF StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_printf_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_printf_commonG. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation mem := (word -> option byte).



Definition FPR_STK_SE : Z := 5760.



Definition fpr_str_okA (RNG : footprint) (m : mem) (sp p : Z) (s : list Z) : Prop :=
  exists slack : list byte,
    bytes_at asegs m p (zb s ++ Z_to_bv 8 0 :: slack)
    /\ Forall (fun c => 0 < c < 256) s /\ zlength s < 2 ^ 30
    /\ (- (p + zlength s + 1)) mod 8 <= zlength slack
    /\ sp <= p /\ p + zlength s + 1 + zlength slack <= 2 ^ 47
    /\ rng RNG p (zlength s + 1 + zlength slack)
    /\ exists r : region, rclean m r /\ inreg r p (zlength s + 1) /\ rrng RNG r.

 
Definition fpr_arg_okA (RNG : footprint) (m : mem) (sp : Z) (w : word) (a : parg) : Prop :=
  match a with
  | PA_s s => fpr_str_okA RNG m sp (bv_unsigned w) s
  | PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned w mod 2^32 = i mod 2^32
  | PA_u u => 0 <= u < 2^32 /\ bv_unsigned w mod 2^32 = u
  | _ => False
  end.

Section CANSEC1. Context {rc : runConstT}.

Section FPR.
  Context {St : Type}.

  

  Definition fprintf_se_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (canary : word) (m : mem)
      (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ (exists (flags mode : word) (tail : list byte),
            rw_cells asegs m' RSTDERR (file_cells flags 0 0 0 F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail)
            /\ Z.land (bv_unsigned flags) 40 = 0)
      /\ ssp_cells m' canary /\ st' = st.

  

  Definition fprintf_run_seA_stmt : Prop :=
    forall (RNG : footprint) (rstk : region)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (A : Z) (fmt : list Z) (arg : parg)
           (ps : list (list Z)) (r : Z) (lo : Z) (canary : word) (flags mode : word) (e wend : Z) (tail : list byte),
      rw_cells asegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail) ->
      Z.land (bv_unsigned flags) 40 = 0 -> (wend = 0 \/ (wend = RSTDERR_BUF /\ e = RSTDERR_BUF)) -> 0 <= e < 2^63 ->
      a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A ->
      pc_str RNG m A fmt -> A + zlength fmt + 1 <= STATIC_SPLIT ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.pfx_ok RNG m ->    
      pass1_ok (fmt ++ [0]) = true -> printf_pieces (fmt ++ [0]) [arg] = Some (ps, r) ->
      fp_calls (length (fmt ++ [0])) (fmt ++ [0]) [arg] = [] ->
      fpr_arg_okA RNG m (bv_unsigned sp) a2 arg ->
      stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - FPR_STK_SE -> KHIGH <= lo -> bv_unsigned sp <= 2^47 ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc -> ashenv m ->
      rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp - 112 <= r_hi rstk -> rrng RNG rstk ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG ->
      implAM RNG (stderr_fprintf (St:=St) ps) st
        (fprintf_se_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo canary m st)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_fprintf) fc None m (seg_rom asegs)).
End FPR.

End CANSEC1.
