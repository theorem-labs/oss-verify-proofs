(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode SysStep Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow SysStepF ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Abbreviation A6A_VSNPRINTF_TR := AddrAUS.f___interceptor_trampoline_vsnprintf%Z.
Abbreviation A6A_SNPRINTF_TR := AddrAUS.f___interceptor_trampoline_snprintf%Z.

Definition VSN6A_STK : Z := 16384.

Definition SNP6A_STK : Z := 96 + VSN6A_STK.

Definition A6A_RO_HI : Z := AddrAUS.sec_text_lo.

Section SNP. Context {rc : runConstT}.

Notation mem := (word -> option byte).

Definition astr_ok (RNG : footprint) (m : mem) (a : Z) (s : list Z) : Prop :=
  bytes_at asegs m a (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
  /\ AddrAUS.img_lo <= a /\ a + zlength s + 8 <= A6A_RO_HI
  /\ unpoisoned m a (a + zlength s + 1) /\ Callee6a.asan_win m a (zlength s + 1)
  /\ CalleeF6a.win_shad_rng RNG a (zlength s + 1).

Definition A6A_PFX : Z := AddrAUS.a_printf_core_3.
Definition pfx_ok (RNG : footprint) (m : mem) : Prop :=
  unpoisoned m A6A_PFX (A6A_PFX + 9) /\ Callee6a.asan_win m A6A_PFX 9 /\ CalleeF6a.win_shad_rng RNG A6A_PFX 9.

Definition aarg_ok (RNG : footprint) (m : mem) (w : word) (a : PL.parg) : Prop :=
  match a with
  | PL.PA_s s => astr_ok RNG m (bv_unsigned w) s
  | PL.PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned w mod 2^32 = i mod 2^32
  | PL.PA_u u => 0 <= u < 2^32 /\ bv_unsigned w mod 2^32 = u
  | PL.PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned w = i mod 2^64
  | PL.PA_lu u => 0 <= u < 2^64 /\ bv_unsigned w = u
  | PL.PA_g _ => False
  end.
Fixpoint aargs_ok (RNG : footprint) (m : mem) (slots : list word) (args : list PL.parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with
                  | [] => False
                  | w :: slots' => aarg_ok RNG m w a /\ aargs_ok RNG m slots' args'
                  end
  end.

Definition snp6a_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32)
                    (junk' : list byte) (m' : mem),
    let k := Z.min (zlength o) (n - 1) in
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc' None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (D, D + n)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ frm0 fc'
    /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ ssp_cells m' canary
    /\ rw_cells asegs m' D [CB (Z.to_nat k) (zb (firstn (Z.to_nat k) o)); CB 1 [Z_to_bv 8 0];
                            CB (Z.to_nat (n - 1 - k)) junk'].

Definition vsnprintf_run6a : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list PL.parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 -> AddrAUS.img_hi <= D ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz Segs6a.s6a_segs m D n -> Callee6a.asan_win m D n ->
    astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true -> pfx_ok RNG m ->
    bytes_at asegs m VA (u64s slots) -> aargs_ok RNG m slots args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - VSN6A_STK -> KHIGH <= lo -> bv_unsigned sp < 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 Segs6a.s6a_segs m (bv_unsigned sp) VSN6A_STK ->
    Callee6a.asan_win m (bv_unsigned sp - VSN6A_STK) VSN6A_STK ->
    ssp_cells m canary -> mem_inv asegs m -> ashenv m -> frm0 fc ->
    (D + n <= lo \/ bv_unsigned sp <= D) ->
    0 <= VA -> VA + 8 * zlength slots <= 2^47 -> bv_unsigned sp <= VA ->
    (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
    rng RNG lo (bv_unsigned sp - lo) -> CalleeF6a.win_shad_rng RNG (bv_unsigned sp - VSN6A_STK) VSN6A_STK ->
    rng_aimg RNG -> rng RNG D n -> CalleeF6a.win_shad_rng RNG D n -> rng RNG VA (8 * zlength slots) ->
    evtF asegs RNG (snp6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A6A_VSNPRINTF_TR) fc None m (seg_rom asegs)).

Definition snprintf_run6a : Prop :=
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A : Z) (junk : list byte) (fmt : list Z) (stw : list word) (args : list PL.parg)
         (ps : list (list Z)) (r : Z) (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 -> AddrAUS.img_hi <= D ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz Segs6a.s6a_segs m D n -> Callee6a.asan_win m D n ->
    astr_ok RNG m A fmt -> PL.pass1_ok (fmt ++ [0]) = true -> pfx_ok RNG m ->
    bytes_at asegs m (bv_unsigned sp) (u64s stw) -> aargs_ok RNG m ([a3; a4; a5; a6; a7] ++ stw) args ->
    PL.printf_pieces (fmt ++ [0]) args = Some (ps, r) -> PL.fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - SNP6A_STK -> KHIGH <= lo ->
    bv_unsigned sp + 8 * zlength stw < 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 Segs6a.s6a_segs m (bv_unsigned sp) SNP6A_STK ->
    Callee6a.asan_win m (bv_unsigned sp - SNP6A_STK) SNP6A_STK ->
    ssp_cells m canary -> mem_inv asegs m -> ashenv m -> frm0 fc ->
    (D + n <= lo \/ bv_unsigned sp + 8 * zlength stw <= D) ->
    rng RNG lo (bv_unsigned sp - lo) -> CalleeF6a.win_shad_rng RNG (bv_unsigned sp - SNP6A_STK) SNP6A_STK ->
    rng RNG lo (bv_unsigned sp + 8 * zlength stw - lo) ->
    rng_aimg RNG -> rng RNG D n -> CalleeF6a.win_shad_rng RNG D n ->
    evtF asegs RNG (snp6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A6A_SNPRINTF_TR) fc None m (seg_rom asegs)).

End SNP.
