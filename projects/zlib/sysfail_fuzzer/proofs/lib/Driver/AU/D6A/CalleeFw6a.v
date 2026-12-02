(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Abbreviation A6A_FWRITE_TR := AddrAUS.f___interceptor_trampoline_fwrite%Z.

Definition FW_STK : Z := 4608.

Section FW. Context {rc : runConstT}.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

Definition fwrite6a_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (n lo : Z) (canary : word) (m : word -> option byte) : unit -> St -> machine_state -> Prop :=
  fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ stdout_file m' (get_so st')
    /\ ssp_cells m' canary.

Definition fwrite_run6a : Prop :=
  (forall s so, get_so (set_so so s) = so) -> (forall s so so', set_so so' (set_so so s) = set_so so' s) ->
  forall (RNG : footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (bs : list Z) (p lo : Z) (canary : word),
    stdout_file m (get_so st) ->
    bytes_at asegs m p (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 < zlength bs < 2^31 ->
    a0 = Z_to_bv 64 p -> a1 = Z_to_bv 64 1 -> a2 = Z_to_bv 64 (zlength bs) -> a3 = Z_to_bv 64 RSTDOUT ->
    stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - FW_STK -> KHIGH <= lo -> bv_unsigned sp < 2^47 ->
    ssp_cells m canary -> mem_inv asegs m -> ashenv m ->
    (p + zlength bs <= lo \/ bv_unsigned sp <= p) ->
    (p + zlength bs <= RSTDOUT \/ RSTDOUT + 232 <= p) ->
    (p + zlength bs <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= p) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz Segs6a.s6a_segs m p (zlength bs) -> Callee6a.asan_win m p (zlength bs) ->
    rclean m RBstdout ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG p (zlength bs) ->
    CalleeF6a.win_shad_rng RNG p (zlength bs) -> rrng RNG RBstdout ->
    implAM RNG (stdout_fwritex get_so set_so bs) st
      (fwrite6a_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (zlength bs) lo canary m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A6A_FWRITE_TR) fc None m (seg_rom asegs)).

End FW.
