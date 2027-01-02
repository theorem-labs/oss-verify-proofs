(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import F_memset F_memcpy Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_pop_arg F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Section Sink3L.
  Context {St : Type}.
  Variables (Fp B BS D DS : Z).
  Variable SINK : mem -> St -> Prop.
  Variable TOPOK : Z -> Prop.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.

   
  Definition dst_okL (fa lo ap VA : Z) (slots : list word) : Prop :=
    (AddrPS.d___sysinfo <= D /\ D + DS <= lo) \/ (0 <= D /\ D + DS <= AddrPS.img_lo /\ AddrPS.img_lo <= fa)
    \/ (ap + 8 <= D /\ D + DS <= VA) \/ (ap + 8 <= D /\ VA + 8 * zlength slots <= D /\ D + DS <= 2^47).

  Definition printf_core_stmt3L : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word)
           (fmt : list Z) (VA i : Z) (slots : list word) (args : list parg),
      SINK m st ->
      bytes_at psegsS m (bv_unsigned a1) (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
      a0 = Z_to_bv 64 Fp ->
      rw_cells psegsS m (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * i))] ->
      va_area m VA slots -> 0 <= i ->
      args_ok3 Fp B BS D DS m lo (bv_unsigned sp) (bv_unsigned a2) (skipn (Z.to_nat i) slots) args ->
      Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls (length fmt) fmt args) ->
      stk psegsS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - PC_DEPTH) -> (GLOBALS_TOP <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells m canary -> mem_inv psegsS m -> frm0 fc ->
      (bv_unsigned a1 + zlength fmt <= STATIC_SPLIT) -> (0 <= BS) ->
      ((AddrPS.a___libc_exit_fini_1 <= Fp /\ Fp + 232 <= AddrPS.d___stack_chk_guard) \/ (bv_unsigned a2 + 8 <= Fp /\ Fp + 232 <= VA)) ->
      ((AddrPS.d___sysinfo <= B /\ B + BS <= lo) \/ (bv_unsigned a2 + 8 <= B /\ B + BS <= VA)) ->
      (0 <= DS) ->
      dst_okL (bv_unsigned a1) lo (bv_unsigned a2) VA slots ->
      (bv_unsigned sp <= bv_unsigned a2) -> (bv_unsigned a2 + 8 <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      implM psegsS (printf_model OUT OUTFP fmt args) st
            (printf_core_post3 Fp B BS D DS SINK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (bv_unsigned a2)
               lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AddrPS.f_printf_core) fc None m (seg_rom psegsS)).

   
  Lemma printf_core_stmt3L_weaken : printf_core_stmt3L -> printf_core_stmt3 Fp B BS D DS SINK TOPOK OUT OUTFP.
  Proof.
    intros H. unfold printf_core_stmt3. intros.
    eapply H; try eassumption.
    unfold dst_okL. lazymatch goal with Hx : _ \/ _ \/ _ |- _ => destruct Hx as [HD | [HD | HD]] end;
      [left | right; right; left | right; right; right]; exact HD.
  Qed.
End Sink3L.
