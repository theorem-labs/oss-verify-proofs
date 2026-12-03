(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset F_memcpy Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_pop_arg F_printf_iface F_printf_ifaceL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_core F_printf_coreL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

 
Definition pmodel : Type :=
  forall St : Type, (list Z -> M St unit) -> (Z -> Z -> Z -> Z -> Z -> M St Z) -> M St Z.

 
Definition printf_core_atG {St : Type} (Fp B BS D DS : Z) (SINK : mem -> St -> Prop) (TOPOK : Z -> Prop) (pm : M St Z)
    (fmt : list Z) (args : list parg) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word)
         (VA i : Z) (slots : list word),
    SINK m st ->
    bytes_at psegsUS m (bv_unsigned a1) (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
    a0 = Z_to_bv 64 Fp ->
    rw_cells psegsUS m (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * i))] ->
    va_area m VA slots -> 0 <= i ->
    args_ok3 Fp B BS D DS m lo (bv_unsigned sp) (bv_unsigned a2) (skipn (Z.to_nat i) slots) args ->
    stk psegsUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - PC_DEPTH) -> (GLOBALS_TOP <= lo) ->
    (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
    ssp_cells m canary -> mem_inv psegsUS m -> frm0 fc ->
    (bv_unsigned a1 + zlength fmt <= STATIC_SPLIT) -> (0 <= BS) ->
    ((AddrUS.a___libc_exit_fini_1 <= Fp /\ Fp + 232 <= AddrUS.d___stack_chk_guard) \/ (bv_unsigned a2 + 8 <= Fp /\ Fp + 232 <= VA)) ->
    ((AddrUS.d___sysinfo <= B /\ B + BS <= lo) \/ (bv_unsigned a2 + 8 <= B /\ B + BS <= VA)) ->
    (0 <= DS) ->
    dst_okL D DS (bv_unsigned a1) lo (bv_unsigned a2) VA slots ->
    (bv_unsigned sp <= bv_unsigned a2) -> (bv_unsigned a2 + 8 <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
    implM psegsUS pm st
          (printf_core_post3 Fp B BS D DS SINK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (bv_unsigned a2)
             lo canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 AddrUS.f_printf_core) fc None m (seg_rom psegsUS)).

 
Definition printf_core_stmtG (PM : pmodel) (fmt : list Z) (args : list parg) : Prop :=
  forall (St : Type) (Fp B BS D DS : Z) (SINK : mem -> St -> Prop) (TOPOK : Z -> Prop)
         (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z),
    sink_frame_stmt3 Fp B BS D DS SINK -> sink_flags_stmt Fp SINK -> topok_stmt TOPOK -> out_stmt3 Fp B BS D DS SINK TOPOK OUT ->
    printf_core_atG Fp B BS D DS SINK TOPOK (PM St OUT OUTFP) fmt args.

 
Definition printf_core1_at (fmt : list Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (canary : word),
    bytes_at psegsUS m (bv_unsigned a1) (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt ->
    a0 = Z_to_bv 64 0 ->
    stk psegsUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - PC_DEPTH) -> (GLOBALS_TOP <= lo) ->
    (bv_unsigned sp < 2^47) ->
    ssp_cells m canary -> mem_inv psegsUS m ->
    (bv_unsigned a1 + zlength fmt <= STATIC_SPLIT) ->
    (bv_unsigned sp <= bv_unsigned a2) -> (bv_unsigned a2 + 8 <= 2^64) ->
    evt psegsUS (printf_core1_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_printf_core) fc None m (seg_rom psegsUS)).

 

 
Lemma printf_core_stmtG_placed : forall (fmt : list Z) (args : list parg),
  fp_calls (length fmt) fmt args = [] ->
  printf_core_stmtG (fun St OUT OUTFP => printf_model OUT OUTFP fmt args) fmt args.
Proof.
  intros fmt args FPC St Fp B BS D DS SINK TOPOK OUT OUTFP SFR SFL TOK HOUT.
  unfold printf_core_atG.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st lo canary
         VA i slots HS BY HF Ha0 APC VAA Hi AOK ST LO GLO SPHI TQ SSP MI FRM HA BS0 SEPF SEPB DS0 SEPD HAP HVA VAHI.
  assert (FPC' : Forall (fpcall_stmt3 Fp B BS D DS SINK TOPOK OUTFP) (fp_calls (length fmt) fmt args))
    by (rewrite FPC; apply Forall_nil).
  exact (F_printf_coreL.printf_core_proof3L St Fp B BS D DS SINK TOPOK OUT OUTFP SFR SFL TOK HOUT
           ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st lo canary
           fmt VA i slots args
           HS BY HF Ha0 APC VAA Hi AOK FPC' ST LO GLO SPHI TQ SSP MI FRM HA BS0 SEPF SEPB DS0 SEPD HAP HVA VAHI).
Qed.

 
Lemma printf_core1_at_placed : forall (fmt : list Z), pass1_ok fmt = true -> printf_core1_at fmt.
Proof.
  intros fmt P1. unfold printf_core1_at.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo canary
         BY HF Ha0 ST LO GLO SPHI SSP MI HA HAP HA2.
  exact (F_printf_core.printf_core1_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc m lo canary fmt BY HF P1 Ha0 ST LO GLO SPHI SSP MI HA HAP HA2).
Qed.
