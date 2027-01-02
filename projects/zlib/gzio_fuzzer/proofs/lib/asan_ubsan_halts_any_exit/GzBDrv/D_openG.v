(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the string-end bound below USTACK_TOP). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_open.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 16 of its 58 lines of code are new or changed and 748 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_usage D_libiface D_clx D_open.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RetF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section OpenG.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Variable fs : Fs.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis OPCF : open_contract_fo RT.
Hypothesis VARGV : valid_argv argvb.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK in *; lia.

Theorem open_cps_fo : Z.of_nat (length argvb) = 2 -> open_class (nth 1 (argv_Z argvb) []) fs <> OCFail ->
  cps bsegs (OPEN RT OUT_rep ERR_rep XENV LIB argvb fs) (OPENED RT OUT_rep ERR_rep XENV LIB argvb fs).
Proof using AF AF_DRV OPCF VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros HL HCL T c HO Hk.
  destruct HO as (Σ & usp & ap & path & gp & t0 & t1 & t2 & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & s4 & s5 & s6 & s7 & s8 & s9 & s10
                  & s11 & t3 & t4 & t5 & t6 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & F & fc & m & HA & HCTX & HSIG & HB & Hap & Hhi & HSLK).
  pose proof HCTX as (ART0 & MI0 & (OUT0 & ERR0 & XE0 & LIB0 & (g0 & SG0) & ERRN0 & RS0 & LT0) & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0).
  pose proof (AF_DRV Σ m ART0) as DC0. pose proof DC0 as (SC0 & _). pose proof (drv_ssp m g0 DC0 SG0) as SSP0.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  destruct (path_b_facts argvb VARGV HL) as (NZ & NSL & NDD & LEN).
  rewrite nth1_argv_Z in HCL. destruct (oc_notfail _ _ HCL) as (ent & HENT).
  apply (OPCF Σ fds0 fs (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
           (Z_to_bv 64 path) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m path (path_b argvb) (rt_sp0 RT Σ - ASTK) ent); try reflexivity; try assumption.
  - rewrite unsigned_lit by ul. exact ST0.
  - rewrite unsigned_lit by ul. ul.
  - unfold ASTK, STACK_WIN; lia.
  - right. exact ERRN0.
  - right. rewrite unsigned_lit by ul. lia.
  - intros c' (m' & Hc'). apply Hk.
    exact (opened_intro RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs AF OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
             Σ usp ap path gp s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 c0 c1 c2 c3 c4 c5 c6 c7 m m' ent c' HCTX HSIG HB Hap Hhi HENT HSLK Hc').
Qed.

End OpenG.
