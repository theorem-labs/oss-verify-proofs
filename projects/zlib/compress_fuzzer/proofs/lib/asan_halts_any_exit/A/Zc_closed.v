(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Canon Stdio ZApi ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_iface D_defs D_kit D_libiface L_libA Zlib_iface ZA_kit Zg_dinit_ifaceGA
     Zg_defl_iface2A Zg_dend2A Zg_infl_ifaceA Zc_zrdA Zc_iendA Zc_iface Zc_h_uncompress Zc_h_compress2 Zc_h_fuzz Zlib_closedC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition u2_walk_stmt (RT : rt_sig) : Prop :=
  art_facts RT -> stack_malloc_contract RT 2 -> memset_icontract RT e_asan_memset ->
  forall R : zrepsA, inflateInit_cpsA RT R -> inflate_cpsG RT R -> inflateEnd_cpsX RT R -> runcompress2_cpsA RT.

Section WithRT.
Variable RT : rt_sig.
Hypothesis RC : rt_contracts RT.
Hypothesis AXF : art_xfacts RT.
Variables (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep : mem -> Prop) (IO_FP : list (Z * Z)).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis NEEDS : zc_needs RT.
Hypothesis U2W : u2_walk_stmt RT.
Hypothesis NOCK : NoCkFail.

Let AF : art_facts RT := rc_facts RT RC.

Lemma rcompress2_closedC : rcompress2_cpsA RT.
Proof.
  destruct (zlib_closedC_of RT RC AXF) as (_ & DINIT & DIN & DEND & _).
  exact (rcompress2_proofA RT AF (zcn_smalloc2 RT NEEDS) (zcn_memset RT NEEDS) DINIT DIN DEND).
Qed.

Lemma runcompress_closedC : runcompress_cpsA RT.
Proof.
  destruct (zlib_closedC_of RT RC AXF) as (_ & _ & _ & _ & IINIT & INF & IEND).
  exact (runcompress_of_u2 RT AF (U2W AF (zcn_smalloc2 RT NEEDS) (zcn_memset RT NEEDS) RCA IINIT INF IEND)).
Qed.

Theorem fuzz_one_of_walksC : fuzz_one_cps RT OUT_rep ERR_rep IO_FP LIB_A.
Proof.
  exact (fuzz_one_proofA RT AF OUT_rep ERR_rep IO_FP ERR_loc OUT_loc IO_img rcompress2_closedC runcompress_closedC NEEDS
           (proj1 (zlib_closedC_of RT RC AXF)) NOCK).
Qed.
End WithRT.
