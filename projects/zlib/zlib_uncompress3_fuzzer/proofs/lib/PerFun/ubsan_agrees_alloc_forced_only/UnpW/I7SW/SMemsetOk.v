(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7SW/SMemsetOk.v, SHA-256
   fc389d854dc5f043b8bd77c7ad10a395310001d71ffd5c326df93569ca10380f; stated over the image's own segments in place of
   one run's; names of files that are joined now; lemmas name the section variables that they use; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7SW/SMemsetOk.v, SHA-256
   e2bf061db18ead04b88bd59dc376ff97b88220e6ce47f9f64058be9e13bdc702; with the module paths and addresses of this target.
   *)
(* the memset spec that the I7SW walks call, for this binary: musl memset with n = 7168 (inflateInit_'s memset of the
   inflate_state from state + 8), from S7Memset7168R.memset7168_run through IGlueMemset.memset_glue. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.World.SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StoreOkAnd2More.
Import StoreOkAnd2More.Hoare.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanStartupPlanAndStates. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.ZStores.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.S7Memset.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.S7Memset7168R.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.ZStepAnd3More.
Import ZStepAnd3More.ZStep.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IGlueMemset.
Require Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7SW.i7s_code.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Existing Instance fx0.

Definition A_MEMSET : Z := 132664.   (* musl memset *)

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma w64_lit' : forall z (w : word), bv_unsigned w = z -> w64 z = w. Proof using . ltac2:(ZArithSel.PinC.pin_clear []).
  intros z w <-. apply w64_of_word. Qed. Lemma msteps_memset_S7  : msteps_memset R_segs A_MEMSET 7168.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  intros regs mem0 rom dst ret H1 Hret H10 H11 H12 Hal Hnw Hok. change (Z.of_nat 7168) with 7168%Z in H12, Hnw. change (store_ok R_segs mem0 dst 7168 = true) with (store_ok R_segs mem0 dst (7 * 1024) = true) in Hok.
  destruct (S7Memset7168R.memset7168_run regs mem0 rom dst ret H1 Hret H10 H11 H12 Hal Hnw Hok)
    as (r' & m' & RUN & EQ & AG).
  exists r'. subst m'. split; [| exact AG]. unfold A_MEMSET, R_segs. rewrite (w64_lit' 132664 (0x20638%bv : word)) by reflexivity. exact RUN.
Qed.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Theorem memset7168_ok  : memset_spec_at R_segs A_MEMSET 7168.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  pose proof (memset_glue R_segs A_MEMSET 7168 msteps_memset_S7) as G. change (Z.of_nat 7168) with 7168%Z in G. exact G.
    Qed.
End FXG.
