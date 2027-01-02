(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.GetcwdCharJ: the kernel model's getcwd at an NGetcwd node, without the model invariant.
    [getcwd_char]: at a getcwd node, the syscall's Ok outcomes are exactly the outcomes of getcwd_rel on an unchanged
    model with no events, and the syscall is never Unmodeled.  These are the first three conjuncts of the node
    library's getcwd_facts; a J lift has no model invariant at the configuration's model, so they are restated here
    without it. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File DPath.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Stat.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITreeFO.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Nodes.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

Lemma getcwd_char : forall segs ms mo buf size,
  at_node segs (NGetcwd buf size) ms ->
  let i := sys_input segs ms (Z_to_bv 64 17) in
  (forall eff m' evs, syscall_spec i mo (Ok eff m' evs) <->
                      (m' = mo /\ evs = [] /\ strip eff = eff /\ getcwd_rel buf size mo eff))
  /\ ~ syscall_spec i mo Unmodeled.
Proof.
  intros segs ms mo buf size (Hsvc & Ha0 & Ha1 & Hsz & Hbs & W). cbv zeta.
  pose proof W as (Hb0 & _).
  set (i := sys_input segs ms (Z_to_bv 64 17)).
  assert (Hsp : forall o, syscall_spec i mo o <-> getcwd_spec (Z_to_bv 64 buf) (Z_to_bv 64 size) i mo o).
  { intros o. subst i. rewrite syscall_spec_17 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1. reflexivity. }
  assert (Hrd : forall n : word, bv_unsigned n <= size ->
                exists w, read_bytes_map (in_wmem i) (Z_to_bv 64 buf) n = Some w).
  { intros n Hn. subst i. rewrite in_wmem_si. exact (wr_at_read_bytes_map segs ms buf size n W Hn). }
  assert (Hbs' : buf + size <= TASK_SIZE) by (unfold TASK_SIZE; lia).
  split.
  - intros eff m' evs. rewrite Hsp. split.
    + intros H. apply check_getcwd_complete_ok in H.
      exact (proj1 (check_getcwd_rel i buf size eff mo m' evs Hb0 Hsz Hbs' Hrd) H).
    + intros H. apply check_getcwd_sound_ok.
      exact (proj2 (check_getcwd_rel i buf size eff mo m' evs Hb0 Hsz Hbs' Hrd) H).
  - intros H. apply Hsp in H.
    pose proof (check_getcwd_complete_unmodeled i (Z_to_bv 64 buf) (Z_to_bv 64 size) mo (efferr ENOMEM) H) as U.
    assert (K : check_getcwd i (Z_to_bv 64 buf) (Z_to_bv 64 size) (efferr ENOMEM) mo = CheckOk mo []).
    { apply (proj2 (check_getcwd_rel i buf size (efferr ENOMEM) mo mo [] Hb0 Hsz Hbs' Hrd)).
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. left; reflexivity. }
    rewrite K in U. discriminate U.
Qed.
