(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); the one copy of lk_ok (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ADepot.v) moved here; its other copies
   are deleted. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/RunConst.v, SHA-256
   ddcb7d61be757de4799a94dc6963b3c32405b7096a25cbc5d11697aaf36d039e; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/RunConst.v, SHA-256
   9cf95230a341ab4e5a3056bb9b9d476a6db08cc36ed824e7fce19905de64d1ac; with the module paths of this target. *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run StackLayout.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import LiaTuning
  InitMem.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Class runConstT : Type := RunConst {
  ATOP : Z;
  SECRET : Z;
  CAN : word;
  ATOP_lo : 0x7fff7f800000 <= ATOP;
  ATOP_hi : ATOP <= 0x7FFFFF800000;
  ATOP_al16 : ATOP mod 16 = 0;
  SECRET_rng : 0 <= SECRET < 2^64
}.

Definition ATOP_MIN : Z := 0x7fff7f800000.

Lemma entry_atop_lo : forall en, valid_sp (en_sp en) -> 0x7fff7f800000 <= entry_atop en.
Proof. intros en (L & H & M). unfold entry_atop, sp_window_lo, stack_max_size in *. lia. Qed.
Lemma entry_atop_hi : forall en, valid_sp (en_sp en) -> entry_atop en <= 0x7FFFFF800000.
Proof. intros en (L & H & M). unfold entry_atop, sp_window_hi, stack_max_size in *. lia. Qed.
Lemma entry_atop_al16 : forall en, valid_sp (en_sp en) -> entry_atop en mod 16 = 0.
Proof. intros en (L & H & M). unfold entry_atop, stack_max_size in *. Z.div_mod_to_equations. lia. Qed.

Definition run_consts_of (en : ExecEntry) (c : word) (V : valid_sp (en_sp en)) : runConstT :=
  {| ATOP := entry_atop en; SECRET := entry_secret en; CAN := c;
     ATOP_lo := entry_atop_lo en V; ATOP_hi := entry_atop_hi en V; ATOP_al16 := entry_atop_al16 en V;
     SECRET_rng := draw_secret_range (en_draw en) |}.

(* The launch's facts the entry block is a function of, beside argv, envp,
   uid and hwcap: the auxv's launch fields ([Run.launch_auxv inp mbase]), the
   stack VMA's end ([ed_top] of the draw), the exec name and the gid.  The
   start-up and the drivers read the block through these. *)
Class runLaunchT : Type := RunLaunch {
  RL_la : LaunchAuxv;
  RL_top : word;
  RL_execfn : list byte;
  RL_gid : word
}.

Definition run_launch_of (inp : ProcInput) (sp mbase : word) (draw : EntryDraw) : runLaunchT :=
  {| RL_la := launch_auxv inp sp mbase; RL_top := ed_top draw; RL_execfn := in_execfn inp; RL_gid := in_gid inp |}.

Definition lk_ok (lk : Z -> Z) (N : Z) : Prop := forall i, 1 <= i <= N -> 0 <= lk i < i.
