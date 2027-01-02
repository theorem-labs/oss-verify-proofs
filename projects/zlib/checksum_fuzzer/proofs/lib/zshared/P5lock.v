(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the walk of __lock on its need_locks = 0 path for any build over code hypotheses,
   ending in a continuation, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdio_exit.v (lines 33-36, 54-171: the
   body of if_lit, inline, and the steps over __lock in the proof of stdio_exit_proof, which lock_walk follows over code
   hypotheses), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 13 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MachineStepsAndNumberGoals
  Mem.
Import MachineStepsAndNumberGoals.ZBridge Mem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymAmo SymStep1.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SymAmo SharedWalkSteps.SymLd
  SharedWalkSteps.SymStep2 SymStep1.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** * __lock, the path with [libc.need_locks = 0] *)
(** The first 48 bytes of __lock (the same words in the plain and the UBSan build, [d_0] the address of
    [libc.need_locks]), and the [ret] at __lock + 504 that the [beq] at +8 jumps to.  With [need_locks = 0] the walk
    steps +0 (auipc), +4 (lb), +8 (beq, taken) and +504 (ret); no instruction on this path reads a0, so the lock word
    is any word.  The rest of [+0, +48) and the code after it (the lock loop) are on no path of the walk. *)
Definition __lock_items (d_0 : Z) : list item :=
  [IA 11 d_0; IL (load_word 0 13 11) d_0 4; IW 0x1e068863; IW 0x00000613; IW 0x80000737; IW 0x0017071b;
   IW 0x160527af; IW 0x00c79663; IW 0x1ee5282f; IW 0xfe081ae3; IW 0x0007861b; IW 0x0006d463].
Definition __lock_ret_items : list item := [IW 0x00008067].

Section ZLK.
Variable segs : list Segment.
Variables za d_0 : Z.
Hypothesis ZCA : code_at segs za (fill za (__lock_items d_0)).
Hypothesis ZOK : items_okb za 0 (__lock_items d_0) = true.
Hypothesis ZCA2 : code_at segs (za + 504) (fill (za + 504) __lock_ret_items).
Hypothesis ZOK2 : items_okb (za + 504) 0 __lock_ret_items = true.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __lock_items : simpl never.
Local Arguments __lock_ret_items : simpl never.

(** The walk ends in the continuation [K]: the state after the [ret], with a1 any word (the auipc's value) and
    a3 = 0 (need_locks). *)
Lemma lock_walk :
  forall RNG (Q : machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
    ov_read_bytes segs m (Z_to_bv 64 d_0) 1 = Some [Z_to_bv 8 0] ->
    rng RNG d_0 1 ->
    (forall a1' : word,
       evtF segs RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 (Z_to_bv 64 0) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom segs))) ->
    evtF segs RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs za d_0 ZCA ZOK ZCA2 ZOK2. ltac2:(PinC.pin_clear [@segs; @za; @d_0; @ZCA; @ZOK; @ZCA2; @ZOK2]).
  intros until m. intros RD RG K. rewrite <- (Z.add_0_r za).
  sstep8_1 ZCA ZOK.
  sstep8_1 ZCA ZOK.
  sstep8_1 ZCA ZOK.
  change (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word).
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    let v := eval vm_compute in c in change c with v; cbv iota; pcnorm end.
  rewrite <- (Z.add_0_r (za + 504)).
  sstep8_1 ZCA2 ZOK2.
  apply K.
Qed.
End ZLK.
