(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: F_memsetZ.v (release lines
   18-24, 26-45), F_pop_arg.v (release lines 23, 28-34, 36-47, 49-50, 80-81, 93-159; pop_arg_spec proved from the walk
   of pop_arg in zshared/P1.v and firstn4_le8 from its copy there; va_read8 and va_read4 removed; addresses written as
   Symbols names), F_syscalls.v (release lines 60-61, 144-153, 155-163, 165-209, 215-218, 220-233, 235-290; 8 names not
   in the release; addresses written as Symbols names), FsKit.v (release lines 98-103, 105-106, 112-140, 142-147),
   AShadowChunks.v (release lines 17-21, 28-51), MonadF.v (release lines 23, 44-51, 53-63, 65-74, 76-85, 87-94, 103-109,
   113, 122-125, 130-132, 134-135, 190-192, 197-204, 233-235), MonadF2.v (release lines 19-20, 22-23, 25-30, 32-34,
   36-38, 47, 49-54, 59, 62, 64-69, 71-76, 78-82, 84-85, 87-88), Printf_outsA.v (release lines 25, 28-32, 34-35, 37-44,
   47-49, 51-73, 75-82, 84-100, 102-128, 130-132, 134-137), RtCells.v (release lines 21-28, 30-31; addresses written as
   Symbols names), AF_atexit.v (release lines 19, 94-99, 101-108, 110-123), AF_atexit_proof.v (release lines 40-58,
   60-103), F_rip.v (release lines 28-35, 207-221; 1 name not in the release; addresses written as Symbols names),
   F_tryinit.v (release lines 20-27, 29-46; 1 name not in the release; addresses written as Symbols names), I_fwrite.v
   (release lines 45, 48-58, 73-94, 97-103, 110, 131, 133-138, 140-154, 157-162, 174-185, 187-190, 192-207, 209-222,
   224-239, 241-291; addresses written as Symbols names), I_memcpy.v (release lines 29-38, 45-47, 92-101, 103-110,
   361-385; 1 name not in the release; addresses written as Symbols names), I_memset.v (release lines 29-38, 45-46,
   81-87, 89-96, 100-104, 250-267; 1 name not in the release), I_read.v (release lines 31-45, 52, 98-105, 107-113,
   300-321; 1 name not in the release; addresses written as Symbols names), StdioFiles.v (release lines 18, 31-33,
   35-36; addresses written as Symbols names), Stdio_kit.v (release lines 23-24, 137-138), AExit.v (release lines 23),
   F_stdio_write.v (release lines 20, 31, 47-57, 438-466; 2 names not in the release), F_stdio_flush.v (release lines
   21-67), F_stdout_write.v (release lines 22, 25-28, 30, 49-67, 78-87, 89-95, 97-104, 111-112, 114-124, 126-236),
   F_vfprintf.v (release lines 36, 44-61, 63-81, 84-85, 98), Printf_bridge.v (release lines 24-26, 28-43, 45-51, 53-60,
   62-85, 87-96), Stdio_kit2.v (release lines 17-21, 23-29), Stdio_kitI.v (release lines 20-27, 29-59, 62-70, 72-108,
   110-118, 120-146; addresses written as Symbols names), F_fwritex_gen.v (release lines 22, 26-32, 34-61, 64-74,
   148-192, with new proofs at 34-61, 148-192: exact of the walk in zshared/P2.v; also the new lemma fwritex_code_AU;
   removed: fwx_tail; addresses written as Symbols names), F_fwrite.v (release lines 106-210, with a new proof at
   106-210: exact of the walk in zshared/P2.v; also the new lemma fwrite_code_AU; removed: bv_eqb_refl', fwx_nofit0,
   land8_of_land40, zb_length'), F_fwritex_stderr.v (release lines 22-25, 27-160), F_fwritex_stdout.v (release lines
   173-180, 183-184, 190-578, with new proofs at 173-180, 190-578: exact of the walk in zshared/P2.v; also the new
   definition fwritex_zhw_AU; removed: RBstdout_facts, after_last_nl_app_nonl, after_last_nl_found, after_last_nl_nil,
   after_last_nl_range, after_last_nl_snoc, appW_stdout, combine_app1, scan_loop, scan_st, split_at_znth, zb_app,
   zb_length, zb_to_bytes, zbv_sub_wrap; addresses written as Symbols names); in the 31 modules made from release files,
   these sentences that the release texts do not have: 93 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and
   tlia_u that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 30 of the 31 modules); 84
   Local redefinitions that set the tactic hooks acc_facts, is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store,
   mem_after_store_opt, step_core, transport_chunks, zs_idioms, zs_idioms_in, zs_wrap, zs_wrap_in and zstep back to
   their release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 2 Local redefinitions
   that set step_core and zstep to the bodies that asan_agrees_alloc_forced_only/Lib/StepFast.v gives them, copied
   (renamed with _set1) in the module Defaults_StepFast of ck/C8_1.v; 30 other Local redefinitions, of acc_facts,
   is_concrete_map, lia, lia3, map_cbv_get, map_cbv_set, mem_after_store, mem_after_store_opt, solve_load, tlia,
   transport_chunks, zify_pre_extra, zs_idioms, zs_idioms_in, zs_wrap, zs_wrap_in and zstep, each with the body that a
   release file gives that tactic (20 of them with names in the body written with a longer module path in front, for
   example solve_load_base as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base); 8 release
   sentences in which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of them Local
   redefinitions); 3 Open Scope lines, each a second copy of one that its module already has; Proof using lines on 129
   lemmas, 122 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section
   variables that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all
   stay; in those modules, besides the Requires of ZArithSel, 350 Require, Import and Export sentences that the release
   texts do not have (80 Import sentences of modules of the merged ck/ files (for example Import C8_1.F_memset); 67
   release sentences with some of their names only; 160 release sentences (whole, or with only some of their names) in
   which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 5 release sentences (whole, or
   with only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 12 Requires of lib/Symbols.v; 1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 4 second copies, in the same module, of release sentences
   (for example Import ListNotations); 21 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_pop_arg)), in
   place of 187 of theirs; in the 31 modules made from release files, against the release texts, leaving out changes
   only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; module
   paths of asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines;
   pin_clear steps; Local redefinitions of tactics; Section CANSEC, Context and End CANSEC lines; and Open Scope lines):
   37 new or changed proofs, in the modules F_pop_arg, F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset, I_read,
   F_stdio_write, F_vfprintf, F_fwritex_gen, F_fwrite and F_fwritex_stdout; 21 new or changed lemma statements, in the
   modules F_pop_arg, F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset, I_read, F_stdio_write, F_fwritex_gen and
   F_fwrite; 15 other new or changed sentences, in the modules F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset, I_read,
   F_stdio_write and F_fwritex_stdout; besides the cited lines, the modules with cited lines copy word for word these
   lines of the same release files (each release line counted once): 159 lines of Require and Import sentences; 204
   lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 31 lines of Unset sentences; 36 lines
   of Open Scope sentences; 245 lines of Ltac definitions, Ltac redefinitions and Tactic Notations; and 2 lines of
   Arguments sentences; outside the cited lines, the modules with cited lines hold 33 release lines whose only change is
   white space (line breaks or indentation), 2 whose only change, apart from white space, is that numbers are written as
   Symbols names, and 168 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (160 lines of Require
   sentences and 8 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 49 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 31 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the definition of mteq and the laws of teq and mteq (the sections Teq and MTeq of
   the module MonadF2, but for the lemma implAM_teq) are removed here, with the Local Open Scope mspec_scope that only
   they needed; they are now in zshared/TreeEq.v, which the module loads and exports. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C8_1.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.

Module F_memsetZ.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import C8_1.F_memset.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(dst, dst + len)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ rw_cells bsegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 c) (Z.to_nat len))].
Lemma memset_specZ : forall RNG (dst c len : Z) (junk : list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 c -> a2 = Z_to_bv 64 len ->
  0 <= dst -> 0 <= len -> dst + len < 2^64 -> 0 <= c < 256 ->
  rw_cells bsegs m dst [CB (Z.to_nat len) junk] ->
  mem_inv bsegs m ->
  rng RNG dst len ->
  evtF bsegs RNG (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x9300c) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until m. intros -> -> -> D0 L0 DL C DST MI RR.
  eapply evtF_mono.
  - eapply memset_spec; [| exact MI |]; rewrite !unsigned_lit by lia; [exact DST | exact RR].
  - intros ms' PO. unfold memset_post in PO. unfold memset_postZ. destruct_exs PO.
    destruct PO as (-> & MU & WM & MI2 & DST2).
    rewrite !unsigned_lit in MU by lia. rewrite !unsigned_lit in DST2 by lia. rewrite (Z.mod_small c 256) in DST2 by lia.
    do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI2|]. exact DST2.
Qed.
End CANSEC1.
End F_memsetZ.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require SoftFloat.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndOutput.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt P1.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AsanS pop_arg_c __extenddftf2_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_AsanUbsan.
Module F_pop_arg.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
Import C8_1.F_extenddftf2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Import BothStatementsAndOutput.F_pop_arg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition T_PTR := 9%Z. Definition T_INT := 10%Z. Definition T_UINT := 11%Z. Definition T_DBL := 25%Z.
Definition pop_arg_lo (ty : Z) (slot : word) : word :=
  if (ty =? T_PTR)%Z then slot
  else if (ty =? T_INT)%Z then sx32 slot
  else if (ty =? T_UINT)%Z then zx32 slot
  else Z_to_bv 64 (lo64 (f128_of_d (bv_unsigned slot))).
Definition pop_arg_hi (ty : Z) (slot y : word) : word :=
  if (ty =? T_DBL)%Z then Z_to_bv 64 (hi64 (f128_of_d (bv_unsigned slot))) else y.
Definition pop_arg_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (ARG AP VA : Z) (slots : list word) (i ty : Z) (slot y : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Ft m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             Ft (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (AP, AP + 8); (ARG, ARG + 16)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' (bv_unsigned sp - 16) (bv_unsigned sp)
    /\ rw_cells bsegs m' AP [C8 (Z_to_bv 64 (VA + 8 * (i + 1)))]
    /\ rw_cells bsegs m' ARG [C8 (pop_arg_lo ty slot); C8 (pop_arg_hi ty slot y)]
    /\ va_area m' VA slots
    /\ (forall k : reg, bv_unsigned k <> 10%Z -> reg_get Ft k = reg_get F k).
Lemma firstn4_le8 : forall w : word, firstn 4 (le8 w) = le4 w.
Proof using . ltac2:(PinC.pin_clear []). exact P1.PopArg.firstn4_le8. Qed.
Lemma va_area_bound : forall m VA slots, va_area m VA slots -> (0 <= VA /\ VA + 8 * Z.of_nat (length slots) <= 2^64)%Z.
Proof using . ltac2:(PinC.pin_clear []). intros m VA slots H. pose proof (bytes_at_bound _ _ _ _ H) as B. rewrite
  u64s_length in B. lia. Qed.
End CANSEC1.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv iota
  end.
Section CANSEC2.
Context {rc : runConstT}.
(** The build's facts for the walk of pop_arg: the image's extent, pop_arg's address and code (its jump table at
    0x23c48, which no symbol names), and the callee __extenddftf2's contract from its member here. *)
Lemma lk_pa_img : (AsanS.img_hi bsegs - AsanS.img_lo bsegs =? 0x5e7000)%Z = true.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma lk_pa_za : AsanS.s_pop_arg Rec_AsanUbsan.rec = Symbols.AsanUbsan.s_pop_arg%Z.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma lk_pa_code : CodeAt.code_ok bsegs (AsanS.s_pop_arg Rec_AsanUbsan.rec)
  (P1.PopArg.pop_arg_items (Symbols.AsanUbsan.Sec.s_rodata + 0x13968) (AsanS.s___extenddftf2 Rec_AsanUbsan.rec)).
Proof using . ltac2:(PinC.pin_clear []). apply CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma lk_pa_ext : __extenddftf2_c.extenddftf2.extenddftf2_c bsegs Rec_AsanUbsan.rec.
Proof using . ltac2:(PinC.pin_clear []). intros RNG. exact (extenddftf2_spec RNG). Qed.
Lemma pop_arg_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte)
    (VA : Z) (slots : list word) (i ty : Z) (slot x y : word),
  rw_cells bsegs m (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * i))] ->
  va_area m VA slots -> nth_error slots (Z.to_nat i) = Some slot -> (0 <= i)%Z ->
  rw_cells bsegs m (bv_unsigned a0) [C8 x; C8 y] ->
  stk bsegs m (bv_unsigned sp - 16) (bv_unsigned sp) ->
  mem_inv bsegs m ->
  a1 = Z_to_bv 64 ty -> (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = T_DBL) ->
  (16 <= bv_unsigned sp)%Z ->
  (bv_unsigned sp <= bv_unsigned a2)%Z -> (bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a2 + 8 <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= bv_unsigned a2)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned sp - 16 \/ bv_unsigned sp <= VA)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned a2 \/ bv_unsigned a2 + 8 <= VA)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= VA)%Z ->
  rng_aimg RNG -> rng RNG (bv_unsigned sp - 16) 16 -> rng RNG (bv_unsigned a2) 8 -> rng RNG (bv_unsigned a0) 16 ->
  rng RNG VA (8 * Z.of_nat (length slots)) ->
  evtF bsegs RNG (pop_arg_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (bv_unsigned a0) (bv_unsigned a2) VA slots i ty slot y m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s_pop_arg) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (P1.PopArg.pop_arg_c_w bsegs Rec_AsanUbsan.rec (Symbols.AsanUbsan.Sec.s_rodata + 0x13968) lk_pa_code
    ltac:(rewrite (proj1 (Z.eqb_eq _ _) lk_pa_img); lia) ltac:(rewrite lk_pa_za; lia) ltac:(vm_compute; repeat split)
    ltac:(rewrite (proj1 (Z.eqb_eq _ _) lk_pa_img); lia) lk_pa_ext) as H.
  unfold pop_arg_c.pop_arg.pop_arg_c in H. rewrite (proj1 (Z.eqb_eq _ _) lk_pa_img) in H. exact H.
Qed.
End CANSEC2.
End F_pop_arg.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Namei.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SysPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Module F_syscalls.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt SysPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma __syscall_ret_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s___syscall_ret (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.__syscall_ret_items
  Symbols.AsanUbsan.s____errno_location).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma read_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs Symbols.AsanUbsan.s_read
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.read_items Symbols.AsanUbsan.s___syscall_cp
  Symbols.AsanUbsan.s___syscall_ret).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma close_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs Symbols.AsanUbsan.s_close
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.close_items Symbols.AsanUbsan.s___aio_close
  Symbols.AsanUbsan.s___syscall_cp Symbols.AsanUbsan.s___syscall_ret).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma open_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs Symbols.AsanUbsan.s_open
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.open_items 0x9a560 Symbols.AsanUbsan.s___syscall_cp
  Symbols.AsanUbsan.s___syscall_ret Symbols.AsanUbsan.s___stack_chk_fail_local).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma syscall_cp_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s___syscall_cp (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.syscall_cp_items
  Symbols.AsanUbsan.s___syscall_cp_c).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma sccp_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s___syscall_cp_c OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.sccp_items.
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma errno_location_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s____errno_location
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.errno_location_items.
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma aio_close_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s___aio_close OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.aio_close_items.
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition read_ret (a : read_ans) : word :=
  match a with RdErr _ => Z_to_bv 64 (-1) | RdData bs => Z_to_bv 64 (Z.of_nat (length bs)) end.
Definition close_ret (a : sret) : word :=
  match a with
  | SVal _ => Z_to_bv 64 0
  | SErr e => if (e =? EINTR)%Z then Z_to_bv 64 0 else Z_to_bv 64 (-1)
  end.
Definition close_errno (a : sret) (errv : word) : word :=
  match a with
  | SVal _ => errv
  | SErr e => if (e =? EINTR)%Z then errv else Z_to_bv 64 e
  end.
Definition close_post (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (errv : word) (lo : Z) (m : word -> option byte) (a : sret) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => RNG' = RNG /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (close_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' (errno_addr tp) [C4 (close_errno a errv)].
Lemma close_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd : Z) (errv : word) (lo : Z),
  stk bsegs m lo (bv_unsigned sp) ->
  rw_cells bsegs m (errno_addr tp) [C4 errv] ->
  mem_inv bsegs m ->
  a0 = Z_to_bv 64 fd -> (3 <= fd < 2^32)%Z ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (errno_addr tp) 4 ->
  implA bsegs RNG (enode (NClose fd) dec_close)
       (epostF (close_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.AsanUbsan.s_close) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.close_spec bsegs 0x10000 0x5f7000
    Symbols.AsanUbsan.s___syscall_ret
    Symbols.AsanUbsan.s_read Symbols.AsanUbsan.s_close Symbols.AsanUbsan.s_open Symbols.AsanUbsan.s___syscall_cp
      Symbols.AsanUbsan.s___syscall_cp_c Symbols.AsanUbsan.s____errno_location Symbols.AsanUbsan.s___aio_close
      Symbols.AsanUbsan.s___stack_chk_fail_local 0x9a560 Symbols.AsanUbsan.s___stack_chk_guard (proj1
      __syscall_ret_code_AU)
    (proj2 __syscall_ret_code_AU) (proj1 read_code_AU) (proj2 read_code_AU) (proj1 close_code_AU) (proj2 close_code_AU)
    (proj1 open_code_AU) (proj2 open_code_AU) (proj1 syscall_cp_code_AU) (proj2 syscall_cp_code_AU) (proj1 sccp_code_AU)
    (proj2 sccp_code_AU) (proj1 errno_location_code_AU) (proj2 errno_location_code_AU) (proj1 aio_close_code_AU) (proj2
    aio_close_code_AU)) as LT.
  link_fill LT.
Qed.
Definition open_ret (a : sret) : word :=
  match a with SVal fd => Z_to_bv 64 fd | SErr _ => Z_to_bv 64 (-1) end.
Definition open_errno (a : sret) (errv : word) : word :=
  match a with SVal _ => errv | SErr e => Z_to_bv 64 e end.
Definition open_post (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P : Z) (path : list byte) (errv canary : word) (lo : Z) (m : word -> option byte) (a : sret) (RNG' : footprint)
    : machine_state -> Prop :=
  fun ms' => RNG' = RNG /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (open_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' (errno_addr tp) [C4 (open_errno a errv)]
    /\ bytes_at bsegs m' P (path ++ [Z_to_bv 8 0])
    /\ rw_cells bsegs m' got_ssp [C8 (Z_to_bv 64 ssp_guard)]
    /\ rw_cells bsegs m' ssp_guard [C8 canary]
    /\ match a with SVal fd => (3 <= fd <= 4096)%Z | SErr e => (1 <= e <= 4095)%Z end.
Lemma open_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (path : list byte) (errv canary : word) (lo : Z),
  stk bsegs m lo (bv_unsigned sp) ->
  bytes_at bsegs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) ->
  rw_cells bsegs m (errno_addr tp) [C4 errv] ->
  rw_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] ->
  rw_cells bsegs m ssp_guard [C8 canary] ->
  mem_inv bsegs m ->
  a1 = Z_to_bv 64 0 ->
  ~ In (Z_to_bv 8 0) path ->
  path_has_slash path = false ->
  (lo <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a0)%Z ->
  (ssp_guard + 8 <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= ssp_guard \/ ssp_guard + 8 <= errno_addr tp)%Z ->
  (got_ssp + 8 <= errno_addr tp \/ errno_addr tp + 4 <= got_ssp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  (* at_node NOpen's conjunct: the path and its NUL below TASK_SIZE *)
  (bv_unsigned a0 + Z.of_nat (length path) < 0x800000000000)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (errno_addr tp) 4 ->
  rng RNG (bv_unsigned a0) (Z.of_nat (length path) + 1) ->
  rng_aimg RNG ->
  implA bsegs RNG (enode (NOpen path) dec_open)
       (epostF (open_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) path errv canary lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.AsanUbsan.s_open) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.open_spec bsegs 0x10000 0x5f7000
    Symbols.AsanUbsan.s___syscall_ret
    Symbols.AsanUbsan.s_read Symbols.AsanUbsan.s_close Symbols.AsanUbsan.s_open Symbols.AsanUbsan.s___syscall_cp
      Symbols.AsanUbsan.s___syscall_cp_c Symbols.AsanUbsan.s____errno_location Symbols.AsanUbsan.s___aio_close
      Symbols.AsanUbsan.s___stack_chk_fail_local 0x9a560 Symbols.AsanUbsan.s___stack_chk_guard (proj1
      __syscall_ret_code_AU)
    (proj2 __syscall_ret_code_AU) (proj1 read_code_AU) (proj2 read_code_AU) (proj1 close_code_AU) (proj2 close_code_AU)
    (proj1 open_code_AU) (proj2 open_code_AU) (proj1 syscall_cp_code_AU) (proj2 syscall_cp_code_AU) (proj1 sccp_code_AU)
    (proj2 sccp_code_AU) (proj1 errno_location_code_AU) (proj2 errno_location_code_AU) (proj1 aio_close_code_AU) (proj2
    aio_close_code_AU)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require ABytes.
Module FsKit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Ltac addr_diff_g E A :=
  let k := addr_diff E A in
  let ok := eval vm_compute in (Z.ltb k 65536) in
  lazymatch ok with true => k end.
Ltac solve_load_g :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] =>
    let E := addr_expr a in
    match goal with
    | H : rw_cells segs m ?A ?cs0 |- _ =>
        let k := addr_diff_g E A in
        let kn := eval vm_compute in (Z.to_nat k) in
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          rewrite (rw_cells_read_at segs m A cs kn c0 n a H) by (first [cells_cbv; reflexivity | reflexivity | addr_eq_tac])
        end
    | H : ro_cells segs m ?A ?cs0 |- _ =>
        let k := addr_diff_g E A in
        let kn := eval vm_compute in (Z.to_nat k) in
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with ro_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          rewrite (ro_cells_read_at segs m A cs kn c0 n a H) by (first [cells_cbv; reflexivity | reflexivity | addr_eq_tac])
        end
    | HR : ov_read_bytes segs m ?a' n = Some ?bs |- _ =>
        cbv delta [wa] in HR;
        first [ rewrite HR
              | replace (ov_read_bytes segs m a n) with (Some bs)
                  by (rewrite <- HR; f_equal; word_eq_tac) ]
    end
  end;
  load_post.
Ltac solve_store_g :=
  match goal with
  | |- context [store_ok ?segs ?m ?a ?n] =>
    rewrite ?store_bytes_8', ?store_bytes_4', ?store_bytes_2', ?store_bytes_1';
    let E := addr_expr a in
    match goal with
    | H : rw_cells segs m ?A ?cs0 |- _ =>
        let k := addr_diff_g E A in
        let kn := eval vm_compute in (Z.to_nat k) in
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          rewrite (rw_cells_store_ok_at segs m A cs kn c0 n a H) by (first [cells_cbv; reflexivity | reflexivity | addr_eq_tac]);
          cbv beta iota;
          match goal with
          | |- context [write_to_mem m a ?bs] =>
              replace (write_to_mem m a bs) with (write_to_mem m (wa (A + Z.of_nat kn)) bs) by (f_equal; addr_eq_tac)
          end
        end
    | HS : store_ok segs m ?a' n = true |- _ =>
        cbv delta [wa] in HS;
        first [ rewrite HS
              | replace (store_ok segs m a n) with true
                  by (rewrite <- HS; f_equal; word_eq_tac);
                try replace (write_to_mem m a) with (write_to_mem m a')
                  by (f_equal; word_eq_tac) ];
        cbv beta iota
    end
  end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  disjoint_from W A' n'.
Proof using . ltac2:(PinC.pin_clear []).
  induction W as [|[lo hi] W IH]; intros A n A' n' H H1 H2 H3; cbn in *; [exact I|].
  destruct H as [D H]. split; [lia|]. eapply IH; eauto.
Qed.
Definition dc_at (m : word -> option byte) (A n : Z) : Prop :=
  exists bs, rw_cells bsegs m A [CB (Z.to_nat n) bs].
Lemma dc_at_any2 : forall m m' A n,
  dc_at m A n -> wmono bsegs m m' -> (0 <= A /\ A + n <= 0x10000 \/ 0x5f7000 <= A) -> dc_at m' A n.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' A n [bs [[[WF _] [B0 [B1 BR]]] [W0 [W1 WR]]]] WM HA. cbn [cells_size csize cells_bytes cbytes app Nat.add] in *.
  rewrite app_nil_r in B1, BR. cbn in WF. rewrite Nat.add_0_r in W1, WR.
  assert (RD : forall i, 0 <= i < Z.of_nat (length bs) -> exists b, m' (wa (A + i)) = Some b).
  { intros i Hi. specialize (WR i ltac:(lia)). apply WM in WR.
    rewrite ref_wview_overlay in WR by (rewrite wa_unsigned by lia; lia).
    destruct (m' (wa (A + i))) as [b|]; [exists b; reflexivity| congruence]. }
  assert (BS : forall k, (k <= length bs)%nat -> exists bs' : list byte, length bs' = k /\
            forall i, (i < k)%nat -> m' (wa (A + Z.of_nat i)) = nth_error bs' i).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. intros i Hi. lia.
    - destruct (IH ltac:(lia)) as (bs' & L & E). destruct (RD (Z.of_nat k) ltac:(lia)) as [b Hb].
      exists (bs' ++ [b]). split; [rewrite length_app; cbn; lia|].
      intros i Hi. destruct (Nat.eq_dec i k) as [->|NE].
      + rewrite nth_error_app2 by lia. rewrite L, Nat.sub_diag. cbn. exact Hb.
      + rewrite nth_error_app1 by lia. apply E. lia. }
  destruct (BS (length bs) ltac:(lia)) as (bs' & L & E).
  exists bs'. split; [split; [cbn; destruct WF as [WF _]; split; [lia| exact I]|]|].
  - cbn [cells_bytes cbytes app]. rewrite app_nil_r. split; [lia|]. split; [rewrite L; lia|].
    intros i Hi. unfold mrd. rewrite (E i ltac:(lia)).
    destruct (nth_error bs' i) eqn:N; [reflexivity|]. apply nth_error_None in N. lia.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. apply WM. apply WR. lia.
Qed.
Lemma dc_at_any : forall m m' A n,
  dc_at m A n -> wmono bsegs m m' -> 0x5f7000 <= A -> dc_at m' A n.
Proof using . ltac2:(PinC.pin_clear []). intros m m' A n D W H. eapply dc_at_any2; [exact D | exact W | right; exact H].
  Qed.
Lemma seg_rom_high : forall a : word, 0x5f7000 <= bv_unsigned a -> seg_rom bsegs a = None.
Proof using . ltac2:(PinC.pin_clear []). intros a Ha. unfold seg_rom. rewrite ref_memory_read_none; [reflexivity| cbn;
  lia| lia]. Qed.
Lemma mrd_high : forall m a, 0x5f7000 <= a < 2^64 -> mrd bsegs m (wa a) = m (wa a).
Proof using . ltac2:(PinC.pin_clear []).
  intros m a Ha. unfold mrd. destruct (m (wa a)); [reflexivity|]. apply seg_rom_high. rewrite wa_unsigned by lia. lia.
Qed.
End CANSEC1.
End FsKit.
Module AShadowChunks.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells MachineStepsAndNumberGoals Frame Arr Tac InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import ABytes.
Import C8_2.FsKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma wr_at_sub' : forall m a n a' n', wr_at bsegs m a n -> 0 <= a -> a <= a' -> a' + n' <= a + n -> wr_at bsegs m a' n'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m a n a' n' (W1 & W2 & W3) H0 H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.
Lemma chunks_ablock_shadow : forall m A n,
  0 < n -> A mod 8 = 0 -> 0 <= A -> A + n <= 2^47 ->
  rw_cells bsegs m (shad A) [CB (Z.to_nat (n / 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (n / 8)))] ->
  (n mod 8 <> 0 -> rw_cells bsegs m (shad A + n / 8) [C1 (Z_to_bv 8 (n mod 8))]) ->
  ablock_shadow m A n.
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n Hn AL A0 AH BODY LAST g Hg0 Hg.
  assert (S0 : 0x5f7000 <= shad A /\ shad A + n / 8 < 2^62) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (DB : 0 <= n / 8 /\ 8 * (n / 8) <= n /\ n < 8 * (n / 8) + 8 /\ n mod 8 = n - 8 * (n / 8)) by (Z.div_mod_to_equations; lia).
  destruct DB as (D1 & D2 & D3 & D6). destruct S0 as [S0 S1].
  destruct (Z.leb_spec (8 * g + 8) n) as [LE|GT].
  -
    destruct BODY as [[_ [B0 [B1 BR]]] _]. cbn [cells_bytes cbytes] in B1, BR. rewrite app_nil_r in B1, BR.
    rewrite repeat_length in B1, BR.
    specialize (BR (Z.to_nat g) ltac:(lia)). rewrite Z2Nat.id in BR by lia. rewrite <- mrd_high by lia. rewrite BR.
    rewrite nth_error_repeat by lia. reflexivity.
  -
    assert (g = n / 8) as -> by lia. assert (NE : n mod 8 <> 0) by lia.
    rewrite <- mrd_high by lia. pose proof (rw_cells_read bsegs m _ _ 0%nat (C1 (Z_to_bv 8 (n mod 8))) (LAST NE) eq_refl) as R.
    cbn [csize cbytes] in R. rewrite Z.add_0_r in R.
    rewrite ov_rdn in R. cbn [rdn] in R.
    destruct (mrd bsegs m (wa (shad A + n / 8))) as [b|] eqn:E; [| unfold mrd in E; rewrite E in R; discriminate].
    unfold mrd in E. rewrite E in R. injection R as ->. rewrite <- D6. reflexivity.
Qed.
End CANSEC1.
End AShadowChunks.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require MonadF.
Module MonadF.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Exec ITree Nodes Decode
  SysStep.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Exec ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto.
Import C8_1.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Section ImplFLaws.
  Context {node : Type}.
  Variable segs : list Segment.
  Variable atn : node -> footprint -> machine_state -> Prop.
  Variable fst_ : node -> resp -> footprint -> footprint -> Prop.
  Local Notation implF := (@ITreeA.implF node segs atn fst_ _).
  Lemma implF_bind_assoc_rev : forall {A B C} RNG (t : itree node A) (g : A -> itree node B) (f : B -> itree node C) Q ms,
    implF RNG (ITree.bind node (ITree.bind node t g) f) Q ms -> implF RNG (ITree.bind node t (fun x => ITree.bind node (g x) f)) Q ms.
  Proof using node segs atn fst_. ltac2:(PinC.pin_clear [@node; @segs; @atn; @fst_]).
    intros A B C RNG t; revert RNG. induction t as [r|n k IH]; intros RNG g f Q ms H; cbn [ITree.bind] in *.
    - exact H.
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. apply IH. apply Hk. exact HF.
  Qed.
  Fixpoint tforall {A} (P : A -> Prop) (t : itree node A) : Prop :=
    match t with
    | ITree.Ret r => P r
    | Vis n k => forall x, tforall P (k x)
    end.
  Lemma tforall_bind : forall {A B} (P : A -> Prop) (P' : B -> Prop) (t : itree node A) (f : A -> itree node B),
    tforall P t -> (forall a, P a -> tforall P' (f a)) -> tforall P' (ITree.bind node t f).
  Proof using node. ltac2:(PinC.pin_clear [@node]).
    induction t as [r|n k IH]; intros f H Hf; cbn in *; [apply Hf; exact H|].
    intros x. apply IH; [apply H | exact Hf].
  Qed.
  Lemma implF_bind_ext2 : forall {A B C} RNG (P : A -> Prop) (t : itree node A) (f : A -> itree node B) (g : A -> itree node C) Q1 Q2 ms,
    tforall P t ->
    (forall a RNG' ms', P a -> implF RNG' (f a) Q1 ms' -> implF RNG' (g a) Q2 ms') ->
    implF RNG (ITree.bind node t f) Q1 ms -> implF RNG (ITree.bind node t g) Q2 ms.
  Proof using node segs atn fst_. ltac2:(PinC.pin_clear [@node; @segs; @atn; @fst_]).
    intros A B C RNG P t; revert RNG. induction t as [r|n k IH]; intros RNG f g Q1 Q2 ms HP HK H; cbn [ITree.bind tforall] in *.
    - apply HK; [exact HP| exact H].
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. eapply IH; [apply HP| exact HK| apply Hk; exact HF].
  Qed.
  Lemma implF_bind_elim : forall {A B} RNG (P : A -> Prop) (t : itree node A) (h : A -> itree node B) Q1 Q2 ms,
    tforall P t ->
    (forall r RNG' ms', P r -> implF RNG' (h r) Q1 ms' -> evtF segs RNG' (Q2 r RNG') ms') ->
    implF RNG (ITree.bind node t h) Q1 ms -> implF RNG t Q2 ms.
  Proof using node segs atn fst_. ltac2:(PinC.pin_clear [@node; @segs; @atn; @fst_]).
    intros A B RNG P t; revert RNG. induction t as [r|n k IH]; intros RNG h Q1 Q2 ms HP Hh H; cbn [ITree.bind tforall] in *.
    - cbn. apply (Hh r); [exact HP | exact H].
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. eapply IH; [apply HP | exact Hh | apply Hk; exact HF].
  Qed.
  Lemma implF_tforall : forall {A} RNG (P : A -> Prop) (t : itree node A) Q ms,
    tforall P t -> implF RNG t Q ms -> implF RNG t (fun a RNG' ms' => Q a RNG' ms' /\ P a) ms.
  Proof using node segs atn fst_. ltac2:(PinC.pin_clear [@node; @segs; @atn; @fst_]).
    intros A RNG P t; revert RNG. induction t as [r|n k IH]; intros RNG Q ms HP H; cbn [tforall] in *.
    - cbn in *. eapply evtF_mono; [exact H|]. cbn. intros ms' HQ. split; [exact HQ| exact HP].
    - cbn in H |- *. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. apply IH; [apply HP| apply Hk; exact HF].
  Qed.
End ImplFLaws.
Lemma implA_implS : forall {R} RNG (t : itree node R) (Q : R -> footprint -> machine_state -> Prop) ms,
  implA bsegs RNG t Q ms -> implS bsegs RNG t Q ms.
Proof using . ltac2:(PinC.pin_clear []).
  intros R RNG t; revert RNG. induction t as [r|n k IH]; intros RNG Q ms H; cbn in *; [exact H|].
  eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp RNG' HF. apply IH. apply Hk. exact (fstepS_fstepA _ _ _ _ HF).
Qed.
Section ImplAM.
  Context {St : Type}.
  Local Notation M := (Monad.M St).
  Local Open Scope mspec_scope.
  Lemma implAM_fold : forall {A} RNG (c : M A) s Q ms, implS bsegs RNG (c s) (epostF (postF RNG Q)) ms -> implAM RNG c s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. exact H. Qed.
  Lemma implAM_unfold : forall {A} RNG (c : M A) s Q ms, implAM RNG c s Q ms -> implS bsegs RNG (c s) (epostF (postF RNG Q)) ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. exact H. Qed.
  Lemma implAM_retF : forall {A} RNG (Q : A -> St -> machine_state -> Prop) (p : A * St) ms,
    evtF bsegs RNG (Q (fst p) (snd p)) ms -> implS bsegs RNG (Ret (Ok p)) (epostF (postF RNG Q)) ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A RNG Q [a s] ms H. apply implF_ret_ok. cbn. eapply evtF_mono;
    [exact H|]. intros; split; auto. Qed.
  Lemma implAM_unr : forall {A} RNG s (Q : A -> St -> machine_state -> Prop) ms, implAM RNG munr s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. unfold implAM, munr. apply implF_ret_unr. Qed.
  Lemma implAM_assoc : forall {A B C} RNG (a : M A) (b : A -> M B) (k : B -> M C) s Q ms,
    implAM RNG (mbind a (fun x => mbind (b x) k)) s Q ms -> implAM RNG (mbind (mbind a b) k) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. apply implAM_bind_assoc. exact H. Qed.
  Lemma implAM_ret_l : forall {A B} RNG (v : A) (k : A -> M B) s Q ms,
    implAM RNG (k v) s Q ms -> implAM RNG (mbind (mret v) k) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. exact H. Qed.
  Lemma implAM_unr_l : forall {A B} RNG (k : A -> M B) s Q ms, implAM RNG (mbind munr k) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. apply implAM_unr. Qed.
  Lemma implAM_upd_l : forall {B} RNG (f : St -> St) (k : unit -> M B) s Q ms,
    implAM RNG (k tt) (f s) Q ms -> implAM RNG (mbind (mupd f) k) s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. exact H. Qed.
  Lemma implAM_post_evt'' : forall {A} RNG (c : M A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
    implAM RNG c s Q ms -> (forall a s' ms', Q a s' ms' -> evtF bsegs RNG (Q' a s') ms') -> implAM RNG c s Q' ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. eapply implAM_post_evt; eauto. Qed.
End ImplAM.
End CANSEC1.
Arguments implAM {St A} RNG c s Q ms.
Arguments postF {St A} RNG Q _ _ _ /.
Ltac ienterF := lazymatch goal with |- implAM _ _ _ _ _ => apply implAM_from_evt | |- ITreeA.implF _ _ _ _ _ _ _ => apply implF_from_evtF | _ => idtac end.
Ltac ileaveF := lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end;
                lazymatch goal with
                | |- ITreeA.implF _ _ _ ?RNG (?c ?s) (epostF (postF ?RNG' ?Q)) ?ms => change (implAM RNG c s Q ms)
                | _ => idtac end.
End MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Printf_mlib.
Module MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Export TreeEq.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Exec ITree Nodes.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Exec ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto.
Import C8_1.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Section ImplFTeq.
  Context {node : Type}.
  Variable segs : list Segment.
  Variable atn : node -> footprint -> machine_state -> Prop.
  Variable fst_ : node -> resp -> footprint -> footprint -> Prop.
  Local Notation implF := (@ITreeA.implF node segs atn fst_ _).
  Lemma implF_teq : forall {A} RNG (t t' : itree node A) Q ms, teq t t' -> implF RNG t Q ms -> implF RNG t' Q ms.
  Proof using node segs atn fst_. ltac2:(PinC.pin_clear [@node; @segs; @atn; @fst_]).
    intros A RNG t t' Q ms H; revert RNG ms. induction H as [r|n k k' Hk IH]; intros RNG ms Hi; cbn in *.
    - exact Hi.
    - eapply evtF_mono; [exact Hi|]. intros ms1 [Hat HK]. split; [exact Hat|]. intros rsp RNG' HF. apply IH. apply HK. exact HF.
  Qed.
End ImplFTeq.
Section MTeq.
  Context {St : Type}.
  Local Notation M := (Monad.M St).
  Lemma implAM_teq : forall {A} RNG (c c' : M A) s Q ms, mteq c c' -> implAM RNG c s Q ms -> implAM RNG c' s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A RNG c c' s Q ms H Hi. unfold implAM in *. eapply implF_teq;
    [apply H | exact Hi]. Qed.
End MTeq.
End CANSEC1.
Ltac massocF :=
  repeat lazymatch goal with
  | |- implAM _ (mbind (mbind _ _) _) _ _ _ => apply implAM_assoc
  | |- implAM _ (mbind (mret _) _) _ _ _ => apply implAM_ret_l
  end.
End MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require FmtFp Printf_model
  Printf_fmts Printf_pieces.
Module Printf_outsA.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Exec ITree Nodes.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Exec ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto.
Import C8_1.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF C8_2.MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Section OutsTeq.
  Context {St : Type}.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.
  Local Notation outsk := (outsk OUT).
  Lemma outsk_cong : forall {B} ps (k1 k2 : M St B), mteq k1 k2 -> mteq (outsk ps k1) (outsk ps k2).
  Proof using St OUT. ltac2:(PinC.pin_clear [@St; @OUT]).
    induction ps as [|p ps IH]; intros k1 k2 H; cbn [Printf_pieces.outsk]; [exact H|].
    apply mteq_cong. intros _. apply IH. exact H.
  Qed.
  Lemma mteq_seq_unit : forall {B} (a : M St unit) (k : unit -> M St B), mteq (mbind a k) (a ;;; k tt).
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros B a k. apply mteq_cong. intros []. apply mteq_refl. Qed.
  Lemma mpad_outs_teq : forall {B} c w l fl pp (K : unit -> M St B),
    pad_pieces c w l fl = Some pp -> mteq (mbind (mpad OUT c w l fl) K) (outsk pp (K tt)).
  Proof using St OUT. ltac2:(PinC.pin_clear [@St; @OUT]).
    intros B c w l fl pp K P. unfold mpad, pad_pieces in *.
    destruct (negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l))%bool.
    - inversion P; subst. cbn [Printf_pieces.outsk]. apply mteq_ret_l.
    - destruct (256 <=? w - l); [discriminate|]. inversion P; subst. cbn [Printf_pieces.outsk]. apply mteq_seq_unit.
  Qed.
  Lemma mteq_assoc_l : forall {A B C} (a : M St A) (b : A -> M St B) (k : B -> M St C) (t : M St C),
    mteq (mbind a (fun x => mbind (b x) k)) t -> mteq (mbind (mbind a b) k) t.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A B C a b k t H. eapply mteq_trans; [apply mteq_assoc | exact H].
    Qed.
  Lemma conv_tail_outs_teq : forall {B} cnt fl w p prefix body ps r (K : Z -> M St B),
    tail_pieces cnt fl w p prefix body = Some (ps, r) ->
    mteq (mbind (conv_tail OUT cnt fl w p prefix body) K) (outsk ps (K r)).
  Proof using St OUT. ltac2:(PinC.pin_clear [@St; @OUT]).
    intros B cnt fl w p prefix body ps r K T. unfold conv_tail, tail_pieces in *. cbv zeta in T. cbv zeta.
    destruct (INT_MAX - zlength prefix <? Z.max p (zlength body)); [discriminate|].
    destruct (INT_MAX - cnt <? Z.max w (zlength prefix + Z.max p (zlength body))); [discriminate|].
    destruct (pad_pieces 32 _ _ fl) as [p1|] eqn:P1; [|discriminate].
    destruct (pad_pieces 48 _ _ (Z.lxor fl ZERO_PAD)) as [p2|] eqn:P2; [|discriminate].
    destruct (pad_pieces 48 _ _ 0) as [p3|] eqn:P3; [|discriminate].
    destruct (pad_pieces 32 _ _ (Z.lxor fl LEFT_ADJ)) as [p4|] eqn:P4; [|discriminate].
    inversion T; subst. clear T.
    match goal with |- mteq _ (outsk ?L (K ?rr)) =>
      replace (outsk L (K rr)) with (outsk p1 (OUT prefix ;;; outsk p2 (outsk p3 (OUT body ;;; outsk p4 (K rr)))))
        by (rewrite ?outsk_app; cbn [Printf_pieces.outsk]; rewrite ?outsk_app; cbn [Printf_pieces.outsk]; reflexivity) end.
    apply mteq_assoc_l. eapply mteq_trans; [apply (mpad_outs_teq _ _ _ _ _ _ P1)|]. apply outsk_cong.
    apply mteq_assoc_l. apply mteq_cong. intros _.
    apply mteq_assoc_l. eapply mteq_trans; [apply (mpad_outs_teq _ _ _ _ _ _ P2)|]. apply outsk_cong.
    apply mteq_assoc_l. eapply mteq_trans; [apply (mpad_outs_teq _ _ _ _ _ _ P3)|]. apply outsk_cong.
    apply mteq_assoc_l. apply mteq_cong. intros _.
    apply mteq_assoc_l. eapply mteq_trans; [apply (mpad_outs_teq _ _ _ _ _ _ P4)|]. apply outsk_cong.
    apply mteq_ret_l.
  Qed.
  Lemma conv_int_outs_teq : forall {B} cnt fl w p xp argi prefix body ps r (K : Z -> M St B),
    int_pieces cnt fl w p xp argi prefix body = Some (ps, r) ->
    mteq (mbind (conv_int OUT cnt fl w p xp argi prefix body) K) (outsk ps (K r)).
  Proof using St OUT. ltac2:(PinC.pin_clear [@St; @OUT]).
    intros B cnt fl w p xp argi prefix body ps r K T. unfold conv_int, int_pieces in *.
    destruct (xp && (p <? 0))%bool; [discriminate|]. cbv zeta in T. cbv zeta.
    destruct ((argi =? 0) && (p =? 0))%bool; eapply conv_tail_outs_teq; eassumption.
  Qed.
  Lemma conv_outs_teq : forall {B} cnt d a ps r (K : Z -> M St B),
    conv_pieces cnt d a = Some (ps, r) ->
    mteq (mbind (conv OUT OUTFP cnt d a) K) (outsk ps (K r)).
  Proof using St OUT OUTFP. ltac2:(PinC.pin_clear [@St; @OUT; @OUTFP]).
    intros B cnt d a ps r K T. unfold conv, conv_pieces in *. cbv zeta in T. cbv zeta.
    destruct a as [str|i|u|dd].
    - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
      destruct ((d_p d <? 0) && (INT_MAX <=? zlength str))%bool; [discriminate|].
      eapply conv_tail_outs_teq; eassumption.
    - destruct (negb (d_ty d =? T_INT)); [discriminate|].
      destruct (INTMAX_MAX <? i mod 2 ^ 64);
        [|destruct (negb (Z.land _ MARK_POS =? 0)); [|destruct (negb (Z.land _ PAD_POS =? 0))]];
        eapply conv_int_outs_teq; eassumption.
    - destruct (negb (d_ty d =? T_UINT)); [discriminate|].
      destruct (d_t d =? 117); eapply conv_int_outs_teq; eassumption.
    - discriminate.
  Qed.
  Lemma printf_loop_outs_teq : forall {B} fuel s args cnt ps r (k : Z -> M St B),
    printf_pieces_loop fuel s args cnt = Some (ps, r) ->
    mteq (mbind (printf_loop OUT OUTFP fuel s args cnt) k) (outsk ps (k r)).
  Proof using St OUT OUTFP. ltac2:(PinC.pin_clear [@St; @OUT; @OUTFP]).
    induction fuel as [|fuel IH]; intros s args cnt ps r k P; [discriminate|].
    cbn [printf_pieces_loop] in P. cbn [printf_loop].
    destruct s as [|c s1]; [discriminate|].
    destruct (c =? 0). { inversion P; subst. cbn [Printf_pieces.outsk]. apply mteq_ret_l. }
    cbv zeta in P. cbv zeta. remember (lit_run (c :: s1)) as lit eqn:Hlit. clear Hlit.
    destruct (skipn (Datatypes.length lit) (c :: s1)) as [|c1 s2]; [discriminate|].
    destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate|].
    destruct (0 <? zlength lit).
    - destruct (INT_MAX - cnt <? zlength lit); [discriminate|].
      destruct (printf_pieces_loop fuel (c1 :: s2) args (cnt + zlength lit)) as [[ps' r']|] eqn:R; [|discriminate].
      inversion P; subst. clear P. cbn [Printf_pieces.outsk].
      apply mteq_assoc_l. apply mteq_cong. intros _. eapply IH. exact R.
    - destruct (parse_dir s2) as [[d s3]|]; [|discriminate]. destruct args as [|a args']; [discriminate|].
      destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
      destruct (printf_pieces_loop fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
      inversion P; subst. clear P.
      match goal with |- mteq _ (outsk ?L (k ?rr)) =>
        replace (outsk L (k rr)) with (outsk [[]] (outsk ps1 (outsk ps2 (k rr)))) by (rewrite <- !outsk_app; reflexivity) end.
      cbn [Printf_pieces.outsk].
      apply mteq_assoc_l. apply mteq_cong. intros _.
      apply mteq_assoc_l. eapply mteq_trans; [apply (conv_outs_teq _ _ _ _ _ _ C)|]. apply outsk_cong.
      eapply IH. exact R.
  Qed.
  Theorem printf_model_outs_teq : forall {B} fmt args ps r (k : Z -> M St B),
    printf_pieces fmt args = Some (ps, r) -> mteq (mbind (printf_model OUT OUTFP fmt args) k) (outsk ps (k r)).
  Proof using St OUT OUTFP. ltac2:(PinC.pin_clear [@St; @OUT; @OUTFP]). intros B fmt args ps r k P. eapply
    printf_loop_outs_teq. exact P. Qed.
  Theorem printf_model_outsA : forall {B} RNG fmt args ps r (k : Z -> M St B) st Q ms,
    printf_pieces fmt args = Some (ps, r) ->
    implAM RNG (mbind (printf_model OUT OUTFP fmt args) k) st Q ms -> implAM RNG (outsk ps (k r)) st Q ms.
  Proof using St OUT OUTFP. ltac2:(PinC.pin_clear [@St; @OUT; @OUTFP]). intros B RNG fmt args ps r k st Q ms P H. eapply
    implAM_teq; [apply (printf_model_outs_teq _ _ _ _ _ P) | exact H]. Qed.
End OutsTeq.
End CANSEC1.
End Printf_outsA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require RtCells.
Module RtCells.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::=
  C8_1.Defaults_Step.is_concrete_map_default R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::=
  C8_1.Defaults_Step.map_cbv_get_default.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::=
  C8_1.Defaults_Step.map_cbv_set_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  C8_1.Defaults_Step.mem_after_store_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::=
  C8_1.Defaults_Step.mem_after_store_opt_default.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::=
  MachineStepsAndNumberGoals.Step.solve_load_base.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv
  m ro ::= C8_1.Defaults_Step.step_core_default segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= C8_1.Defaults_Step.transport_chunks_default segs m a bs.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::=
  MachineStepsAndNumberGoals.Step.step;
  MachineStepsAndNumberGoals.ZBridge.zsimp.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Notation rt_got m :=
  (rw_cells bsegs m 0x998c8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv
    64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address);
                              C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                                Symbols.AsanUbsan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                                Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE)]).
Notation rt_got_ric m := (rw_cells bsegs m 0x9a440 [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s__ZN6__asan21replace_intrin_cachedE)]).
Notation rt_shbase m := (rw_cells bsegs m Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64
  0x7fff8000)]).
Notation rt_inited m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8
  1)]).
Notation rt_layout m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff);
  C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Notation rt_real_mem m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_memcpy); C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memset)]).
Notation rt_real_read m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception9real_readE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_read)]).
Notation rt_real_printf m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception12real_vprintfE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_vprintf); C8 (Z_to_bv 64 Symbols.AsanUbsan.s_vfprintf)]).
End RtCells.
From LinuxProcessSemantics.LinuxProcessSem Require StackLayout.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes RegsEquiv.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BothExit.
Module AF_atexit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes ITree Nodes Decode SysStep RegsEquiv InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Import BothExit.AF_atexit.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition AATEXIT : Z := 0x892dc.
Local Ltac tr AG HP H := eapply rw_cells_magree; [exact AG| exact H| intros a Ha; apply HP; cbn in Ha; lia].
Lemma atx_cells1w_agree : forall (P : Z -> Prop) m m', magree bsegs P m m' -> (forall a, atx_addrA a -> P a) -> atx_cells1w m -> atx_cells1w m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP (H & F1 & A1). split; [exact (atx_cells1_agree P m m' AG HP H)|].
  unfold atx_addrA, AATX, AATX_N in *. split; [tr AG HP F1| tr AG HP A1].
Qed.
Lemma atx_cells1w_1 : forall m, atx_cells1w m -> atx_cells1 m.  Proof using . ltac2:(PinC.pin_clear []). intros m [H _];
  exact H. Qed.
Definition atexitA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (AATX, AATX + AATX_N)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ atx_cells2 m'.
Definition atexit_guard_specA_stmt : Prop :=
  forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (cdt thr sec : byte) (tm1 w1 w2 : word),
    stk bsegs m lo (bv_unsigned sp) ->
    atx_cells1 m ->
    rw_cells bsegs m (AATX + 40) [C8 w1] -> rw_cells bsegs m (AATX + 296) [C8 w2] ->
    rw_cells bsegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    mem_inv bsegs m ->
    a0 = Z_to_bv 64 AAEF_GUARD ->
    (lo <= bv_unsigned sp - 48)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG ->
    evtF bsegs RNG (atexitA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AATEXIT) fc None m (seg_rom bsegs)).
End CANSEC1.
End AF_atexit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require F_fmt_fp_lib.
Module AF_atexit_proof.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes ITree Nodes Decode SysStep RegsEquiv InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StrwF SysStepF StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
Import BothExit.AF_atexit.
Import C8_2.AF_atexit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac sort_lits :=
  repeat (match goal with H : rw_cells bsegs _ (Zpos ?p) _ |- _ =>
            tryif (match goal with H' : rw_cells bsegs _ (Zpos ?p') _ |- _ =>
                     lazymatch eval vm_compute in (Z.ltb (Zpos p') (Zpos p)) with true => idtac | false => fail end end)
            then fail
            else (move H at bottom; lazymatch type of H with ?T => change T with (sf_hide T) in H end)
          end); sf_unhide.
Ltac hstep := sort_lits; zstep; fix_lit_store.
Ltac astep := hstep; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to p := repeat (tryif at_pc p then fail else astep).
Ltac nlit := try rewrite !sx32_lit by lia; try rewrite !swrap32_small by lia; try rewrite !Z.add_0_r.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Local Ltac lits_in H :=
  unfold atx_cells1, atx_cells2, atx_cellsR, AATX, AATX_N, AATX_CALL, ACOV_HOOK, AAEF_GUARD, AAEF_INCB, ALIBC, ACOV_FLAG in H;
  let x := eval cbv in AATX in
  repeat match type of H with context [(x + ?b)%Z] => let v := eval vm_compute in (x + b)%Z in change (x + b)%Z with v in H end.
Theorem atexit_guard_proofA : atexit_guard_specA_stmt.
Proof using . ltac2:(PinC.pin_clear []).
  red. intros until w2. intros ST AX F1 A1 LIBC MI -> LO KH RSTK RIMG.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. unfold KHIGH in KH.
  lits_in AX. lits_in F1. lits_in A1. unfold ALIBC in LIBC. unfold AAEF_GUARD, AATEXIT.
  destruct AX as (AX1 & AX2 & AX3 & AX4 & AX5 & AX6 & AX7).
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (AATX, AATX + AATX_N)]%Z m) as MU. unfold AATX, AATX_N in MU.
  pose proof (wmono_refl bsegs m) as WM.
  hstep. carve_frame 48%nat ST. do 5 hstep.
  do 6 hstep.
  hstep. hstep. hstep. change (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true. hstep.
  hstep. hstep. hstep. change (zxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_false.
  astep. astep.
  hstep. nlit. astep. astep.
  do 9 hstep.
  hstep. hstep. hstep. astep. hstep.
  hstep. do 5 hstep. release_frame FR ST (bv_unsigned sp). hstep. hstep.
  unfold atexitA_post, atx_cells2, AATX, AATX_N, AATX_CALL, ACOV_HOOK, AAEF_GUARD. cbn [Z.add]. sys_finish.
Qed.
Theorem funcs_on_exit_proofA : funcs_on_exit_specA_stmt.
Proof using . ltac2:(PinC.pin_clear []).
  red. intros until tm1. intros ST AX LIBC COV MI LO KH RSTK RIMG.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. unfold KHIGH in KH.
  unfold ALIBC in LIBC. unfold ACOV_FLAG in COV. unfold AFUNCS_ON_EXIT.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (AATX, AATX + 24)]%Z m) as MU. unfold AATX in MU.
  pose proof (wmono_refl bsegs m) as WM.
  destruct AX as [AX|[AX CB0]]; lits_in AX; [| lits_in CB0].
  -
    destruct AX as (AX1 & AX2 & AX3 & AX4 & AX5 & AX6 & AX7).
    hstep. carve_frame 48%nat ST. do 5 hstep.
    do 5 hstep. hstep. hstep. hstep. change (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true. hstep.
    astep. astep. hstep. nlit. hstep.
    hstep. nlit. change (1 + -1)%Z with 0%Z. hstep. astep.
    hstep. hstep. hstep. nlit. hstep. hstep.
    hstep. hstep. hstep. astep. hstep.
    do 7 hstep. change (zxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true. hstep.
    do 5 hstep. change (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true. hstep.
    hstep. nlit. hstep. nlit. change (0 + -1)%Z with (-1)%Z. hstep. astep.
    hstep. hstep. hstep. hstep. hstep. hstep. astep.
    hstep. hstep. hstep. do 5 hstep. release_frame FR ST (bv_unsigned sp). hstep. hstep.
    hstep. astep. hstep.
    unfold funcs_on_exitA_post, AATX. cbn [Z.add]. sys_finish.
  -
    destruct AX as (AX1 & AX2 & AX3 & AX4 & AX5 & AX6 & AX7 & AX8 & AX9).
    hstep. carve_frame 48%nat ST. do 5 hstep.
    do 5 hstep. hstep. hstep. hstep. change (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true. hstep.
    astep. astep. hstep. nlit. hstep.
    hstep. nlit. change (2 + -1)%Z with 1%Z. hstep. astep.
    hstep. hstep. hstep. nlit. hstep. hstep.
    hstep. hstep. hstep. astep. hstep.
    do 6 hstep. change (zxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_false. hstep.
    do 5 hstep. change (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true. hstep.
    hstep. nlit. hstep. nlit. change (1 + -1)%Z with 0%Z. hstep. astep.
    hstep. hstep. hstep. nlit. hstep. hstep.
    hstep. hstep. hstep. astep. hstep.
    do 7 hstep. change (zxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true. hstep.
    do 5 hstep. change (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true. hstep.
    hstep. nlit. hstep. nlit. change (0 + -1)%Z with (-1)%Z. hstep. astep.
    hstep. hstep. hstep. hstep. hstep. hstep. astep.
    hstep. hstep. hstep. do 5 hstep. release_frame FR ST (bv_unsigned sp). hstep. hstep.
    hstep. astep. hstep.
    unfold funcs_on_exitA_post, AATX. cbn [Z.add]. sys_finish.
Qed.
End CANSEC1.
End AF_atexit_proof.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_m2s F_mem_is_zero.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require RipPShared.
Module F_rip.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_m2s
  F_mem_is_zero.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt RipPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac acc_enrich ::= rewrite ?shad_div in *; unfold ASHOFF, KLOW, KHIGH, KEND in *; rewrite ?Z.shiftr_div_pow2 in * by lia.
Section CANSEC1.
Context {rc : runConstT}.
Lemma __asan_region_is_poisoned_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s___asan_region_is_poisoned
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.RipPShared.__asan_region_is_poisoned_items 0x998d8 0x998e0 0x998e8
  0x998f0 Symbols.AsanUbsan.Sec.s_text_p224e4 Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm 0x998d0 0x1f256
    Symbols.AsanUbsan.Sec.s_rodata_pfef7 Symbols.AsanUbsan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    (Symbols.AsanUbsan.Sec.s_rodata + 0x507e)%Z).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC2.
Context {rc : runConstT}.
Definition rip_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp).
Lemma rip_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 80)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_layout m ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) ->
  (bv_unsigned a1 <= 2^40)%Z ->
  rng_aimg RNG ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (shad (bv_unsigned a0)) (shad (bv_unsigned a0 + bv_unsigned a1 - 1) + 1 - shad (bv_unsigned a0)) ->
  evtF bsegs RNG (rip_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s___asan_region_is_poisoned) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.RipPShared.rip_spec bsegs 0x10000 0x5f7000
    Symbols.AsanUbsan.s___asan_region_is_poisoned
    Symbols.AsanUbsan.Sec.s_text_p224e4 Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm 0x1f256
      Symbols.AsanUbsan.Sec.s_rodata_pfef7 Symbols.AsanUbsan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
      (Symbols.AsanUbsan.Sec.s_rodata + 0x507e)%Z 0x998c8 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE
      Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE
    Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE Symbols.AsanUbsan.Sec.s_rodata_pf624
      (Symbols.AsanUbsan.Sec.s_rodata + 0x6c5a)%Z (Symbols.AsanUbsan.Sec.s_rodata + 0x31e6)%Z
    (Symbols.AsanUbsan.Sec.s_rodata + 0x811e)%Z (proj1 __asan_region_is_poisoned_code_AU) (proj2
    __asan_region_is_poisoned_code_AU)) as LT.
  link_fill LT.
Qed.
End CANSEC2.
End F_rip.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require TriPShared.
Module F_tryinit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt TriPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN6__asan18TryAsanInitFromRtlEv_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s__ZN6__asan18TryAsanInitFromRtlEv
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.TriPShared._ZN6__asan18TryAsanInitFromRtlEv_items
  Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition tryinit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rt_inited m'.
Lemma tryinit_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z -> (KHIGH <= lo)%Z ->
  rt_inited m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF bsegs RNG (tryinit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan18TryAsanInitFromRtlEv) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.TriPShared.tryinit_spec bsegs 0x10000 0x5f7000
    Symbols.AsanUbsan.s__ZN6__asan18TryAsanInitFromRtlEv
    Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv (proj1
      _ZN6__asan18TryAsanInitFromRtlEv_code_AU) (proj2 _ZN6__asan18TryAsanInitFromRtlEv_code_AU))
    as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_tryinit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Stdio_pure.
Module I_fwrite.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
Import C8_2.F_rip C8_2.F_tryinit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= first [ solve_load_guarded | solve_load_image ].
Local Ltac solve_store ::= solve_store_guarded.
Ltac iprem :=
  lazymatch goal with
  | |- evtF _ _ _ _ => idtac
  | |- mem_inv _ _ => first [assumption | eassumption]
  | |- context [bv_unsigned (Z_to_bv 64 _)] => rewrite !unsigned_lit by lia; iprem
  | |- stk _ _ _ _ => first [assumption | eassumption]
  | |- rw_cells _ _ _ _ => rewrite ?Z_to_bv_bv_unsigned; first [assumption | eassumption]
  | |- shadow_bytes _ _ _ _ => first [assumption | eassumption]
  | |- bytes_at _ _ _ _ => first [assumption | eassumption]
  | |- unpoisoned _ _ _ => first [assumption | eassumption]
  | |- wr_at _ _ _ _ => first [assumption | eassumption]
  | |- app_blk _ _ => first [assumption | eassumption]
  | |- Forall _ _ => first [assumption | eassumption]
  | |- _ = Z_to_bv 64 _ => first [reflexivity | assumption | symmetry; assumption]
  | |- rng _ _ _ => first [ assumption | match goal with H : rng _ _ _ |- _ => eapply rng_sub'; [exact H | unfold KHIGH, sf_hide in *; lia] end ]
  | |- _ => unfold KHIGH, sf_hide in *; first [assumption | lia]
  end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation rt_real_fwrite m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_fwriteE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_fwrite)]).
Section CANSEC1.
Context {rc : runConstT}.
Definition fwrite_i_mid (ra sp gp tp s0 s1 a0 a1 a2 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 x14 x15 x16 x17 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 0x445e8) (Z_to_bv 64 (bv_unsigned sp - 2128)) gp tp t0 t1 t2
                  sp a1 a0 a1 a2 a3 x14 x15 x16 x17
                  a0 a3 a2 (Z_to_bv 64 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.AsanUbsan.s_fwrite) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 2144, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp - 2128) /\ stk bsegs m' (bv_unsigned sp - 2128) (bv_unsigned sp - 56)
    /\ rw_cells bsegs m' (bv_unsigned sp - 56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ rt_inited m'.
Section FWRITE_PRE.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z).
  Hypothesis MI : mem_inv bsegs m.
  Hypothesis ST : stk bsegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2144)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis INI : rt_inited m.
  Hypothesis RFW : rt_real_fwrite m.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Lemma fwrite_i_pre :
    evtF bsegs RNG (fwrite_i_mid ra sp gp tp s0 s1 a0 a1 a2 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.AsanUbsan.s____interceptor_fwrite) fc None m (seg_rom bsegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    lo MI ST LO KLO INI RFW RI RSTK. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1;
    @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m;
    @lo; @MI; @ST; @LO; @KLO; @INI; @RFW; @RI; @RSTK; @STM; @R1; @FR; @GOT; @SHB; @LAY; @UNP; @WR1]).
    pose proof (munch_refl [(bv_unsigned sp + -2144, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl bsegs m) as WM.
    assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption). unfold KHIGH in KLO.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2144) 2144) by (eapply rng_sub'; [exact RSTK| lia]).
    pose proof MI as MIc. pose proof ST as ST0. pose proof INI as INIc. pose proof RFW as RFWc.
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in INI; change (?P) with (sf_hide P) in RFW.
    carve_frame 56%nat ST0.
    destruct (stk_split _ _ lo (bv_unsigned sp + -2128) _ ST0 ltac:(lia)) as [ST1 STM]. clear ST0.
    do 14 zstep. zstep.
    call_sp tryinit_spec. all: iprem.
    do 7 zstep. zstep.
    apply evtF_done. unfold fwrite_i_mid.
    replace (bv_unsigned sp - 2128)%Z with (bv_unsigned sp + -2128)%Z by lia.
    replace (bv_unsigned sp - 56)%Z with (bv_unsigned sp + -56)%Z by lia.
    replace (bv_unsigned sp - 2144)%Z with (bv_unsigned sp + -2144)%Z by lia.
    do 12 eexists. split; [reflexivity|]. repeat match goal with |- _ /\ _ => split end; try assumption.
  Qed.
End FWRITE_PRE.
Definition fwrite_i_post_post (sp gp tp s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (rav s0v s1v s2v s3v s4v s5v : word) (res lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rav) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 2208, bv_unsigned sp - 2128)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp).
Section FWRITE_POST.
  Variables (RNG : footprint)
            (x1 sp gp tp t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 p x19 x20 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (rav s0v s1v s2v s3v s4v s5v : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo res size N : Z) (RLO RHI : Z).
  Notation P := (bv_unsigned p).
  Hypothesis MI : mem_inv bsegs m.
  Hypothesis ST : stk bsegs m lo (bv_unsigned sp - 2128).
  Hypothesis STM : stk bsegs m (bv_unsigned sp - 2128) (bv_unsigned sp - 56).
  Hypothesis FR : rw_cells bsegs m (bv_unsigned sp - 56) [C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav].
  Hypothesis LO : (lo <= bv_unsigned sp - 2208)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis LAY : rt_layout m.
  Hypothesis X9 : x9 = Z_to_bv 64 size.
  Hypothesis HN : (res * size)%Z = N.
  Hypothesis RES : (0 <= res < 2^64 /\ 1 <= size /\ 0 <= N <= 2^40)%Z.
  Hypothesis APP : app_blk P (P + N).
  Hypothesis UNP : unpoisoned m P (P + N).
  Hypothesis R1 : (RLO <= P /\ P + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
  Hypothesis WR1 : wr_at bsegs m (shad RLO) (shad RHI - shad RLO).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RSH1 : rng RNG (shad RLO) (shad RHI - shad RLO).
  Notation POST := (fwrite_i_post_post sp gp tp s6 s7 s8 s9 s10 s11 F fc rav s0v s1v s2v s3v s4v s5v res lo m).
  Definition INV (mc : word -> option byte) : Prop :=
    rw_cells bsegs mc (bv_unsigned sp + -56) [C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav]
    /\ stk bsegs mc lo (bv_unsigned sp + -2128) /\ stk bsegs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -56)
    /\ munch [(bv_unsigned sp + -2208, bv_unsigned sp + -2128)]%Z m mc /\ wmono bsegs m mc /\ mem_inv bsegs mc
    /\ rt_got mc /\ rt_shbase mc /\ rt_layout mc
    /\ unpoisoned mc P (P + N) /\ wr_at bsegs mc (shad RLO) (shad RHI - shad RLO).
  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ KHIGH <= lo /\ bv_unsigned sp < 2^64 /\ 0 <= N /\ N <= 2^40 /\ 0 <= res < 2^64
     /\ 0 <= P /\ P + N + 8 <= KEND
     /\ 2147450880 <= shad RLO /\ shad RLO <= shad P /\ shad (P + N - 1) + 1 <= shad RHI /\ shad RHI <= KHIGH
     /\ 0 <= Z.shiftr P 3 < 2^44 /\ -1 <= Z.shiftr (P + N + -1) 3 < 2^44
     /\ shad RLO mod 8 = 0 /\ shad RHI mod 8 = 0
     /\ RLO <= P /\ P + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0)%Z.
  Lemma BND_ok : BND.
  Proof using sp p m lo res size N RLO RHI ST LO KLO HN RES APP R1. ltac2:(PinC.pin_clear [@sp; @p; @m; @lo; @res;
    @size; @N; @RLO; @RHI; @ST; @LO; @KLO; @HN; @RES; @APP; @R1; @RNG; @RSTK; @MI; @STM; @FR; @GOT; @SHB; @LAY; @UNP;
    @WR1]).
    unfold BND. destruct ST as (L0 & _). destruct APP as [LES AS]. unfold KLOW, KHIGH, KEND in *.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    pose proof (bv_unsigned_in_range 64 p) as PR. unfold bv_modulus in PR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in PR.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF.
    Z.div_mod_to_equations. lia.
  Qed.
  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.
  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ 17594333495296 <= lo /\ bv_unsigned sp < 2^64 /\ 0 <= N /\ N <= 2^40 /\ 0 <= res < 2^64
     /\ 0 <= P /\ P + N + 8 <= 2^47
     /\ 0 <= Z.shiftr P 3 < 2^44 /\ -1 <= Z.shiftr (P + N + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO /\ shad RLO <= shad P /\ shad (P + N - 1) + 1 <= shad RHI /\ shad RHI <= 17594333495296)%Z.
  Lemma BL_ok : BL. Proof using sp p m lo res size N RLO RHI ST LO KLO HN RES APP R1. ltac2:(PinC.pin_clear [@sp; @p;
    @m; @lo; @res; @size; @N; @RLO; @RHI; @ST; @LO; @KLO; @HN; @RES; @APP; @R1; @RNG; @RSTK; @MI; @STM; @FR; @GOT; @SHB;
    @LAY; @UNP; @WR1]). pose proof BND_ok as B. unfold BND, KHIGH, KEND in B. unfold BL. lia. Qed.
  Ltac inv_open H := destruct H as (FR1 & ST1 & STM1 & MU1 & WM1 & MI1 & GOT1 & SHB1 & LAY1 & UNP1 & WR11).
  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let B := fresh "BL" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2208) 2208) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in R1; change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO;
    change (?P) with (sf_hide P) in MI; change (?P) with (sf_hide P) in ST; change (?P) with (sf_hide P) in STM;
    change (?P) with (sf_hide P) in FR; change (?P) with (sf_hide P) in GOT; change (?P) with (sf_hide P) in SHB;
    change (?P) with (sf_hide P) in LAY; change (?P) with (sf_hide P) in UNP; change (?P) with (sf_hide P) in WR1.
  Lemma inv_of : forall mc,
    rw_cells bsegs mc (bv_unsigned sp + -56) [C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
    stk bsegs mc lo (bv_unsigned sp + -2128) -> stk bsegs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -56) ->
    munch [(bv_unsigned sp + -2208, bv_unsigned sp + -2128)]%Z m mc -> wmono bsegs m mc -> mem_inv bsegs mc ->
    rt_got mc -> rt_shbase mc -> rt_layout mc -> INV mc.
  Proof using sp p rav s0v s1v s2v s3v s4v s5v m lo res size N RLO RHI ST LO KLO HN RES APP UNP R1 WR1.
    ltac2:(PinC.pin_clear [@sp; @p; @rav; @s0v; @s1v; @s2v; @s3v; @s4v; @s5v; @m; @lo; @res; @size; @N; @RLO; @RHI; @ST;
    @LO; @KLO; @HN; @RES; @APP; @UNP; @R1; @WR1; @RNG; @RSTK; @MI; @STM; @FR; @GOT; @SHB; @LAY]).
    intros mc FR1 ST1 STM1 MU1 WM1 MI1 G1 G2 G3. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B.
    repeat (split; [assumption|]).
    assert (SS : (shad (P + N - 1) + 1 <= 17594333495296)%Z) by (rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia).
    split. { eapply unpoisoned_munch; [exact UNP | exact MU1 |]. cbn [disjoint_from]. lia. }
    eapply wr_at_transport; eassumption.
  Qed.
  Notation FWR pc x10 x11 x12 x13 x14 x15 mc :=
    (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp t0 t1 t2 sp (Z_to_bv 64 N) x10 x11 x12 x13 x14 x15 a6 a7
             p x19 (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mc (seg_rom bsegs)) (only parsing).
  Lemma LX : forall mc x1' x5 x6 x7 x9' x11 x12 x13 x14 x15 x16 x17 x20' x21' x28 x29 x30 x31, INV mc ->
    evtF bsegs RNG POST
      (MS (mkR x1' (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9' (Z_to_bv 64 res) x11 x12 x13 x14 x15 x16 x17
               p x19 x20' x21' s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 0x4464c) fc None mc (seg_rom bsegs)).
  Proof using RNG sp gp tp p x19 s6 s7 s8 s9 s10 s11 rav s0v s1v s2v s3v s4v s5v F fc m lo res size N RLO RHI ST LO KLO
    HN RES APP R1 RSTK. ltac2:(PinC.pin_clear [@RNG; @sp; @gp; @tp; @p; @x19; @s6; @s7; @s8; @s9; @s10; @s11; @rav;
    @s0v; @s1v; @s2v; @s3v; @s4v; @s5v; @F; @fc; @m; @lo; @res; @size; @N; @RLO; @RHI; @ST; @LO; @KLO; @HN; @RES; @APP;
    @R1; @RSTK; @MI; @STM; @FR; @GOT; @SHB; @LAY; @UNP; @WR1]).
    intros until x31. intros IV. prep IV.
    do 10 zstep.
    pose proof (stk_merge _ _ _ _ _ ST1 STM1 ltac:(lia)) as SK.
    pose proof (stk_release _ _ _ _ _ SK FR1 ltac:(lia)) as SK2. cbn [cells_size csize Nat.add] in SK2.
    replace (bv_unsigned sp + -56 + Z.of_nat 56)%Z with (bv_unsigned sp) in SK2 by lia.
    apply evtF_done. unfold fwrite_i_post_post.
    replace (bv_unsigned sp - 2208)%Z with (bv_unsigned sp + -2208)%Z by lia.
    replace (bv_unsigned sp - 2128)%Z with (bv_unsigned sp + -2128)%Z by lia.
    do 15 eexists. split; [reflexivity|]. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.
  Lemma LL : forall mc (k : nat) (c : Z) x14 x15,
    INV mc -> (1 <= N <= 64)%Z -> Z.to_nat (shad (P + N - 1) - c) = k -> (shad P <= c < shad (P + N - 1))%Z ->
    evtF bsegs RNG POST (FWR 0x44710 (Z_to_bv 64 res) (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (P + N + -1) 3)) (Z_to_bv 64 0) x14 x15 mc).
  Proof using RNG x1 sp gp tp t0 t1 t2 a6 a7 p x19 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 rav s0v s1v s2v s3v s4v s5v F fc m lo
    res size N RLO RHI ST LO KLO HN RES APP R1 RSTK RSH1. ltac2:(PinC.pin_clear [@RNG; @x1; @sp; @gp; @tp; @t0; @t1;
    @t2; @a6; @a7; @p; @x19; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @rav; @s0v; @s1v; @s2v; @s3v; @s4v;
    @s5v; @F; @fc; @m; @lo; @res; @size; @N; @RLO; @RHI; @ST; @LO; @KLO; @HN; @RES; @APP; @R1; @RSTK; @RSH1; @MI; @STM;
    @FR; @GOT; @SHB; @LAY; @UNP; @WR1]).
    intros mc k c x14 x15 IV N1 Hk Hc. prep IV.
    revert c x14 Hk Hc. induction k as [|k IH]; intros c x14 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (P + N - 1) = 2147450880 + Z.shiftr (P + N + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd bsegs mc P (P + N) c UNP1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K1; zify_cond K1.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply LX; eassumption.
  Qed.
  Lemma LE : forall mc x14 x15, INV mc -> (1 <= N <= 64)%Z ->
    evtF bsegs RNG POST (FWR 0x446f4 (Z_to_bv 64 res) (Z_to_bv 64 (2147450880 + Z.shiftr P 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (P + N + -1) 3))
                             (Z_to_bv 64 (P + N + -1)) x14 x15 mc).
  Proof using RNG x1 sp gp tp t0 t1 t2 a6 a7 p x19 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 rav s0v s1v s2v s3v s4v s5v F fc m lo
    res size N RLO RHI ST LO KLO HN RES APP R1 RSTK RSH1. ltac2:(PinC.pin_clear [@RNG; @x1; @sp; @gp; @tp; @t0; @t1;
    @t2; @a6; @a7; @p; @x19; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @rav; @s0v; @s1v; @s2v; @s3v; @s4v;
    @s5v; @F; @fc; @m; @lo; @res; @size; @N; @RLO; @RHI; @ST; @LO; @KLO; @HN; @RES; @APP; @R1; @RSTK; @RSH1; @MI; @STM;
    @FR; @GOT; @SHB; @LAY; @UNP; @WR1]).
    intros mc x14 x15 IV N1. prep IV.
    destruct (unpoisoned_check_rd bsegs mc P (P + N) (P + N + -1) 1 UNP1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((P + N + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LX; eassumption.
    - eapply (LL mc); [exact IV0 | exact N1 | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by lia. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.
  Lemma fwrite_i_post :
    evtF bsegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp t0 t1 t2 sp x9 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7
               p x19 x20 (Z_to_bv 64 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x445e8) fc None m (seg_rom bsegs)).
  Proof using RNG x1 sp gp tp t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 p x19 x20 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 rav s0v s1v s2v
    s3v s4v s5v F fc m lo res size N RLO RHI MI ST STM FR LO KLO GOT SHB LAY X9 HN RES APP UNP R1 WR1 RI RSTK RSH1.
    ltac2:(PinC.pin_clear [@RNG; @x1; @sp; @gp; @tp; @t0; @t1; @t2; @x9; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @p; @x19;
    @x20; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @rav; @s0v; @s1v; @s2v; @s3v; @s4v; @s5v; @F; @fc; @m;
    @lo; @res; @size; @N; @RLO; @RHI; @MI; @ST; @STM; @FR; @LO; @KLO; @GOT; @SHB; @LAY; @X9; @HN; @RES; @APP; @UNP; @R1;
    @WR1; @RI; @RSTK; @RSH1]).
    assert (IV : INV m).
    { pose proof ST as ST'. pose proof STM as STM'. pose proof FR as FR'.
      replace (bv_unsigned sp - 2128)%Z with (bv_unsigned sp + -2128)%Z in ST', STM' by lia.
      replace (bv_unsigned sp - 56)%Z with (bv_unsigned sp + -56)%Z in STM', FR' by lia.
      repeat (split; [assumption|]); try assumption. all: try apply munch_refl; try apply wmono_refl.
      split; [apply munch_refl|]. split; [apply wmono_refl|]. repeat (split; [assumption|]). assumption. }
    prep IV. subst x9.
    zstep. if_cases K0; zify_cond K0. { exfalso. clear -K0. cbv in K0. lia. } clear K0.
    zstep. if_cases KR; zify_cond KR.
    { eapply LX; eassumption. }
    assert (NPOS : (1 <= N)%Z) by (clear -KR RES HN BL0; nia).
    zstep. rewrite HN.
    zstep. rewrite zb_lxor_ones by lia. zstep. zstep. zstep. if_cases K1; zify_cond K1. { exfalso. clear -K1 BL0. lia. }
    zstep. zstep. zstep. if_cases K2; zify_cond K2.
    -
      assert (N1 : (64 < N)%Z).
      { change 18446744073709551615%Z with (Z.ones 64) in K2. rewrite ?Z.land_ones in K2 by lia. change (2 ^ 64)%Z with 18446744073709551616%Z in K2.
        clear - K2 BL0 NPOS. Z.div_mod_to_equations. lia. }
      zstep. if_cases K3; zify_cond K3. 2:{ exfalso. clear -K3 BL0 N1. lia. }
      zstep. zstep. zstep. zstep.
      unfold sf_hide in LO.
      call_sp rip_spec;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1
        | zsimp; exact APP | zsimp; exact UNP1
        | zsimp; pose proof BND_ok as B9; unfold BND in B9; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      zstep. zstep.
      eapply LX. eapply inv_of; eassumption.
    -
      assert (N1 : (1 <= N <= 64)%Z).
      { change 18446744073709551615%Z with (Z.ones 64) in K2. rewrite ?Z.land_ones in K2 by lia. change (2 ^ 64)%Z with 18446744073709551616%Z in K2.
        clear - K2 BL0 NPOS. Z.div_mod_to_equations. lia. }
      do 11 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by lia. zsimp.
      unfold sf_hide in R1.
      destruct (shadow_probe8 bsegs m RLO RHI P WR11 ltac:(apply no_image_asan; pose proof BND_ok as B9; unfold BND in B9; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w1 P1].
      destruct (shadow_probe8 bsegs m RLO RHI (P + N + -1) WR11 ltac:(apply no_image_asan; pose proof BND_ok as B9; unfold BND in B9; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      do 4 zstep. if_cases K5; zify_cond K5.
      + eapply LE; eassumption.
      + eapply LX; eassumption.
  Qed.
End FWRITE_POST.
End CANSEC1.
End I_fwrite.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_memcpy.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SymZb ImcPShared.
Module I_memcpy.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_memcpy.
Import C8_2.F_rip.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt SymZb ImcPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma __interceptor_memcpy_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s____interceptor_memcpy
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.ImcPShared.__interceptor_memcpy_items 0x9a440 0x998d8
  Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE Symbols.AsanUbsan.s__ZN6__asan10AsanInitedEv
  Symbols.AsanUbsan.s___sanitizer_internal_memcpy Symbols.AsanUbsan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv
  0x998c8 Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  Symbols.AsanUbsan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  Symbols.AsanUbsan.Sec.s_rodata_p4782 Symbols.AsanUbsan.s__ZN6__asan23IsInterceptorSuppressedEPKc
  Symbols.AsanUbsan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  Symbols.AsanUbsan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE
  Symbols.AsanUbsan.s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
  Symbols.AsanUbsan.s___asan_region_is_poisoned 0x103d0 Symbols.AsanUbsan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @SRC; @DST; @SEP; @SEPS; @SEPD; @R1; @R2; @LO; @KLO;
  @NSZ]). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SymZb.zbundle _ => let F := fresh "F" in assert (F : P) by OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SymZb.zb_solve; link_fill constr:(t F)
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | forall (_ : Z) (_ : Z), _ => let F := fresh "F" in assert (F : P) by exact no_image_asan;
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition memcpy_i_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 2240, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at bsegs m' (bv_unsigned a1) src.
Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (src junk : list byte) (RLO1 RHI1 RLO2 RHI2 : Z).
  Notation D := (bv_unsigned a0).
  Notation S := (bv_unsigned a1).
  Notation n := (bv_unsigned a2).
  Hypothesis MI : mem_inv bsegs m.
  Hypothesis ST : stk bsegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2240)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis RIC : rt_got_ric m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis REAL : rt_real_mem m.
  Hypothesis SRC : bytes_at bsegs m S src.
  Hypothesis LEN : length src = Z.to_nat n.
  Hypothesis DST : rw_cells bsegs m D [CB (Z.to_nat n) junk].
  Hypothesis SEP : (S + n <= D \/ D + n <= S)%Z.
  Hypothesis SEPS : (S + n <= bv_unsigned sp - 2240 \/ bv_unsigned sp <= S)%Z.
  Hypothesis SEPD : (D + n <= lo \/ bv_unsigned sp <= D)%Z.
  Hypothesis APPS : app_blk S (S + n).
  Hypothesis APPD : app_blk D (D + n).
  Hypothesis USRC : unpoisoned m S (S + n).
  Hypothesis UDST : unpoisoned m D (D + n).
  Hypothesis NSZ : (n <= 2^40)%Z.
  Hypothesis R1 : (RLO1 <= S /\ S + n <= RHI1 /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ 0 <= RLO1 /\ RHI1 <= KEND)%Z.
  Hypothesis R2 : (RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR1 : wr_at bsegs m (shad RLO1) (shad RHI1 - shad RLO1).
  Hypothesis WR2 : wr_at bsegs m (shad RLO2) (shad RHI2 - shad RLO2).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RS : rng RNG S n.
  Hypothesis RD : rng RNG D n.
  Hypothesis RSH1 : rng RNG (shad RLO1) (shad RHI1 - shad RLO1).
  Hypothesis RSH2 : rng RNG (shad RLO2) (shad RHI2 - shad RLO2).
  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2240 /\ KHIGH <= lo /\ 0 <= n < 2^64 /\ n <= 2^40
     /\ 0 <= S /\ S + n + 8 <= KEND /\ 0 <= D /\ D + n + 8 <= KEND
     /\ 2147450880 <= shad RLO1 /\ shad RLO1 <= shad S /\ shad (S + n - 1) + 1 <= shad RHI1 /\ shad RHI1 <= KHIGH
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + n + -1) 3 < 2^44
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ shad RLO1 mod 8 = 0 /\ shad RHI1 mod 8 = 0 /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO1 <= S /\ S + n <= RHI1 /\ RLO2 <= D /\ D + n <= RHI2
     /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0)%Z.
  Lemma BND_ok : BND.
  Proof using sp a0 a1 a2 m lo src RLO1 RHI1 RLO2 RHI2 ST LO KLO LEN APPS APPD NSZ R1 R2. ltac2:(PinC.pin_clear [@sp;
    @a0; @a1; @a2; @m; @lo; @src; @RLO1; @RHI1; @RLO2; @RHI2; @ST; @LO; @KLO; @LEN; @APPS; @APPD; @NSZ; @R1; @R2; @F;
    @RNG; @RSTK; @SRC; @DST; @SEP; @SEPS; @SEPD]).
    unfold BND. pose proof (bv_unsigned_in_range 64 a2) as Rn. unfold bv_modulus in Rn.
    destruct ST as (L0 & _). destruct APPS as [LES AS]. destruct APPD as [LED AD]. unfold KLOW, KHIGH, KEND in *.
    pose proof R1 as R1'. pose proof R2 as R2'. unfold sf_hide in R1', R2'.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rn.
    first [clear -Rn L0 LO KLO NSZ LES AS LED AD R1' R2'; Z.div_mod_to_equations; nia | Z.div_mod_to_equations; nia].
  Qed.
  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.
  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & RIC1 & SHB1 & INI1 & LAY1 & REAL1 & US1 & UD1 & WR11 & WR21).
End Proofs.
Lemma memcpy_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (src junk : list byte) (RLO1 RHI1 RLO2 RHI2 : Z),
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2240)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
  bytes_at bsegs m (bv_unsigned a1) src -> length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells bsegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned sp - 2240 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (bv_unsigned a0 + bv_unsigned a2 <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  app_blk (bv_unsigned a1) (bv_unsigned a1 + bv_unsigned a2) ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  unpoisoned m (bv_unsigned a1) (bv_unsigned a1 + bv_unsigned a2) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  (bv_unsigned a2 <= 2^40)%Z ->
  (RLO1 <= bv_unsigned a1 /\ bv_unsigned a1 + bv_unsigned a2 <= RHI1 /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ 0 <= RLO1 /\ RHI1 <= KEND)%Z ->
  (RLO2 <= bv_unsigned a0 /\ bv_unsigned a0 + bv_unsigned a2 <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at bsegs m (shad RLO1) (shad RHI1 - shad RLO1) -> wr_at bsegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned a1) (bv_unsigned a2) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF bsegs RNG (memcpy_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s____interceptor_memcpy) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @SRC; @DST; @SEP; @SEPS; @SEPD; @R1; @R2; @LO; @KLO;
  @NSZ]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.ImcPShared.memcpy_i_spec bsegs 0x10000 0x5f7000
    Symbols.AsanUbsan.s____interceptor_memcpy
    0x9a440 Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE Symbols.AsanUbsan.s__ZN6__asan10AsanInitedEv
      Symbols.AsanUbsan.s___sanitizer_internal_memcpy Symbols.AsanUbsan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv
      0x998c8 Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
      Symbols.AsanUbsan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
      Symbols.AsanUbsan.Sec.s_rodata_p4782 Symbols.AsanUbsan.s__ZN6__asan23IsInterceptorSuppressedEPKc
      Symbols.AsanUbsan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
      Symbols.AsanUbsan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE
      Symbols.AsanUbsan.s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
      Symbols.AsanUbsan.s___asan_region_is_poisoned
    0x103d0 Symbols.AsanUbsan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb Symbols.AsanUbsan.s_memcpy
      Symbols.AsanUbsan.s_memset Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE
      Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE
      Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE Symbols.AsanUbsan.Sec.s_text_p224e4
      Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm 0x1f256 Symbols.AsanUbsan.Sec.s_rodata_pfef7
      Symbols.AsanUbsan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy Symbols.AsanUbsan.Sec.s_rodata_pf624
    (Symbols.AsanUbsan.Sec.s_rodata + 0x507e)%Z (Symbols.AsanUbsan.Sec.s_rodata + 0x6c5a)%Z
    (Symbols.AsanUbsan.Sec.s_rodata + 0x31e6)%Z (Symbols.AsanUbsan.Sec.s_rodata + 0x811e)%Z (proj1
    __interceptor_memcpy_code_AU) (proj2 __interceptor_memcpy_code_AU)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End I_memcpy.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require ImsPShared.
Module I_memset.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
Import C8_1.F_memset C8_2.F_rip.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt SymZb ImsPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma __interceptor_memset_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs 0x51cc4 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.ImsPShared.__interceptor_memset_items 0x9a440 0x998d8 0x9b738 0x586e8 0x63974 0x72e40 0x998c8 0x5a390 0x57148 0x54164 0x18a7d 0x5b33c 0x5b3a4 0x5b6ac 0x103d0 0x576a0).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @DST; @SEPD; @R2; @LO; @KLO; @NSZ]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SymZb.zbundle _ => let F := fresh "F" in assert (F : P) by OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SymZb.zb_solve; link_fill constr:(t F)
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | forall (_ : Z) (_ : Z), _ => let F := fresh "F" in assert (F : P) by exact no_image_asan;
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition memset_i_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 2224, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' (bv_unsigned a0)
         [CB (Z.to_nat (bv_unsigned a2)) (repeat (Z_to_bv 8 (bv_unsigned a1 mod 256)) (Z.to_nat (bv_unsigned a2)))].
Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (junk : list byte) (RLO2 RHI2 : Z).
  Notation D := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Hypothesis MI : mem_inv bsegs m.
  Hypothesis ST : stk bsegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2224)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis RIC : rt_got_ric m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis REAL : rt_real_mem m.
  Hypothesis DST : rw_cells bsegs m D [CB (Z.to_nat n) junk].
  Hypothesis SEPD : (D + n <= lo \/ bv_unsigned sp <= D)%Z.
  Hypothesis APPD : app_blk D (D + n).
  Hypothesis UDST : unpoisoned m D (D + n).
  Hypothesis NSZ : (n <= 2^40)%Z.
  Hypothesis R2 : (RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR2 : wr_at bsegs m (shad RLO2) (shad RHI2 - shad RLO2).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RD : rng RNG D n.
  Hypothesis RSH2 : rng RNG (shad RLO2) (shad RHI2 - shad RLO2).
  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2224 /\ KHIGH <= lo /\ 0 <= n < 2^64 /\ n <= 2^40
     /\ 0 <= D /\ D + n + 8 <= KEND
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0)%Z.
  Lemma BND_ok : BND.
  Proof using sp a0 a2 m lo RLO2 RHI2 ST LO KLO APPD NSZ R2. ltac2:(PinC.pin_clear [@sp; @a0; @a2; @m; @lo; @RLO2;
    @RHI2; @ST; @LO; @KLO; @APPD; @NSZ; @R2; @F; @RNG; @RSTK; @DST; @SEPD]).
    unfold BND. pose proof (bv_unsigned_in_range 64 a2) as Rn. unfold bv_modulus in Rn.
    destruct ST as (L0 & _). destruct APPD as [LED AD]. unfold KLOW, KHIGH, KEND in *.
    pose proof R2 as R2'. unfold sf_hide in R2'.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rn.
    first [clear -Rn L0 LO KLO NSZ LED AD R2'; Z.div_mod_to_equations; nia | Z.div_mod_to_equations; nia].
  Qed.
  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.
  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2224 /\ 17594333495296 <= lo /\ 0 <= n < 2^64 /\ 0 <= D /\ D + n + 8 <= 2^47
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296)%Z.
  Lemma BL_ok : BL. Proof using sp a0 a2 m lo RLO2 RHI2 ST LO KLO APPD NSZ R2. ltac2:(PinC.pin_clear [@sp; @a0; @a2; @m;
    @lo; @RLO2; @RHI2; @ST; @LO; @KLO; @APPD; @NSZ; @R2; @F; @RNG; @RSTK; @DST; @SEPD]). pose proof BND_ok as B. unfold
    BND, KHIGH, KEND in B. unfold BL. lia. Qed.
  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & RIC1 & SHB1 & INI1 & LAY1 & REAL1 & UD1 & WR21).
  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let B := fresh "BL" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2224) 2224) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in DST; change (?P) with (sf_hide P) in SEPD; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.
End Proofs.
Lemma memset_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (junk : list byte) (RLO2 RHI2 : Z),
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2224)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
  rw_cells bsegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a0 + bv_unsigned a2 <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  (bv_unsigned a2 <= 2^40)%Z ->
  (RLO2 <= bv_unsigned a0 /\ bv_unsigned a0 + bv_unsigned a2 <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at bsegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF bsegs RNG (memset_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x51cc4) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @DST; @SEPD; @R2; @LO; @KLO; @NSZ]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.ImsPShared.memset_i_spec bsegs 0x10000 0x5f7000 0x51cc4
    0x9a440 0x586e8 0x63974 0x72e40 0x998c8 0x5a390 0x57148 0x54164 0x18a7d 0x5b33c 0x5b3a4 0x5b6ac 0x103d0 0x576a0
    0x92c08 0x9300c 0x9b730 0x9f2f8 0xa1af8 0xa27d8 0x133628 0x53cd8 0x63ea4 0x1f256 0x201d7 0x6b67c 0x1f904
    (Symbols.AsanUbsan.Sec.s_rodata + 0x507e)%Z (Symbols.AsanUbsan.Sec.s_rodata + 0x6c5a)%Z
    (Symbols.AsanUbsan.Sec.s_rodata + 0x31e6)%Z (Symbols.AsanUbsan.Sec.s_rodata + 0x811e)%Z (proj1
    __interceptor_memset_code_AU) (proj2 __interceptor_memset_code_AU)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End I_memset.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require IrdPShared.
Module I_read.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls C8_2.F_tryinit C8_2.F_rip.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt SymZb IrdPShared.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Import ListNotations.
Import Exc.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Import ListNotations.
Import Exc.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma __interceptor_read_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s____interceptor_read
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.IrdPShared.__interceptor_read_items
  Symbols.AsanUbsan.s__ZN6__asan18TryAsanInitFromRtlEv Symbols.AsanUbsan.s__ZN14__interception9real_readE 0x998d8
  Symbols.AsanUbsan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv 0x998c8
  Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  Symbols.AsanUbsan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  Symbols.AsanUbsan.s___asan_region_is_poisoned Symbols.AsanUbsan.Sec.s_rodata_p56d7
  Symbols.AsanUbsan.s__ZN6__asan23IsInterceptorSuppressedEPKc
  Symbols.AsanUbsan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  Symbols.AsanUbsan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE 0x103d0
  Symbols.AsanUbsan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @DST; @ERR; @R2; @LO; @KLO]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SymZb.zbundle _ => let F := fresh "F" in assert (F : P) by OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SymZb.zb_solve; link_fill constr:(t F)
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | forall (_ : Z) (_ : Z), _ => let F := fresh "F" in assert (F : P) by exact no_image_asan;
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition read_i_post (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B : Z) (n : nat) (junk : list byte) (errv : word) (lo : Z) (m : word -> option byte)
    (a : read_ans) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => RNG' = RNG /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (read_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 2208, bv_unsigned sp); (B, B + Z.of_nat n); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ match a with
       | RdErr e => rw_cells bsegs m' B [CB n junk]
                    /\ rw_cells bsegs m' (errno_addr tp) [C4 (Z_to_bv 64 e)] /\ (1 <= e <= 4095)%Z
       | RdData bs => rw_cells bsegs m' B [CB (length bs) bs; CB (n - length bs) (skipn (length bs) junk)]
                      /\ rw_cells bsegs m' (errno_addr tp) [C4 errv] /\ (length bs <= n)%nat
       end.
Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (fd count : Z) (junk : list byte) (errv : word) (RLO2 RHI2 : Z).
  Notation B := (bv_unsigned a1).
  Hypothesis MI : mem_inv bsegs m.
  Hypothesis ST : stk bsegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2208)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis REAL : rt_real_read m.
  Hypothesis DST : rw_cells bsegs m B [CB (Z.to_nat count) junk].
  Hypothesis ERR : rw_cells bsegs m (errno_addr tp) [C4 errv].
  Hypothesis A0 : a0 = Z_to_bv 64 fd.
  Hypothesis A2 : a2 = Z_to_bv 64 count.
  Hypothesis FD : (3 <= fd < 2^32)%Z.
  Hypothesis CNT : (1 <= count <= 16777216)%Z.
  Hypothesis BHI : (0x5f7000 <= B \/ (Symbols.AsanUbsan.s_read_stage <= B /\ B + count <=
    Symbols.AsanUbsan.s_target_run_initialized /\ B + count <= errno_addr tp))%Z.
  Hypothesis SEPD : (B + count <= lo)%Z.
  Hypothesis SEPE : (Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr
    tp + 4 <= 0x5f7000)%Z.
  Hypothesis TP : (164 <= bv_unsigned tp)%Z.
  Hypothesis APPD : app_blk B (B + count).
  Hypothesis UDST : unpoisoned m B (B + count).
  Hypothesis R2 : (RLO2 <= B /\ B + count <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR2 : wr_at bsegs m (shad RLO2) (shad RHI2 - shad RLO2).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RERR : rng RNG (errno_addr tp) 4.
  Hypothesis RD : rng RNG B count.
  Hypothesis RSH2 : rng RNG (shad RLO2) (shad RHI2 - shad RLO2).
  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ KHIGH <= lo /\ 1 <= count <= 16777216
     /\ Symbols.AsanUbsan.s_read_stage <= B /\ (0x5f7000 <= B \/ B + count <= Symbols.AsanUbsan.s_target_run_initialized
       /\ B + count <= errno_addr tp) /\ B + count <= lo /\ B + count + 8 <= KEND
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad B /\ shad (B + count - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr B 3 < 2^44
     /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO2 <= B /\ B + count <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0
     /\ Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr tp + 4 <=
       0x5f7000)%Z.
  Lemma BND_ok : BND.
  Proof using sp tp a1 m lo count RLO2 RHI2 ST LO KLO CNT BHI SEPD SEPE APPD R2. ltac2:(PinC.pin_clear [@sp; @tp; @a1;
    @m; @lo; @count; @RLO2; @RHI2; @ST; @LO; @KLO; @CNT; @BHI; @SEPD; @SEPE; @APPD; @R2; @F; @RNG; @RSTK; @DST; @ERR]).
    unfold BND. destruct ST as (L0 & _). destruct APPD as [LED AD]. unfold KLOW, KHIGH, KEND in *.
    pose proof R2 as R2'. unfold sf_hide in R2'.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF.
    Z.div_mod_to_equations. nia.
  Qed.
  Ltac acc_facts Bf ::= pose proof BND_ok as Bf; unfold BND, KHIGH, KEND in Bf.
  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & SHB1 & INI1 & LAY1 & REAL1 & UD1 & WR21 & BUF1 & ERR1 & LENB).
End Proofs.
Lemma read_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (fd count : Z) (junk : list byte) (errv : word) (RLO2 RHI2 : Z),
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2208)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_read m ->
  rw_cells bsegs m (bv_unsigned a1) [CB (Z.to_nat count) junk] ->
  rw_cells bsegs m (errno_addr tp) [C4 errv] ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 count ->
  (3 <= fd < 2^32)%Z -> (1 <= count <= 16777216)%Z ->
  (0x5f7000 <= bv_unsigned a1 \/ (Symbols.AsanUbsan.s_read_stage <= bv_unsigned a1 /\ bv_unsigned a1 + count <=
    Symbols.AsanUbsan.s_target_run_initialized /\ bv_unsigned a1 + count <= errno_addr tp))%Z -> (bv_unsigned a1 + count
    <= lo)%Z ->
  (Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr tp + 4 <=
    0x5f7000)%Z -> (164 <= bv_unsigned tp)%Z ->
  app_blk (bv_unsigned a1) (bv_unsigned a1 + count) ->
  unpoisoned m (bv_unsigned a1) (bv_unsigned a1 + count) ->
  (RLO2 <= bv_unsigned a1 /\ bv_unsigned a1 + count <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at bsegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 -> rng RNG (bv_unsigned a1) count ->
  rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  implA bsegs RNG (enode (NRead fd (bv_unsigned a1) count) (dec_read (bv_unsigned a1) count))
        (epostF (read_i_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk errv lo m))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 Symbols.AsanUbsan.s____interceptor_read) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @DST; @ERR; @R2; @LO; @KLO]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.IrdPShared.read_i_spec bsegs
    Symbols.AsanUbsan.s____interceptor_read Symbols.AsanUbsan.s__ZN6__asan18TryAsanInitFromRtlEv
    Symbols.AsanUbsan.s__ZN14__interception9real_readE Symbols.AsanUbsan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv
    0x998c8 Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    Symbols.AsanUbsan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
    Symbols.AsanUbsan.s___asan_region_is_poisoned Symbols.AsanUbsan.Sec.s_rodata_p56d7
    Symbols.AsanUbsan.s__ZN6__asan23IsInterceptorSuppressedEPKc
    Symbols.AsanUbsan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
    Symbols.AsanUbsan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE 0x103d0
    Symbols.AsanUbsan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb Symbols.AsanUbsan.s_read
    Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE
    Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE
    Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE Symbols.AsanUbsan.s_read_stage
    Symbols.AsanUbsan.s_target_run_initialized Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv
    Symbols.AsanUbsan.s___syscall_ret Symbols.AsanUbsan.s_open Symbols.AsanUbsan.s___syscall_cp
    Symbols.AsanUbsan.s___syscall_cp_c Symbols.AsanUbsan.s____errno_location Symbols.AsanUbsan.s___aio_close
    Symbols.AsanUbsan.s___stack_chk_fail_local 0x9a560 Symbols.AsanUbsan.s___stack_chk_guard
    Symbols.AsanUbsan.Sec.s_text_p224e4 Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm 0x1f256
    Symbols.AsanUbsan.Sec.s_rodata_pfef7 Symbols.AsanUbsan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    Symbols.AsanUbsan.Sec.s_rodata_pf624 (proj1 __interceptor_read_code_AU) (proj2 __interceptor_read_code_AU)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End I_read.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require StdioFiles.
Module StdioFiles.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Notation z64 := (Z_to_bv 64 0) (only parsing).
Notation RSTDOUT := Symbols.AsanUbsan.s___stdout_FILE (only parsing).
Notation RSTDOUT_BUF := 0x5f51a0%Z (only parsing).
Notation RSTDERR := Symbols.AsanUbsan.s___stderr_FILE (only parsing).
Notation F_STDOUT_WRITE := Symbols.AsanUbsan.s___stdout_write (only parsing).
Notation F_STDIO_WRITE := Symbols.AsanUbsan.s___stdio_write (only parsing).
End StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Stdio_kit.
Module Stdio_kit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Export Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma rw_cells_bytes_at' : forall segs m A cs, rw_cells segs m A cs -> bytes_at segs m A (cells_bytes cs).
Proof using . ltac2:(PinC.pin_clear []). intros segs m A cs [[_ H] _]. exact H. Qed.
Lemma inreg_sub : forall r a n a' n', inreg r a n -> a <= a' -> a' + n' <= a + n -> inreg r a' n'.
Proof using . ltac2:(PinC.pin_clear []). unfold inreg. intros. lia. Qed.
End CANSEC1.
Ltac solve_ashsafe :=
  repeat first [ apply ashsafe_nil
               | apply ashsafe_cons_high; [unfold KHIGH in *; lia|]
               | apply ashsafe_cons_file; [lia| lia|]
               |
                 unfold ashsafe; cbn [disjoint_from]; unfold KHIGH in *; repeat split; lia ].
Ltac solve_appW :=
  repeat first [ apply appW_nil
               | apply appW_cons; [unfold KLOW, KHIGH in *; cbn [fst snd]; first [lia | left; lia | right; lia] |] ].
Tactic Notation "xport_env" constr(ENV) constr(MU) constr(WM) "as" ident(X) :=
  pose proof (ashenv_transport _ _ _ ENV MU WM ltac:(solve_ashsafe)) as X.
Tactic Notation "xport_reg" constr(RC) constr(MU) constr(WM) "as" ident(X) :=
  pose proof (rclean_transport _ _ _ _ RC MU WM ltac:(solve_appW)) as X.
End Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Driver.

Module AExit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
Import BothExit.AF_atexit.
Import C8_2.AF_atexit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StrwF SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Import BothExit.AExit.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation mem := (word -> option byte).
Ltac sort_lits :=
  repeat (match goal with H : rw_cells bsegs _ (Zpos ?p) _ |- _ =>
            tryif (match goal with H' : rw_cells bsegs _ (Zpos ?p') _ |- _ =>
                     lazymatch eval vm_compute in (Z.ltb (Zpos p') (Zpos p)) with true => idtac | false => fail end end)
            then fail
            else (move H at bottom; lazymatch type of H with ?T => change T with (sf_hide T) in H end)
          end); sf_unhide.
Ltac hstep := sort_lits; zstep; fix_lit_store.
Ltac astep := hstep; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to p := repeat (tryif at_pc p then fail else astep).
End AExit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require StwPShared.
Module F_stdio_write.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt StwPShared SysPShared.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation mem := (word -> option byte).
Section CANSEC1.
Context {rc : runConstT}.
Lemma __stdio_write_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs 0x8e904 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.StwPShared.__stdio_write_items 0x9a560 0x8974c 0x890e0).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma __syscall_ret_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok bsegs 0x8974c
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.__syscall_ret_items 0x890e8).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | Type => lazymatch goal with
          | |- forall _ : Type, _ => link_go t
          | _ => let r := lazymatch goal with H : Type |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition STDIO_WRITE_DEPTH : Z := 112.
Section StdioWrite.
  Context {St : Type}.
  Definition stdio_write_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (Fp : Z) (flags : word) (B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
      (l : Z) (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch [(bv_unsigned sp - STDIO_WRITE_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (bv_unsigned sp)
      /\ rw_cells bsegs m' Fp (file_cells flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
      /\ ssp_cells m' canary
      /\ st' = st.
  Lemma stdio_write_spec :
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
           (buf s : list Z) (S lo : Z) (canary : word),
      rw_cells bsegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      bytes_at bsegs m B (to_bytes buf) ->
      bytes_at bsegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      (fd = 1 \/ fd = 2) ->
      stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDIO_WRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv bsegs m ->
      (0 <= Fp) -> (Fp + 232 <= lo) ->
      (Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp) -> (Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp) ->
      (0 <= B) -> (0 <= bufsize) -> (zlength buf <= bufsize) -> (B + bufsize < 2^64) ->
      (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
      (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
      (buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B))) ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG B (zlength buf) -> rng RNG S (zlength s) -> rng_aimg RNG ->
      (bv_unsigned sp < 2^47) -> (B + bufsize <= 2^47) -> (S + zlength s <= 2^47) ->
      implAM RNG (stdio_write (St:=St) fd buf s) st
            (stdio_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                              (zlength s) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 0x8e904) fc None m (seg_rom bsegs)).
  Proof using St. ltac2:(PinC.pin_clear [@St; @F; @lo]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.StwPShared.stdio_write_spec bsegs 0x8e904 0x8974c 0x890e0 0x890e8 0x8e7b8 0x8e8fc 0x9a560 0x5f4ad0 (proj1 __stdio_write_code_AU) (proj2 __stdio_write_code_AU) (proj1 __syscall_ret_code_AU) (proj2 __syscall_ret_code_AU)) as LT.
  link_fill LT.
Qed.
End StdioWrite.
End CANSEC1.
End F_stdio_write.

Module F_stdio_flush.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
Import BothStatementsAndOutput.F_printf_iface.
Import C8_2.F_stdio_write.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Theorem stdio_write_flush_proof : stdio_write_flush_stmt.
Proof using . ltac2:(PinC.pin_clear []).
  unfold stdio_write_flush_stmt. intros until canary. intros SINK -> -> -> ST LO GLO SPHI SEPB SSP MI RSTK RIMG RB R0.
  destruct SINK as (flags & mode & tail & rest & FC & FL32 & FL8 & BUF & LEN & BHI & BGLO). cbn [fst] in FC, BUF, LEN.
  unfold OUT_DEPTH, GLOBALS_TOP in *.
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LR : 0 <= zlength rest) by (unfold zlength; lia).
  pose proof (rw_cells_bytes_at _ _ _ _ BUF) as BY. cbn [cells_bytes cbytes] in BY. rewrite app_nil_r in BY.
  apply bytes_at_app in BY as [BY _].
  eapply implAM_mono.
  { eapply (stdio_write_spec (St:=St) RNG) with (B := B) (fd := 2) (Fp := 646792) (buf := buf) (s := []) (S := 0) (lo := lo) (canary := canary)
      (wend := B + 80) (bufsize := 80) (mode := mode) (lbf := 0xffffffff) (tail := tail) (flags := flags) (wfn := F_STDIO_WRITE);
      try reflexivity; try lia.
    - exact FC.
    - exact BY.
    - apply bytes_at_nil. unfold zlength; cbn [length]. lia.
    - exact ST.
    - unfold STDIO_WRITE_DEPTH. lia.
    - unfold GLOBALS_TOP in *. lia.
    - exact SSP.
    - exact MI.
    - unfold got_ssp. lia.
    - unfold ssp_guard. lia.
    - unfold zlength in *; cbn [length]. lia.
    - left. reflexivity.
    - solve_rng.
    - eapply rng_sub; [exact RIMG| lia| lia].
    - eapply rng_sub; [exact RB| lia| unfold zlength in *; lia].
    - unfold zlength; cbn [length Z.of_nat]. apply (rng0_use _ _ R0). lia.
    - exact RIMG.
    - unfold zlength in *; cbn [length]. lia. }
  cbv beta. intros [] st' ms' PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & ST' & FC' & SSP' & ->).
  unfold STDIO_WRITE_DEPTH in MU.
  unfold stdio_write_flush_post. do 16 eexists. split; [reflexivity|].
  split. { eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. unfold STDIO_WRITE_DEPTH in *. intros; lia. }
  split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|]. split; [| exact SSP'].
  exists flags, mode, tail, (zb buf ++ rest). cbn [fst].
  split. { rewrite Z.add_0_r. exact FC'. }
  split; [exact FL32|]. split; [exact FL8|].
  split.
  {
    eapply (rw_cells_transport _ _ m m'); [exact BUF | exact MU | exact WM |].
    cbn. unfold zlength in *. lia. }
  split; [| split; [exact BHI| exact BGLO]]. unfold zlength in *. cbn [length]. rewrite length_app. unfold zb. rewrite length_map. lia.
Qed.
End CANSEC1.
End F_stdio_flush.
Module F_stdout_write.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls C8_2.F_stdio_write.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation mem := (word -> option byte).
Section CANSEC1.
Context {rc : runConstT}.
Definition wfn_of (so : stdout_st) : Z := if so_first so then F_STDOUT_WRITE else F_STDIO_WRITE.
Definition lbf_of (so : stdout_st) : Z := if so_lbf_nl so then 10 else 0xffffffff.
Definition stdout_cells (so : stdout_st) (flags mode : word) (tail : list byte) : list cell :=
  file_cells flags (RSTDOUT_BUF + 1024) (RSTDOUT_BUF + zlength (so_buf so)) RSTDOUT_BUF (wfn_of so) RSTDOUT_BUF 1024 1 mode (lbf_of so) tail.
Definition STDOUT_WRITE_DEPTH : Z := 144.
End CANSEC1.
Ltac fix_lit_store :=
  try (lazymatch goal with
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) =>
           change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)); mem_after_store
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) =>
           change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z)); mem_after_store
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) =>
           change (Z_to_le_bytes 1 z) with [Z_to_bv 8 z]; mem_after_store
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]; mem_after_store
       end).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Section CANSEC2.
Context {rc : runConstT}.
Lemma rw_cells_recast : forall m A cs cs',
  rw_cells bsegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells bsegs m A cs'.
Proof using . ltac2:(PinC.pin_clear []). intros m A cs cs' [[Hwf Hb] Hw] Hwf' Eb Es. split; [split; [exact Hwf'| rewrite
  Eb; exact Hb] | rewrite Es; exact Hw]. Qed.
Lemma C4_low32 : forall (a b : word) , bv_unsigned a mod 2^32 = bv_unsigned b mod 2^32 -> cbytes (C4 a) = cbytes (C4 b).
Proof using . ltac2:(PinC.pin_clear []).
  intros a b E. cbn [cbytes]. unfold le4.
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned a) 32), <- (Z_to_le_bytes_mod 4 (bv_unsigned b) 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.
Lemma rw_cells_C4_eq : forall m A pre (a b : word) post,
  bv_unsigned a mod 2^32 = bv_unsigned b mod 2^32 ->
  rw_cells bsegs m A (pre ++ C4 a :: post) -> rw_cells bsegs m A (pre ++ C4 b :: post).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A pre a b post E H. eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[Hwf _] _]. apply cells_wf_app in Hwf. apply cells_wf_app. destruct Hwf as [H1 H2]. split; [exact H1|]. exact H2.
  - rewrite !cells_bytes_app. cbn [cells_bytes]. rewrite (C4_low32 a b E). reflexivity.
  - rewrite !cells_size_app. reflexivity.
Qed.
End CANSEC2.
Ltac fix_lbf FC :=
  lazymatch type of FC with rw_cells ?sg ?m' ?A ?cs =>
    lazymatch cs with ?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?c11 :: ?c12 :: ?c13 :: ?c14 :: ?c15 :: ?c16 :: ?c17 :: ?c18 :: ?c19 :: ?c20 :: C4 (Z_to_bv 64 (-1)) :: ?rest =>
      apply (rw_cells_C4_eq m' A [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14; c15; c16; c17; c18; c19; c20]
               (Z_to_bv 64 (-1)) (Z_to_bv 64 4294967295) rest ltac:(vm_compute; reflexivity)) in FC
    end
  end.
Section CANSEC3.
Context {rc : runConstT}.
Lemma rw_cells_C4_CB4 : forall m A (v : word) cs,
  rw_cells bsegs m A (C4 v :: cs) -> rw_cells bsegs m A (CB 4 (le4 v) :: cs).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A v cs [[W B] R]. split; [split|].
  - cbn [cells_wf cell_wf] in *. split; [apply length_le4| exact (proj2 W)].
  - exact B.
  - exact R.
Qed.
Lemma firstn1_le4 : forall v : word, firstn 1 (skipn 0 (le4 v)) = le1 v.
Proof using . ltac2:(PinC.pin_clear []). intros v. reflexivity. Qed.
Lemma flags_byte_and64 : forall flags : word,
  Z.land (bv_unsigned flags) 64 = 0 -> Z.land (bv_unsigned flags mod 256) 64 = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros flags H. change 256 with (2 ^ 8). rewrite <- Z.land_ones by lia.
  rewrite (Z.land_comm _ (Z.ones 8)), <- Z.land_assoc, (Z.land_comm (Z.ones 8)), Z.land_ones by lia.
  rewrite H. reflexivity.
Qed.
Lemma rw_cells_CB4_C4 : forall m A (v : word) cs,
  rw_cells bsegs m A (CB 4 (le4 v) :: cs) -> rw_cells bsegs m A (C4 v :: cs).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A v cs [[W B] R]. split; [split|].
  - cbn [cells_wf cell_wf] in *. split; [exact I| exact (proj2 W)].
  - exact B.
  - exact R.
Qed.
Section StdoutWrite.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis get_set : forall s so, get_so (set_so so s) = so.
  Hypothesis set_set : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Definition so_after (so : stdout_st) : stdout_st :=
    mkStdout true [] (if so_first so then false else so_lbf_nl so) false.
  Definition stdout_writefn_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (flags mode : word) (tail : list byte) (l : Z) (lo : Z) (canary : word) (m : mem) (st : St)
      : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch [(bv_unsigned sp - STDOUT_WRITE_DEPTH, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (bv_unsigned sp)
      /\ rw_cells bsegs m' RSTDOUT (stdout_cells (so_after (get_so st)) flags mode tail)
      /\ ssp_cells m' canary
      /\ st' = set_so (so_after (get_so st)) st.
  Lemma stdout_writefn_spec :
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (flags mode : word) (tail : list byte) (s : list Z) (S lo : Z) (canary : word),
      let so := get_so st in
      so_active so = true ->
      rw_cells bsegs m RSTDOUT (stdout_cells so flags mode tail) ->
      Z.land (bv_unsigned flags) 64 = 0 ->
      bytes_at bsegs m RSTDOUT_BUF (to_bytes (so_buf so)) -> (zlength (so_buf so) <= 1024) ->
      bytes_at bsegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 RSTDOUT -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDOUT_WRITE_DEPTH) -> (0x5f7000 <= lo) ->
      ssp_cells m canary -> mem_inv bsegs m ->
      (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
      (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= RSTDOUT \/ RSTDOUT + 232 <= S))) ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG S (zlength s) -> rng_aimg RNG ->
      (bv_unsigned sp < 2^47) -> (S + zlength s <= 2^47) ->
      implAM RNG (stdout_writefn get_so set_so s) st
            (stdout_writefn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags mode tail (zlength s) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (wfn_of so)) fc None m (seg_rom bsegs)).
  Proof using St get_so set_so get_set set_set. ltac2:(PinC.pin_clear [@St; @get_so; @set_so; @get_set; @set_set]).
    intros until canary. cbv zeta. intros ACT FC FL64 BUFB BUFL SRC -> -> -> ST LO GLO SSP MI S0 Shi SEPS RSTK RS RIMG SP47 S47.
    pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
    destruct SSP as [GOT GUARD]. change bsegs with bsegs in GOT, GUARD. unfold got_ssp, ssp_guard, STDOUT_WRITE_DEPTH in *.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. unfold to_bytes in BS. rewrite length_map in BS.
    assert (LSB : length (to_bytes s) = length s) by (unfold to_bytes; apply length_map).
    unfold stdout_writefn. apply implAM_rdso.
    unfold stdout_cells, wfn_of, lbf_of in *.
    destruct (so_first (get_so st)) eqn:FIRST.
    -
      apply implAM_bind_assoc. apply implAM_updso. apply implAM_bind_assoc.
      pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)] m) as MU.
      pose proof (wmono_refl bsegs m) as WM.
      (apply implAM_sysk; [exact I|]).
      change (bytes_at bsegs m S (to_bytes s)) with (boxed (bytes_at bsegs m S (to_bytes s))) in SRC.
      change (bytes_at bsegs m RSTDOUT_BUF (to_bytes (so_buf (get_so st)))) with (boxed (bytes_at bsegs m RSTDOUT_BUF (to_bytes (so_buf (get_so st))))) in BUFB.
      assert (LBB : length (to_bytes (so_buf (get_so st))) = length (so_buf (get_so st))) by (unfold to_bytes; apply length_map).
      unfold file_cells in FC. apply rw_cells_C4_CB4 in FC.
      carve_frame 32%nat ST.
      do 9 step. rewrite firstn1_le4, zext_extract_le1. unfold zx8.
      step. step. step. fix_lit_store. step.
      if_cases Hsvb; zify_cond Hsvb. 1:{ exfalso. exact (Hsvb (flags_byte_and64 flags FL64)). }
      do 10 step. step_ecall.
      replace (sx32 (Z_to_bv 64 1)) with (Z_to_bv 64 1 : word) by (symmetry; apply sx32_small; lia).
      split. { at_nodeA_red. split; [| exact I]. split_spine; try reflexivity; try lia. }
      intros rsp ans Hdec. unfold dec_ioctl in Hdec. apply dec_plain_Some in Hdec as [ci Hdec].
      destruct ans as [e|v]. 2:{ exfalso. destruct Hdec as (_ & Hok & _). discriminate Hok. }
      destruct Hdec as [-> He]. unfold efferr, eff0. cbv iota.
      apply implAM_updso.
      apply implAM_from_evt. sys_nret.
      do 5 step.
      if_cases He0; zify_cond He0. 1:{ exfalso. rewrite unsigned_errno_ret in He0 by lia. lia. }
      step. step.
      fix_lbf FC.
      step. apply evtF_done.
      rewrite !get_set, !set_set. cbn [so_active so_buf so_first].
      unfold stdout_stdio_write. apply (implAM_rdso get_so). rewrite get_set. cbn [so_buf].
      apply rw_cells_CB4_C4 in FC.
      eapply implAM_bind.
      { eapply (stdio_write_spec (St:=St)) with (B := RSTDOUT_BUF) (fd := 1) (Fp := RSTDOUT) (buf := so_buf (get_so st)) (s := s) (S := S)
          (lo := lo) (canary := canary) (wend := RSTDOUT_BUF + 1024) (bufsize := 1024) (mode := mode) (lbf := 0xffffffff) (tail := tail)
          (flags := flags) (wfn := F_STDIO_WRITE); try reflexivity; rewrite ?unsigned_lit by lia.
        all: first [ exact FC | exact ST | exact MI | exact BUFL | split; [exact GOT | exact GUARD]
                   | lia | unfold STDIO_WRITE_DEPTH; lia | unfold GLOBALS_TOP; lia | unfold got_ssp; lia | unfold ssp_guard; lia
                   | unfold boxed in BUFB; apply (bytes_at_transport _ _ _ _ _ _ BUFB MU); cbn [disjoint_from]; rewrite LBB; unfold zlength in BUFL; lia
                   | destruct SEPS as [-> | [S1 S2]]; [left; reflexivity | right; split; lia]
                   | right; unfold zlength in BUFL |- *; split; lia
                   | src_now SRC SEPS MU LSB
                   | exact RS | exact RIMG
                   | unfold STDIO_WRITE_DEPTH, GLOBALS_TOP in *; unfold zlength in BUFL |- *; solve_rng ]. }
      cbv beta. intros [] st' ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
      rewrite !unsigned_lit in MU2, ST2 by lia.
      apply implAM_upd. rewrite !get_set, !set_set. cbn [so_lbf_nl so_first].
      replace (ret_pc (Z_to_bv 64 0x8f388)) with (Z_to_bv 64 0x8f388 : word) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      destruct SSP2 as [GOT2 GUARD2]. change bsegs with bsegs in GOT2, GUARD2. unfold got_ssp, ssp_guard in GOT2, GUARD2.
      assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -32) [CB 8 (firstn 8 (firstn 16 (firstn 24 junk))); C8 canary; C8 s0; C8 ra]).
      { eapply (rw_cells_transport bsegs _ _ m2); [exact FR | exact MU2 | exact WM2 | cbn; unfold STDIO_WRITE_DEPTH in *; lia]. }
      step. step. step. if_false. step. step. step. step.
      release_frame FR2 ST2 (bv_unsigned sp).
      unfold stdout_writefn_post, so_after, stdout_cells, wfn_of, lbf_of, file_cells. rewrite FIRST. cbn [so_first so_buf so_lbf_nl].
      sys_finish.
      + apply (munch_trans _ m m0 m2).
        * eapply munch_weaken; [| exact MU]. unfold sub_fp, STDIO_WRITE_DEPTH, STDOUT_WRITE_DEPTH in *; cbn [outside]; intros; lia.
        * eapply munch_weaken; [| exact MU2]. unfold sub_fp, STDIO_WRITE_DEPTH, STDOUT_WRITE_DEPTH in *; cbn [outside]; intros; lia.
      + eapply wmono_trans; [exact WM | exact WM2].
      + split; [exact GOT2 | exact GUARD2].
      + rewrite ?set_set. reflexivity.
    -
      apply implAM_retb. unfold stdout_stdio_write. apply (implAM_rdso get_so).
      pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)] m) as MU.
      assert (LBB : length (to_bytes (so_buf (get_so st))) = length (so_buf (get_so st))) by (unfold to_bytes; apply length_map).
      eapply implAM_bind.
      { eapply (stdio_write_spec (St:=St)) with (B := RSTDOUT_BUF) (fd := 1) (Fp := RSTDOUT) (buf := so_buf (get_so st)) (s := s) (S := S)
          (lo := lo) (canary := canary) (wend := RSTDOUT_BUF + 1024) (bufsize := 1024) (mode := mode) (lbf := if so_lbf_nl (get_so st) then 10 else 4294967295) (tail := tail)
          (flags := flags) (wfn := F_STDIO_WRITE); try reflexivity; rewrite ?unsigned_lit by lia.
        all: try first [ exact FC | exact ST | exact MI | exact BUFL | exact BUFB | exact SRC | split; [exact GOT | exact GUARD]
                   | lia | unfold STDIO_WRITE_DEPTH in *; lia | unfold GLOBALS_TOP; lia | unfold got_ssp; lia | unfold ssp_guard; lia ].
        all: first [ destruct SEPS as [-> | [S1 S2]]; [left; reflexivity | right; split; lia]
                   | right; unfold zlength in BUFL |- *; split; lia
                   | exact RS | exact RIMG
                   | unfold STDIO_WRITE_DEPTH, GLOBALS_TOP in *; unfold zlength in BUFL |- *; solve_rng ]. }
      cbv beta. intros [] st' ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
      apply implAM_upd. apply evtF_done. rewrite ?get_set.
      unfold stdout_writefn_post, so_after, stdout_cells, wfn_of, lbf_of, file_cells. rewrite FIRST. cbn [so_first so_buf so_lbf_nl].
      sys_finish.
      + eapply munch_weaken; [| exact MU2]. unfold sub_fp, STDIO_WRITE_DEPTH, STDOUT_WRITE_DEPTH in *; cbn [outside]; intros; lia.
      + rewrite ?set_set. reflexivity.
  Qed.
End StdoutWrite.
End CANSEC3.
End F_stdout_write.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Image FP.
Module F_vfprintf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
Import BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt P5w.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= lia3.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation z64 := (Z_to_bv 64 0) (only parsing).
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Section CANSEC1.
Context {rc : runConstT}.
Theorem towrite_proof : towrite_stmt.
Proof using . ltac2:(PinC.pin_clear []).
  unfold towrite_stmt. intros until tail. intros FC NOWR B0 BHI BS0 MI RFP.
  pose proof (CodeAt.code_okb_sound bsegs Symbols.AsanUbsan.s___towrite P5w.__towrite_items
    ltac:(vm_compute; reflexivity)) as TWC.
  exact (P5w.towrite_walk bsegs Symbols.AsanUbsan.s___towrite (proj1 TWC) (proj2 TWC) RNG ra sp gp tp t0 t1 t2 s0 s1
           a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m flags mode
           (Z_to_bv 64 0xffffffff) 0 0 Symbols.AsanUbsan.s___stdio_close wend wpos wbase writefn
           Symbols.AsanUbsan.s___stdio_seek buf bufsize fd lbf [C4 (Z_to_bv 64 0); CB 80 tail] FC NOWR B0 BHI BS0 MI
           RFP).
Qed.
Lemma arg_ok_vf : forall Fp B BS RNG m m' lo sp sp' ap w a,
  arg_ok Fp B BS RNG m lo sp ap w a -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> wmono bsegs m m' ->
  appW [(lo, sp); (Fp, Fp + 232)] -> arg_ok Fp B BS RNG m' lo sp' ap w a.
Proof using . ltac2:(PinC.pin_clear []).
  intros Fp B BS RNG m m' lo sp sp' ap w a H Hsp MU WM AW. destruct a as [s|i|u|d]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & D5 & RG & r & RC & IR & RR). exists slack.
  split; [|repeat (split; [first [assumption | lia]|])].
  - eapply bytes_at_transport; [exact BY | exact MU |].
    cbn [disjoint_from]. rewrite length_app, zb_length. cbn [length]. unfold zlength in *. lia.
  - exists r. split; [| split; [exact IR | exact RR]]. eapply rclean_transport; [exact RC | exact MU | exact WM | exact AW].
Qed.
Lemma args_ok_vf : forall Fp B BS RNG m m' lo sp sp' ap ws args,
  args_ok Fp B BS RNG m lo sp ap ws args -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> wmono bsegs m m' ->
  appW [(lo, sp); (Fp, Fp + 232)] -> args_ok Fp B BS RNG m' lo sp' ap ws args.
Proof using . ltac2:(PinC.pin_clear []).
  intros Fp B BS RNG m m' lo sp sp' ap ws args. revert ws. induction args as [|a args IH]; intros ws H Hsp MU WM AW; [destruct ws; exact I|].
  cbn [args_ok] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_ok_vf; eassumption | apply IH; assumption].
Qed.
Lemma rwc_eq : forall m A A' cs, rw_cells bsegs m A cs -> A = A' -> rw_cells bsegs m A' cs.
Proof using . ltac2:(PinC.pin_clear []). intros m A A' cs H <-. exact H. Qed.
End CANSEC1.
Section CANSEC2.
Context {rc : runConstT}.
Definition VF_FRAME : Z := 368.
End CANSEC2.
End F_vfprintf.
Module Printf_bridge.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Exec ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Exec ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto.
Import C8_1.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
Import BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Section StderrBridge.
  Context {St : Type}.
  Definition FLUSH_stderr : M (list Z * St) unit :=
    fun bs => let '(buf, st) := bs in
      ebind (stdio_write 2 buf [] st) (fun r => ITree.Ret (Ok (tt, (@nil Z, snd r)))).
  Lemma stdio_write_loop_leaves : forall fuel fd iov (st : St),
    tforall (fun r => match r with Ok q => snd q = st | Unr => True end) (stdio_write_loop fuel fd iov st).
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    induction fuel as [|fuel IH]; intros fd iov st; cbn [stdio_write_loop].
    - cbn. exact I.
    - unfold mbind, msys, enode, ebind. cbn [ITree.bind].
      intros x. destruct (dec_writev (iov_total iov) x) as [k|]; cbn [ITree.bind fst snd].
      + destruct (k =? iov_total iov); [cbn; reflexivity | apply IH].
      + exact I.
  Qed.
  Lemma stdio_writev_leaves : forall fd buf s (st : St),
    tforall (fun r => match r with Ok q => snd q = st | Unr => True end) (stdio_write fd buf s st).
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros fd buf s st. unfold stdio_write.
    destruct (WRITE_MAX <? zlength buf + zlength s); [cbn; exact I | apply stdio_write_loop_leaves].
  Qed.
  Lemma OUT_stderr_leaves : forall p buf (st : St),
    tforall (fun r => match r with Ok q => snd (snd q) = st | Unr => True end) (OUT_stderr p (buf, st)).
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros p buf st. unfold OUT_stderr.
    destruct (INTERNAL_BUFSIZ - zlength buf <? zlength p); [|cbn; reflexivity].
    unfold ebind. eapply tforall_bind; [apply stdio_writev_leaves|]. intros [|[a s']] H; cbn; [exact I | exact H].
  Qed.
  Lemma outsk_flush_leaves : forall ps buf (st : St),
    tforall (fun r => match r with Ok q => snd (snd q) = st | Unr => True end) (outsk OUT_stderr ps FLUSH_stderr (buf, st)).
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    induction ps as [|p ps IH]; intros buf st; cbn [outsk].
    - unfold FLUSH_stderr, ebind. eapply tforall_bind; [apply stdio_writev_leaves|]. intros [|[a s']] H; cbn; [exact I | exact H].
    - unfold mbind at 1. unfold ebind. eapply tforall_bind; [apply OUT_stderr_leaves|].
      intros [|[[] [buf' st']]] H; cbn in H |- *; [exact I|]. subst st'. apply IH.
  Qed.
  Lemma stderr_bridgeF : forall RNG ps buf (st : St) (Q : St -> footprint -> machine_state -> Prop) ms,
    implS bsegs RNG (outsk OUT_stderr ps FLUSH_stderr (buf, st)) (epostF (fun p RNG' ms' => Q (snd (snd p)) RNG' ms')) ms ->
    implS bsegs RNG (mbind (stderr_pieces buf ps) (fun b => stdio_write 2 b []) st) (epostF (fun p RNG' ms' => Q (snd p) RNG' ms')) ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros RNG ps; revert RNG. induction ps as [|p ps IH]; intros RNG buf st Q ms H; cbn [outsk stderr_pieces] in H |- *.
    -
      rewrite mbind_mret. unfold FLUSH_stderr, ebind in H.
      eapply (implF_bind_elim bsegs _ _ RNG _ _ _ _ _ _ (stdio_writev_leaves 2 buf [] st)); [|exact H].
      intros [|[[] st']] RNG' ms' Hr Hi; cbn in Hi |- *; [apply evtF_done; exact I|].
      cbn in Hi. exact Hi.
    - destruct (INTERNAL_BUFSIZ - zlength buf <? zlength p) eqn:T.
      +
        unfold mbind at 1 in H. unfold OUT_stderr in H. rewrite T in H. unfold ebind in H.
        apply implF_bind_assoc_rev in H.
        unfold mbind at 1. change ((stdio_write 2 buf p ;;; stderr_pieces [] ps) st) with (ebind (stdio_write 2 buf p st) (fun q => stderr_pieces [] ps (snd q))).
        unfold ebind. apply implF_bind_assoc.
        eapply (implF_bind_ext2 bsegs _ _ RNG _ _ _ _ _ _ _ (stdio_writev_leaves 2 buf p st)); [|exact H].
        intros [|[[] st']] RNG' ms' Hr Hi; cbn [ITree.bind] in Hi |- *.
        * exact Hi.
        * cbn in Hr. subst st'. apply IH. exact Hi.
      +
        unfold mbind at 1 in H. unfold OUT_stderr in H. rewrite T in H. cbn [ebind ITree.bind fst snd] in H.
        apply IH. exact H.
  Qed.
  Lemma stderr_bridgeA : forall RNG ps buf (st : St) (Q : St -> machine_state -> Prop) ms,
    implAM RNG (outsk OUT_stderr ps FLUSH_stderr) (buf, st) (fun _ bs ms' => Q (snd bs) ms') ms ->
    implAM RNG (mbind (stderr_pieces buf ps) (fun b => stdio_write 2 b [])) st (fun _ st' ms' => Q st' ms') ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros RNG ps buf st Q ms H. unfold implAM, postF in *.
    pose proof (@stderr_bridgeF RNG ps buf st (fun s R m => R = RNG /\ Q s m) ms) as BR.
    eapply implF_mono.
    - apply BR. eapply implF_mono; [exact H|]. intros [|[[] [b s']]] RNG' ms' Hp; cbn in *; exact Hp.
    - intros [|[b s']] RNG' ms' Hp; cbn in *; exact Hp.
  Qed.
End StderrBridge.
End CANSEC1.
End Printf_bridge.
Module Stdio_kit2.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma rw_cells_recast3 : forall m A cs cs', rw_cells bsegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells bsegs m A cs'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.
Lemma fmt_bytes_at : forall m A f, mem_inv bsegs m -> ro_bytes_b bsegs A (zb f) = true -> 0 <= A -> A + zlength f <= 2^64 ->
  bytes_at bsegs m A (zb f).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A f MI RB H0 H1.
  pose proof (ro_cells_bytes_at bsegs m A _ (ro_cells_image bsegs m A (zb f) MI RB H0 ltac:(rewrite zb_length; unfold zlength in H1; lia))) as B.
  cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
Qed.
End CANSEC1.
Ltac forall_range := repeat (apply Forall_cons; [lia|]); apply Forall_nil.
End Stdio_kit2.
Module Stdio_kitI.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells C8_2.I_memset C8_2.I_memcpy.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition memset_postZ (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (D C N : Z) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(q - 2240, q); (D, D + N)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo q
    /\ rw_cells bsegs m' D [CB (Z.to_nat N) (repeat (Z_to_bv 8 (C mod 256)) (Z.to_nat N))].
Lemma memset_callZ : forall RNG (SLO SHI RLO RHI : Z) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q D C N : Z) (junk : list byte) (lo : Z),
  rw_cells bsegs m D [CB (Z.to_nat N) junk] ->
  mem_inv bsegs m ->
  (0 <= q < 2^64)%Z -> (0 <= D < 2^64)%Z -> (0 <= C < 2^64)%Z -> (0 <= N < 2^64)%Z ->
  stk bsegs m lo q -> (lo <= q - 2240)%Z -> (KHIGH <= lo)%Z ->
  ashenv m -> shclean m SLO SHI RLO RHI -> (SLO <= D)%Z -> (D + N <= SHI)%Z ->
  (D + N <= lo \/ q <= D)%Z -> (N <= 2^40)%Z ->
  rng_aimg RNG -> rng RNG lo (q - lo) -> rng RNG D N -> rng RNG (shad RLO) (shad RHI - shad RLO) ->
  evtF bsegs RNG (memset_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D C N lo m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 C) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s___interceptor_trampoline_memset) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until lo. intros DST MI Hq HD HC HN ST LO KH ENV SH S1 S2 SEP N40 RIMG RSTK RD RSH.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  assert (Ed : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; lia).
  assert (Ec : bv_unsigned (Z_to_bv 64 C) = C) by (apply unsigned_lit; lia).
  assert (En : bv_unsigned (Z_to_bv 64 N) = N) by (apply unsigned_lit; lia).
  pose proof (wmono_refl bsegs m) as WM. pose proof (munch_refl [(q - 2240, q); (D, D + N)]%Z m) as MU.
  destruct (ashenv_core _ ENV) as (E1 & E2 & E3 & E4 & E5 & E6).
  pose proof (shclean_sub _ _ _ _ _ D (D + N) SH S1 ltac:(lia) S2) as SH'.
  destruct SH' as (U & HU & WR & AB).
  step.
  eapply evtF_mono.
  { eapply (memset_i_spec RNG ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 C) (Z_to_bv 64 N)) with (RLO2 := RLO) (RHI2 := RHI);
      rewrite ?Eq, ?Ed, ?En; unfold ICPT_DEPTH in *; try eassumption; try lia. }
  intros ms' P. unfold memset_i_post in P. rewrite !Eq, !Ed, !Ec, !En in P. unfold memset_postZ, ICPT_DEPTH.
  destruct_exs P. destruct P as (E & MU' & REST). repeat (lazymatch goal with |- ex _ => eexists end).
  split; [exact E|]. split; [| exact REST].
  eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
Qed.
Definition memcpy_postZ (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (D : Z) (a1 a2 : word) (src : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(q - 2240, q); (D, D + bv_unsigned a2)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo q
    /\ rw_cells bsegs m' D [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at bsegs m' (bv_unsigned a1) src.
Lemma memcpy_callZ : forall RNG (SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 : Z) ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q D : Z) (src junk : list byte) (lo : Z),
  bytes_at bsegs m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells bsegs m D [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (0 <= q < 2^64)%Z -> (0 <= D < 2^64)%Z ->
  (bv_unsigned a1 + bv_unsigned a2 <= D \/ D + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  mem_inv bsegs m ->
  stk bsegs m lo q -> (lo <= q - 2240)%Z -> (KHIGH <= lo)%Z ->
  ashenv m ->
  shclean m SLO1 SHI1 RLO1 RHI1 -> (SLO1 <= bv_unsigned a1)%Z -> (bv_unsigned a1 + bv_unsigned a2 <= SHI1)%Z ->
  shclean m SLO2 SHI2 RLO2 RHI2 -> (SLO2 <= D)%Z -> (D + bv_unsigned a2 <= SHI2)%Z ->
  (bv_unsigned a1 + bv_unsigned a2 <= q - 2240 \/ q <= bv_unsigned a1)%Z ->
  (D + bv_unsigned a2 <= lo \/ q <= D)%Z ->
  (bv_unsigned a2 <= 2^40)%Z ->
  rng_aimg RNG -> rng RNG lo (q - lo) -> rng RNG (bv_unsigned a1) (bv_unsigned a2) -> rng RNG D (bv_unsigned a2) ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF bsegs RNG (memcpy_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D a1 a2 src lo m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s___interceptor_trampoline_memcpy) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until lo. intros SRC LEN DST Hq HD SEP MI ST LO KH ENV SH1 S11 S12 SH2 S21 S22 SEPS SEPD N40 RIMG RSTK RS RD RSH1 RSH2.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  assert (E : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; lia).
  pose proof (bv_unsigned_in_range 64 a1) as R1. pose proof (bv_unsigned_in_range 64 a2) as R2. unfold bv_modulus in R1, R2. cbn in R1, R2.
  pose proof (wmono_refl bsegs m) as WM.
  pose proof (munch_refl [(q - 2240, q); (D, D + bv_unsigned a2)]%Z m) as MU.
  destruct (ashenv_core _ ENV) as (E1 & E2 & E3 & E4 & E5 & E6).
  pose proof (shclean_sub _ _ _ _ _ (bv_unsigned a1) (bv_unsigned a1 + bv_unsigned a2) SH1 S11 ltac:(lia) S12) as (U1 & HU1 & WR1 & AB1).
  pose proof (shclean_sub _ _ _ _ _ D (D + bv_unsigned a2) SH2 S21 ltac:(lia) S22) as (U2 & HU2 & WR2 & AB2).
  step.
  eapply evtF_mono.
  { eapply (memcpy_i_spec RNG ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D)) with (src := src) (junk := junk)
      (RLO1 := RLO1) (RHI1 := RHI1) (RLO2 := RLO2) (RHI2 := RHI2);
      rewrite ?E, ?Eq; try eassumption; try lia. }
  intros ms' P. unfold memcpy_i_post in P. rewrite !E, !Eq in P. unfold memcpy_postZ. exact P.
Qed.
Definition memcpy_postv (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Dst Src N : Z) (src : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(q - 2240, q); (Dst, Dst + N)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo q
    /\ rw_cells bsegs m' Dst [CB (Z.to_nat N) src]
    /\ bytes_at bsegs m' Src src.
Lemma memcpy_callw : forall RNG (SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 : Z) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q Dst Src N : Z) (src junk : list byte) (lo : Z),
  bytes_at bsegs m Src src -> length src = Z.to_nat N -> rw_cells bsegs m Dst [CB (Z.to_nat N) junk] ->
  (Src + N <= Dst \/ Dst + N <= Src)%Z -> (0 <= N < 2^64)%Z -> (0 <= Src < 2^64)%Z -> (0 <= Dst < 2^64)%Z -> mem_inv bsegs m ->
  (0 <= q < 2^64)%Z ->
  stk bsegs m lo q -> (lo <= q - 2240)%Z -> (KHIGH <= lo)%Z ->
  ashenv m ->
  shclean m SLO1 SHI1 RLO1 RHI1 -> (SLO1 <= Src)%Z -> (Src + N <= SHI1)%Z ->
  shclean m SLO2 SHI2 RLO2 RHI2 -> (SLO2 <= Dst)%Z -> (Dst + N <= SHI2)%Z ->
  (Src + N <= q - 2240 \/ q <= Src)%Z ->
  (Dst + N <= lo \/ q <= Dst)%Z ->
  (N <= 2^40)%Z ->
  rng_aimg RNG -> rng RNG lo (q - lo) -> rng RNG Src N -> rng RNG Dst N ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF bsegs RNG (memcpy_postv ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Dst Src N src lo m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) (Z_to_bv 64 Src) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s___interceptor_trampoline_memcpy) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until lo. intros BA LEN DC SEP HN HS HD MI Hq ST LO KH ENV SH1 S11 S12 SH2 S21 S22 SEPS SEPD N40 RIMG RSTK RS RD RSH1 RSH2.
  assert (ED : bv_unsigned (Z_to_bv 64 Dst) = Dst) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (Z_to_bv 64 Src) = Src) by (apply unsigned_lit; lia).
  assert (EN : bv_unsigned (Z_to_bv 64 N) = N) by (apply unsigned_lit; lia).
  eapply evtF_mono.
  { eapply (memcpy_callZ RNG SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 ra gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Src) (Z_to_bv 64 N)) with (src := src) (junk := junk) (q := q);
      rewrite ?ED, ?ES, ?EN; try eassumption; try lia. }
  intros ms' P. unfold memcpy_postZ in P. rewrite ES, EN in P. exact P.
Qed.
End CANSEC1.
End Stdio_kitI.
Module F_fwritex_gen.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt P2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Section CANSEC1.
Context {rc : runConstT}.
Definition fwx_nofit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp S l wfn lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 (Z_to_bv 64 wfn) t2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 l) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 wfn) fc None m' (seg_rom bsegs)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp).

Lemma fwritex_code_AU : CodeAt.code_ok bsegs Symbols.AsanUbsan.s___fwritex
  (P2.__fwritex_items Symbols.AsanUbsan.s___towrite Symbols.AsanUbsan.s___interceptor_trampoline_memcpy).
Proof using . apply CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.

Lemma fwx_nofit : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) (S l lo : Z),
  rw_cells bsegs m Fp (file_cells flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos <= wend) -> (wend - wpos < l < 2^64) -> (0 <= S < 2^64) -> (0 <= wfn < 2^64) -> (wfn mod 2 = 0) ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) ->
  mem_inv bsegs m ->
  (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 ->
  evtF bsegs RNG (fwx_nofit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp S l wfn lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.AsanUbsan.s___fwritex) fc None m (seg_rom bsegs)).
Proof using . exact (P2.fwx_nofit_g bsegs Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s___towrite
  Symbols.AsanUbsan.s___interceptor_trampoline_memcpy Symbols.AsanUbsan.s___stdio_close Symbols.AsanUbsan.s___stdio_seek
  (proj1 fwritex_code_AU) (proj2 fwritex_code_AU)). Qed.

Definition fwx_ret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (cap : nat) (junk src : list byte) (S l r lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' Fp (file_cells flags wend (wpos + l) wbase wfn bufp bufsize fd mode lbf tail)
    /\ rw_cells bsegs m' wpos [CB (length src) src; CB (cap - length src) (skipn (length src) junk)]
    /\ bytes_at bsegs m' S src.

Lemma fwx_fit_plain : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (cap : nat) (junk src : list byte) (S l lo : Z) (SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 : Z),
  rw_cells bsegs m Fp (file_cells flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  rw_cells bsegs m wpos [CB cap junk] -> Z.of_nat cap = wend - wpos ->
  bytes_at bsegs m S src -> Z.of_nat (length src) = l ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos) -> (l <= wend - wpos) -> (S < 2^64) ->
  (2^31 <= lbf < 2^32) ->
  stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) -> (bv_unsigned sp < 2^63) ->
  mem_inv bsegs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  (wend <= lo \/ bv_unsigned sp <= wpos) -> (wend <= Fp \/ Fp + 232 <= wpos) ->
  (S + l <= wpos \/ wend <= S) -> (S + l <= lo \/ bv_unsigned sp <= S) -> (S + l <= Fp \/ Fp + 232 <= S) ->
  (KHIGH <= lo) -> (lo <= bv_unsigned sp - 64 - 2240) -> (l <= 2^40) ->
  ashenv m -> ashsafe [(Fp + 40, Fp + 48); (wpos, wpos + l)] -> appW [(Fp + 40, Fp + 48); (wpos, wpos + l)] ->
  shclean m SLO1 SHI1 RLO1 RHI1 -> (SLO1 <= S) -> (S + l <= SHI1) -> (SLO1 < SHI1) ->
  shclean m SLO2 SHI2 RLO2 RHI2 -> (SLO2 <= wpos) -> (wpos + l <= SHI2) -> (SLO2 < SHI2) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG Fp 232 -> rng RNG S l -> rng RNG wpos (Z.of_nat cap) ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF bsegs RNG (fwx_ret_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp flags wend wpos wbase wfn bufp bufsize fd mode lbf tail cap junk src S l l lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.AsanUbsan.s___fwritex) fc None m (seg_rom bsegs)).
Proof using . exact (P2.fwx_fit_plain_w bsegs 0x10000 0x5f7000 Symbols.AsanUbsan.s___fwritex
  Symbols.AsanUbsan.s___towrite
  Symbols.AsanUbsan.s___interceptor_trampoline_memcpy Symbols.AsanUbsan.s___stdio_close Symbols.AsanUbsan.s___stdio_seek
  Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p100 (proj1 fwritex_code_AU) (proj2 fwritex_code_AU)
  ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
  ashenv ashsafe appW appW_cons shclean_transport_app memcpy_postv eq_refl ashenv_transport
  ashsafe_cons_high memcpy_callw). Qed.
End CANSEC1.
End F_fwritex_gen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Stdio_iface.
Module F_fwrite.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
Import BothStatementsAndOutput.F_printf_iface.
Import C8_2.F_stdio_write C8_2.F_fwritex_gen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_iface
  StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt P2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Section CANSEC2.
Context {rc : runConstT}.
Lemma fwrite_code_AU : CodeAt.code_ok bsegs Symbols.AsanUbsan.s_fwrite
  (P2.fwrite_items Symbols.AsanUbsan.s___lockfile Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s___unlockfile).
Proof using . apply CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.

Theorem fwrite_diag_proof {St : Type} : @fwrite_diag_stmt St.
Proof using .
  exact (P2.fwrite_diag_w (St := St) bsegs 0x10000 0x5f7000 Symbols.AsanUbsan.s_fwrite Symbols.AsanUbsan.s___lockfile
    Symbols.AsanUbsan.s___unlockfile Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s___towrite
    Symbols.AsanUbsan.s___interceptor_trampoline_memcpy Symbols.AsanUbsan.s___stdio_close
      Symbols.AsanUbsan.s___stdio_seek
    Symbols.AsanUbsan.s___stdio_write Symbols.AsanUbsan.s___stderr_FILE got_ssp ssp_guard Symbols.AsanUbsan.s_ofl_lock
    (proj1 fwrite_code_AU) (proj2 fwrite_code_AU) (proj1 C8_2.F_fwritex_gen.fwritex_code_AU) (proj2
      C8_2.F_fwritex_gen.fwritex_code_AU)
    ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
    ltac:(split; apply Z.leb_le; reflexivity) eq_refl eq_refl ltac:(split; apply Z.leb_le; reflexivity)
    (@BothW.MonadF.implAM_post_evt) (fun St' => stdio_write_spec (St := St'))).
Qed.
End CANSEC2.
End F_fwrite.
Module F_fwritex_stderr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
Import BothStatementsAndOutput.F_printf_iface.
Import C8_2.F_stdio_write C8_2.F_fwritex_gen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zb. apply map_app. Qed.
Lemma zb_length : forall a, length (zb a) = length a.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zb. apply length_map. Qed.
Theorem fwritex_stderr_proof : fwritex_stderr_stmt.
Proof using . ltac2:(PinC.pin_clear []).
  unfold fwritex_stderr_stmt, out_stmt. intros St B RB. intros until canary.
  intros SINK SRC BYT BSL -> -> ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPS1 SEPS2 SEPS3.
  intros KH ENV RS1 IN1 RB1 INB RSTK RIMG RSRC RFP RBUF RSH1 RSH2 S47.
  pose proof (rclean_shclean _ _ RS1) as SH1. pose proof (rclean_lt _ _ RS1) as LT1. unfold inreg in IN1. destruct IN1 as [IN1a IN1b].
  pose proof (rclean_shclean _ _ RB1) as SH2. pose proof (rclean_lt _ _ RB1) as LT2. unfold inreg in INB. destruct INB as [INBa INBb].
  unfold rrng in RSH1, RSH2.
  destruct st as [buf st].
  destruct SINK as (flags & mode & tail & rest & FC & FL32 & FL8 & BUF & LEN & BHI & BGLO). cbn [fst] in FC, BUF, LEN.
  unfold OUT_DEPTH, GLOBALS_TOP, INTERNAL_BUFSIZ in *.
  change bsegs with bsegs in *.
  destruct SSP as [GOT GUARD]. change bsegs with bsegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : length (zb bs) = length bs) by apply zb_length.
  pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LR : 0 <= zlength rest) by (unfold zlength; lia).
  assert (LS : 0 <= zlength bs) by (unfold zlength; lia).
  unfold zlength in *.
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  assert (SAFE : forall wpos l, B <= wpos -> 0 <= l -> ashsafe [(646792 + 40, 646792 + 48); (wpos, wpos + l)]).
  { intros wpos l H1 H2. unfold ashsafe; cbn [disjoint_from]. unfold GLOBALS_TOP in *. repeat split; lia. }
  assert (APW : forall wpos l, B <= wpos -> 0 <= l -> wpos + l <= B + 80 -> appW [(646792 + 40, 646792 + 48); (wpos, wpos + l)]).
  { intros wpos l H1 H2 H3. pose proof (shclean_app_blk _ _ _ _ _ SH2) as AB. unfold app_blk in AB.
    apply appW_cons; [left; cbn; unfold KLOW; lia|]. apply appW_cons; [cbn [fst snd]; unfold KLOW, KHIGH in *; lia|]. apply appW_nil. }
  pose proof BUF as BUF0.
  apply (rw_cells_split_CB bsegs _ _ [] 80 (zb buf ++ rest) [] [length buf; 80 - length buf]%nat) in BUF; [| cbn; unfold zlength in *; lia].
  cbn [mk_CB_cells app] in BUF.
  rewrite firstn_app, zb_length, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 in BUF by (rewrite zb_length; lia).
  rewrite skipn_app, zb_length, Nat.sub_diag, skipn_O, skipn_all2 in BUF by (rewrite zb_length; lia). cbn [app] in BUF.
  apply (proj1 (rw_cells_app bsegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
  cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite ?firstn_all2 in BUFb by lia.
  unfold implAM, OUT_stderr.
  destruct (80 - zlength buf <? zlength bs) eqn:CMP.
  -
    pose proof (proj1 (Z.ltb_lt _ _) CMP) as CMP'. unfold zlength in CMP'.
    eapply implF_evtF.
    { eapply (fwx_nofit RNG) with (lo := lo); [exact FC | exact EA0 | reflexivity | reflexivity | lia | lia | unfold zlength in *; lia | lia | lia | reflexivity | exact ST | lia | lia | exact MI | lia | exact RSTK | exact RFP]. }
    cbv beta. intros ms1 PO.
    destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
    unfold file_cells in FC.
    transport_after_call bsegs m m1 MU1 WM1.
    unfold INTERNAL_BUFSIZ. cbv beta iota zeta. match goal with |- context [if ?c then _ else _] => replace c with true by (symmetry; exact CMP) end. cbv beta iota zeta.
    eapply implF_ebind.
    { eapply (stdio_write_spec (St:=St) RNG) with (B := B) (fd := 2) (Fp := 646792) (buf := buf) (s := bs) (S := S) (lo := lo) (canary := canary)
        (wend := B + 80) (bufsize := 80) (mode := mode) (lbf := 0xffffffff) (tail := tail) (flags := flags) (wfn := F_STDIO_WRITE);
        try reflexivity.
      - exact FC.
      - apply (bytes_at_ext _ _ _ _ _ (rw_cells_bytes_at _ _ _ _ BUFa)). cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
      - exact SRC.
      - lia.
      - exact ST1.
      - unfold STDIO_WRITE_DEPTH. lia.
      - unfold GLOBALS_TOP in *; lia.
      - split; [exact GOT | exact GUARD].
      - exact MI1.
      - lia. - lia.
      - unfold got_ssp. lia.
      - unfold ssp_guard. lia.
      - lia. - lia.
      - unfold zlength. lia.
      - lia.
      - lia.
      - unfold zlength. lia.
      - right. unfold zlength. lia.
      - right. unfold zlength, GLOBALS_TOP in *. split; lia.
      - solve_rng.
      - eapply rng_sub; [exact RFP| lia| lia].
      - eapply rng_sub; [exact RBUF| lia| unfold zlength in *; lia].
      - exact RSRC.
      - exact RIMG.
      - exact SPHI. - exact BHI. - clear - S47 BS LSB; unfold zlength in *; lia. }
    cbv beta. intros [[] st'] RNG' ms' [-> PO]. cbn [fst snd] in PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDIO_WRITE_DEPTH in MU2.
    apply implAM_retF. cbn [fst snd]. apply evtF_done.
    pose proof (rw_cells_transport bsegs _ m1 m2 _ _ BUF0 MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport bsegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
    unfold out_post, SR. do 16 eexists. split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m2).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2] |]. split; [exact MI2|]. split; [exact ST2|].
    split.
    {
      exists flags, mode, tail, (zb buf ++ rest). cbn [fst].
      split; [rewrite Z.add_0_r; exact FC2|]. split; [exact FL32|]. split; [exact FL8|].
      split; [exact BUF2|]. split; [| split; [exact BHI| exact BGLO]].
      unfold zlength. cbn [length]. rewrite length_app, zb_length. lia. }
    split; [exact SSP2 | exact SRC2].
  -
    pose proof (proj1 (Z.ltb_ge _ _) CMP) as CMP'. unfold zlength in CMP'.
    cbv beta iota zeta. match goal with |- context [if ?c then _ else _] => replace c with false by (symmetry; exact CMP) end. cbv beta iota zeta.
    apply implAM_retF. cbn [fst snd].
    unfold file_cells in FC.
    eapply evtF_mono.
    { eapply (fwx_fit_plain RNG ra sp gp tp t0 t1 t2 s0 s1 a0) with (lo := lo) (cap := (80 - length buf)%nat) (src := zb bs) (S := S)
        (Fp := 646792) (wend := B + 80) (wpos := B + Z.of_nat (length buf)) (junk := rest)
        (SLO1 := r_lo rs) (SHI1 := r_hi rs) (RLO1 := r_rlo rs) (RHI1 := r_rhi rs) (SLO2 := r_lo RB) (SHI2 := r_hi RB) (RLO2 := r_rlo RB) (RHI2 := r_rhi RB);
        [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity | try lia .. ];
        first [ exact ST | exact MI | exact KH | exact ENV | exact SH1 | exact SH2 | exact RSTK | exact RIMG | exact RSRC | exact RFP | exact RSH1 | exact RSH2
              | apply SAFE; lia | apply APW; lia | eapply rng_sub; [exact RBUF| lia| lia] | solve_rng | lia ].
    }
    cbv beta. intros ms' PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
    unfold out_post, SR. do 16 eexists.
    split. { reflexivity. }
    split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
    assert (GOT2 : rw_cells bsegs m2 632160 [C8 (Z_to_bv 64 6245072)]).
    { eapply (rw_cells_transport bsegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
    assert (GUARD2 : rw_cells bsegs m2 6245072 [C8 canary]).
    { eapply (rw_cells_transport bsegs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
    assert (BUFa2 : rw_cells bsegs m2 B [CB (length buf) (zb buf)]).
    { eapply (rw_cells_transport bsegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
    split.
    {
      exists flags, mode, tail, (skipn (length (zb bs)) rest). cbn [fst].
      split. { unfold zlength. rewrite length_app, Nat2Z.inj_add, Z.add_assoc. exact FC2. }
      split; [exact FL32|]. split; [exact FL8|].
      split.
      {
        assert (J : rw_cells bsegs m2 B ([] ++ [CB (length buf) (zb buf); CB (length (zb bs)) (zb bs); CB (80 - length buf - length (zb bs))%nat (skipn (length (zb bs)) rest)] ++ [])).
        { cbn [app]. apply (proj2 (rw_cells_app bsegs _ _ [_] _)); split; [exact BUFa2|].
          cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        rewrite zb_app, <- app_assoc. rewrite LSB in J |- *.
        replace (length buf + (length bs + (80 - length buf - length bs + 0)))%nat with 80%nat in J by lia. exact J. }
      split; [| split; [exact BHI| exact BGLO]].
      unfold zlength. rewrite length_app, length_skipn, LSB. lia. }
    split; [split; [exact GOT2 | exact GUARD2] | exact SRC2].
Qed.
End CANSEC1.
End F_fwritex_stderr.
Module F_fwritex_stdout.
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::=
  C8_1.Defaults_ShadowTac.acc_facts_default B.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::=
  C8_1.Defaults_Step.is_concrete_map_default R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::=
  C8_1.Defaults_Step.map_cbv_get_default.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::=
  C8_1.Defaults_Step.map_cbv_set_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  C8_1.Defaults_Step.mem_after_store_default.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.StepF.mem_after_store ::=
  C8_1.Defaults_StepF.mem_after_store_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::=
  C8_1.Defaults_Step.mem_after_store_opt_default.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.StepF.mem_after_store_opt ::=
  C8_1.Defaults_StepF.mem_after_store_opt_default.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::=
  MachineStepsAndNumberGoals.Step.solve_load_base.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv
  m ro ::= C8_1.Defaults_Step.step_core_default segs R F pc fc rv m ro.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.StepF.step_core segs RNG R F pc
  fc rv m ro ::= C8_1.Defaults_StepF.step_core_default segs RNG R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= C8_1.Defaults_Step.transport_chunks_default segs m a bs.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::=
  C8_1.Defaults_Step.zstep_default.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.StepF.zstep ::=
  C8_1.Defaults_StepF.zstep_default.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
Import BothStatementsAndOutput.F_printf_iface.
Import C8_2.F_stdio_write C8_2.F_fwritex_gen C8_2.F_stdout_write.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow SysStepF.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::=
  lazymatch R with | TNode _ _ _ => idtac | TEmpty => idtac |
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame.mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac end.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= let g :=
  lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [tget
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame.mkR] in g in
  MachineStepsAndNumberGoals.Step.set_concl g'.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= let g :=
  lazymatch goal with |- ?g => g end in let g' := eval cbv beta iota delta [tset
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame.mkR] in g in
  MachineStepsAndNumberGoals.Step.set_concl g'.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  lazymatch goal with | |- OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Exec.evt ?segs ?Q
  (MachineSteps_MStateAndPropExec.MState.MS ?R ?F ?pc ?fc ?rv (write_to_mem
  ?m (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Mem.wa (?A + Z.of_nat ?kn)) ?bs) ?ro)
  => let c' := MachineStepsAndNumberGoals.Step.cell_of_bytes bs in let
  n := eval cbv in (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.csize c') in
  lazymatch goal with | H : MachineStepsAndNumberGoals.Step.rw_cells
  segs m A ?cs0 |- _ =>
  MachineStepsAndNumberGoals.Step.split_for_access H segs m A cs0 kn n;
  let cs := lazymatch type of H with
  MachineStepsAndNumberGoals.Step.rw_cells _ _ _ ?cs => cs end in let c
  := MachineStepsAndNumberGoals.Step.eval_cell_at cs kn in lazymatch c
  with Some ?c0 => let HB := fresh "HB" in pose proof
  (MachineStepsAndNumberGoals.Step.rw_cells_bound segs m A cs H) as HB;
  cbn [OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.cells_size
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.csize Nat.add] in HB; try lazymatch
  goal with | HI : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Mem.mem_inv segs m |- _
  => apply (MachineStepsAndNumberGoals.Step.mem_inv_store_cbytes segs m
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Mem.wa (A + Z.of_nat kn)) c') in HI; [ |
  exact I | apply (MachineStepsAndNumberGoals.Step.rw_cells_store_ok
  segs m A cs kn c0 _ H); [MachineStepsAndNumberGoals.Step.cells_cbv;
  reflexivity | reflexivity] ] end; change bs with
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.cbytes c'); let H' := fresh "CH" in
  pose proof (MachineStepsAndNumberGoals.Step.rw_cells_write segs m A
  cs kn c0 c' H ltac:(MachineStepsAndNumberGoals.Step.cells_cbv;
  reflexivity) ltac:(reflexivity) I) as H'; clear H; cbv beta iota zeta delta
  [OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.cell_upd
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.csize Nat.eqb Nat.sub] in H';
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true (A + Z.of_nat
  kn)%Z (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.cbytes c') ltac:(fun _ _ _ =>
  MachineStepsAndNumberGoals.Step.transport_chunks segs m (A + Z.of_nat
  kn)%Z (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.cbytes c');
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.footprint_after_store segs m (A +
  Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.cbytes c'))
  ltac:(MachineStepsAndNumberGoals.Step.transport_chunks segs m (A +
  Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.cbytes c');
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.footprint_after_store segs m (A +
  Z.of_nat kn)%Z (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.cbytes c')); let m'
  := fresh "m" in remember (write_to_mem m
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Mem.wa (A + Z.of_nat kn))
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Cells.cbytes c')) as m' eqn:Heqm; clear
  Heqm; clear HB; try clear m; try rename H' into H end end end.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::=
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.norm_lit_store_bytes; lazymatch goal
  with | |- OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Exec.evt ?segs _
  (MachineSteps_MStateAndPropExec.MState.MS _ _ _ _ _ (write_to_mem ?m
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Mem.wa (?A + Z.of_nat _)) _) _) => match
  goal with | H : MachineStepsAndNumberGoals.Step.rw_cells segs m A _
  |- _ => MachineStepsAndNumberGoals.Step.mem_after_store | _ => idtac
  end | _ => idtac end.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= first [
  MachineStepsAndNumberGoals.Step.solve_load_base |
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.solve_load_image ].
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv
  m ro ::= C8_1.Defaults_StepFast.step_core_set1 segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra ::=
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.atop_facts.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::=
  C8_1.Defaults_StepFast.zstep_set1.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require P2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Section CANSEC2.
Context {rc : runConstT}.
Lemma CB_prefix_bytes_at : forall m A n (bb : list byte) (p : list byte),
  rw_cells bsegs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at bsegs m A p.
Proof using . exact (P2.CB_prefix_bytes_at_g bsegs). Qed.

Lemma ashsafe_stdout : forall wpos l, 0x5f51a0 <= wpos -> 0 <= l -> ashsafe [(Symbols.AsanUbsan.s___stdout_FILE + 40,
  Symbols.AsanUbsan.s___stdout_FILE + 48); (wpos, wpos + l)].
Proof using . ltac2:(PinC.pin_clear [@wpos; @l]). intros wpos l H1 H2. unfold ashsafe; cbn [disjoint_from]. repeat
  split; lia. Qed.
Definition fwritex_zhw_AU := conj ashsafe_stdout
  (fun St get_so set_so => stdout_writefn_spec (St := St) get_so set_so).

Theorem fwritex_stdout_proof : fwritex_stdout_stmt.
Proof using .
  pose proof C8_2.F_fwritex_gen.fwritex_code_AU as [ZCA ZOK].
  exact (P2.fwritex_stdout_w bsegs 0x10000 0x5f7000 Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s___towrite
    Symbols.AsanUbsan.s___interceptor_trampoline_memcpy Symbols.AsanUbsan.s___stdio_close
      Symbols.AsanUbsan.s___stdio_seek
    Symbols.AsanUbsan.s___stdout_write Symbols.AsanUbsan.s___stdio_write Symbols.AsanUbsan.s___stdout_FILE got_ssp
      ssp_guard
    Symbols.AsanUbsan.s_ofl_lock Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p100
    Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address ZCA ZOK
    ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
    ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
    ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
    ltac:(split; apply Z.leb_le; reflexivity) eq_refl eq_refl eq_refl ltac:(split; apply Z.leb_le; reflexivity)
    ashenv ashsafe appW appW_cons appW_nil shclean_transport_app rclean_transport rclean_shclean rclean_lt
    C8_2.Stdio_kitI.memcpy_postv eq_refl (@BothW.MonadF.implAM_bind) (@BothW.MonadF.implAM_mono)
    (@BothW.MonadF.implAM_upd) (@BothW.MonadF.implAM_retb) (@BothW.MonadF.implAM_rdso)
    (@BothW.MonadF.implAM_updso) ashenv_transport ashsafe_cons_high ashsafe_cons_file ashsafe_nil
    C8_2.Stdio_kitI.memcpy_callw fwritex_zhw_AU).
Qed.
End CANSEC2.
End F_fwritex_stdout.
