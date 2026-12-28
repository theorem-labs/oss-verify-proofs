(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_apoison0.v (release lines 134-141,
   143-159, 161-177; 1 name not in the release; addresses written as Symbols names), F_memsetZ.v (release lines 18-24,
   26-45), F_pop_arg.v (release lines 23, 28-34, 36-47, 49-50, 80-81, 93-159; pop_arg_spec proved from the walk of
   pop_arg in zshared/P1.v and firstn4_le8 from its copy there; va_read8 and va_read4 removed; addresses written as
   Symbols names), F_syscalls.v (release lines 144-153, 155-163, 165-209, 215-218, 220-233, 235-290; 8 names not in the
   release; addresses written as Symbols names), FsKit.v (release lines 98-103, 105-106, 112-140, 142-147),
   AShadowChunks.v (release lines 17-21, 28-51), MonadF.v (release lines 23, 44-51, 53-63, 65-74, 76-85, 87-94, 103-109,
   113, 122-125, 130-132, 134-135, 190-192, 197-204, 233-235), MonadF2.v (release lines 19-20, 22-23, 25-30, 32-34,
   36-38, 47, 49-54, 59, 62, 64-69, 71-76, 78-82, 84-85, 87-88), Printf_outsA.v (release lines 25, 28-32, 34-35, 37-44,
   47-49, 51-73, 75-82, 84-100, 102-128, 130-132, 134-137), RtCells.v (release lines 21-28, 30-31; addresses written as
   Symbols names), AF_atexit.v (release lines 94-99), AF_atexit_proof.v (release lines 40-58), F_rip.v (release lines
   28-35, 207-221; 1 name not in the release; addresses written as Symbols names), F_tryinit.v (release lines 20-27,
   29-46; 1 name not in the release; addresses written as Symbols names), I_fwrite.v (release lines 45, 48-58, 73-94,
   97-103, 110, 131, 133-138, 140-154, 157-162, 174-185, 187-190, 192-207, 209-222, 224-239, 241-291; addresses written
   as Symbols names), I_memcpy.v (release lines 29-38, 45-47, 92-101, 103-110, 114-119, 361-385; 1 name not in the
   release; addresses written as Symbols names), I_memset.v (release lines 29-38, 45-46, 81-87, 89-96, 100-104, 250-267;
   1 name not in the release), I_read.v (release lines 31-45, 52, 98-105, 107-113, 117-122, 300-321; 1 name not in the
   release; addresses written as Symbols names), Stdio_kit.v (release lines 23-24, 137-138), F_stdio_write.v (release
   lines 20, 31, 47-57, 438-466; 2 names not in the release), F_stdio_flush.v (release lines 21-67), F_vfprintf.v
   (release lines 36, 44-61, 63-81, 84-85, 98), Printf_bridge.v (release lines 24-26, 28-43, 45-51, 53-60, 62-85,
   87-96), Stdio_kit2.v (release lines 17-21, 23-29), Stdio_kitI.v (release lines 20-27, 29-59, 62-70, 72-108, 110-118,
   120-146; addresses written as Symbols names), F_fwritex_gen.v (release lines 22, 26-32, 34-61, 64-74, 148-192, with
   new proofs at 34-61, 148-192: exact of the walk in zshared/P2.v; also the new lemma fwritex_code_A; removed:
   fwx_tail; addresses written as Symbols names), ADriver_iface.v (release lines 138-150, 152-164), AD_kit.v (release
   lines 24-25, 27-33, 35-49, 57-64, 67-71, 73-78, 80-88, 90-94, 96-104, 107-108, 114-124, 126-135, 149-153, 164-168,
   170-173, 180-199, 202-204, 206-214, 216-221; addresses written as Symbols names), AD_ctx.v (release lines 27-29, 33,
   40, 42-43, 45-82, 84-91, 93-99, 101-113, 115-121, 123-130, 132-143, 155-161, 163-164, 166-167, 177-197, 199-247,
   249-254, 257-263, 265-279, 281-286, 288-316, 318-328, 330-343, 346-366, 368-373, 375-398, 400-417, 419-433; addresses
   written as Symbols names), F_fwrite.v (release lines 106-210, with a new proof at 106-210: exact of the walk in
   zshared/P2.v; also the new lemma fwrite_code_A; removed: bv_eqb_refl', fwx_nofit0, land8_of_land40, zb_length'),
   F_fwritex_stderr.v (release lines 22-25, 27-160); the Require of F_module_dtor removed, as another of its Requires
   already loads it (the Import of F_module_dtor kept); in the 31 modules made from release files, these sentences that
   the release texts do not have: 107 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first
   run the hypothesis selection of ZArithSel (a Require of ZArithSel in all 31 modules); 67 Local redefinitions that set
   the tactic hooks is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store, mem_after_store_opt, step_core,
   transport_chunks, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with
   _default) in the Defaults_ modules of ck/C7_1.v; 13 other Local redefinitions, of acc_facts, lia, lia3, solve_load,
   tlia and zstep, each with the body that a release file gives that tactic (4 of them with names in the body written
   with a longer module path in front, for example solve_load_base as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base); 3 Open Scope
   lines, each a second copy of one that its module already has; Proof using lines on 177 lemmas, 172 of them followed
   by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section variables that its list does not
   name, but not one that the goal depends on, nor a section Let whose hypotheses all stay; in those modules, besides
   the Requires of ZArithSel, 179 Require, Import and Export sentences that the release texts do not have (71 Import
   sentences of modules of the merged ck/ files (for example Import C7_1.ABase C7_1.F_memset); 63 release sentences with
   some of their names only; 11 Requires of lib/Symbols.v; 3 Imports by full module path (for example Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 4 second copies, in the same module, of release sentences
   (for example Import ListNotations); 27 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_apoison)), in place of 26 of
   theirs; in the 31 modules made from release files, against the release texts, leaving out changes only of white space
   or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; Proof using lines;
   pin_clear steps; Local redefinitions of tactics; Section CANSEC, Context and End CANSEC lines; and Open Scope lines):
   39 new or changed proofs, in the modules F_apoison0, F_pop_arg, F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset,
   I_read, F_stdio_write, F_vfprintf, F_fwritex_gen, AD_ctx and F_fwrite; 22 new or changed lemma statements, in the
   modules F_apoison0, F_pop_arg, F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset, I_read, F_stdio_write, F_fwritex_gen
   and F_fwrite; 16 other new or changed sentences, in the modules F_apoison0, F_syscalls, F_rip, F_tryinit, I_memcpy,
   I_memset, I_read and F_stdio_write; besides the cited lines, the modules with cited lines copy word for word these
   lines of the same release files (each release line counted once): 317 lines of Require and Import sentences; 232
   lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 1 line of Let definitions; 31 lines of
   Unset sentences; 36 lines of Open Scope sentences; 265 lines of Ltac definitions, Ltac redefinitions and Tactic
   Notations; and 1 line of Arguments sentences; outside the cited lines, the modules with cited lines hold 34 release
   lines whose only change is white space (line breaks or indentation), and 2 whose only change, apart from white space,
   is that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 49 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's AsanW/F_module_dtor.v, Lib/Step.v,
   Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic bodies as before;
   30 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the definition of mteq and the laws of teq and mteq (the sections Teq and MTeq of
   the module MonadF2, but for the lemma implAM_teq) are removed here, with the Local Open Scope mspec_scope that only
   they needed; they are now in zshared/TreeEq.v, which the module loads and exports. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C7_1.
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

Module F_apoison0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto ABase.
Import C7_1.ABase C7_1.F_memset.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_apoison.
Import C7_1.F_apoison.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_apoison.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt PoisonQShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac poison_tail sp v MU WM DST RSH FR ST :=
  do 3 step; do 8 step; step;
  eapply evtF_mono;
  [ eapply memset_spec;
    [ rewrite !unsigned_lit by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by lia; Z.div_mod_to_equations; lia); exact DST
    | assumption
    | rewrite !unsigned_lit by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by lia; Z.div_mod_to_equations; lia); exact RSH ]
  | ];
  let ms' := fresh "ms'" in let PO := fresh "PO" in let MU2 := fresh "MU2" in let WM2 := fresh "WM2" in
  let MI2 := fresh "MI2" in let DST2 := fresh "DST2" in let FR' := fresh "FR'" in let ST' := fresh "ST'" in
  intros ms' PO; unfold memset_post in PO; unfold poison_post; destruct_exs PO;
  destruct PO as (-> & MU2 & WM2 & MI2 & DST2);
  rewrite !unsigned_lit in MU2, DST2 by (unfold shlen in *; rewrite ?Z.shiftr_div_pow2 in * by lia; Z.div_mod_to_equations; lia);
  rewrite ?unsigned_lit in DST2 by lia; rewrite ?(Z.mod_small v 256) in DST2 by lia; change (0 mod 256) with 0 in DST2;
  do 16 eexists; split; [reflexivity|];
  split; [eapply munch_trans; [exact MU|]; eapply munch_weaken; [| exact MU2]; let xq := fresh in let Hxq := fresh in intros xq Hxq; cbn in Hxq |- *; tauto |];
  split; [eapply wmono_trans; [exact WM| exact WM2] |]; split; [exact MI2|];
  split; [| exact DST2];
  pose proof (rw_cells_transport asegs _ _ _ _ _ FR MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia)) as FR';
  pose proof (stk_transport_disjoint asegs _ _ _ _ _ ST MU2 WM2 ltac:(cbn [disjoint_from]; lia)) as ST';
  eapply stk_release in FR'; [| exact ST' | lia]; cbn [cells_size csize Nat.add] in FR';
  match type of FR' with stk _ _ _ ?hi => replace hi with (bv_unsigned sp) in FR' by lia end; exact FR'.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN6__asan12PoisonShadowEmmh_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.PoisonQShared._ZN6__asan12PoisonShadowEmmh_items
  Symbols.Asan.s__ZN6__asanL17can_poison_memoryE Symbols.Asan.Sec.s_got_p60 Symbols.Asan.Sec.s_got_p68
  Symbols.Asan.Sec.s_got_p70 Symbols.Asan.Sec.s_got_p78 Symbols.Asan.Sec.s_got_p58 0x1f25d
  Symbols.Asan.Sec.s_rodata_p7637 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy Symbols.Asan.Sec.s_got_p80
  Symbols.Asan.Sec.s_got_p50 Symbols.Asan.Sec.s_got_p40 Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv
  Symbols.Asan.s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb 0x13a24 Symbols.Asan.Sec.s_rodata_pcfc3
  Symbols.Asan.Sec.s_got_pa0 Symbols.Asan.Sec.s_got_pa8 0x13139 Symbols.Asan.Sec.s_rodata_p7f02
  Symbols.Asan.Sec.s_rodata_p2122 Symbols.Asan.s__ZN11__sanitizer8RawWriteEPKc Symbols.Asan.s__ZN11__sanitizer3DieEv
  Symbols.Asan.s__ZN11__sanitizer5AbortEv).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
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
Definition poison_post_k (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (addr k v lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + k)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (shad addr) [CB (Z.to_nat k) (repeat (Z_to_bv 8 v) (Z.to_nat k))].
Lemma poison_shadow_spec_k : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size k v lo : Z) (junk : list byte),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv asegs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) -> shlen size = k ->
  rw_cells asegs m (shad addr) [CB (Z.to_nat k) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) k ->
  evtF asegs RNG (poison_post_k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr k v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.PoisonQShared.poison_shadow_spec_k asegs
    Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh Symbols.Asan.s__ZN6__asanL17can_poison_memoryE 0x1f25d
    Symbols.Asan.Sec.s_rodata_p7637 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy Symbols.Asan.Sec.s_got_p50
    Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv Symbols.Asan.s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb
    0x13a24 Symbols.Asan.Sec.s_rodata_pcfc3 0x13139 Symbols.Asan.Sec.s_rodata_p7f02 Symbols.Asan.Sec.s_rodata_p2122
    Symbols.Asan.s__ZN11__sanitizer8RawWriteEPKc Symbols.Asan.s__ZN11__sanitizer3DieEv
    Symbols.Asan.s__ZN11__sanitizer5AbortEv Symbols.Asan.s_memcpy Symbols.Asan.s_memset
    Symbols.Asan.s__ZN14__interception11real_memcpyE Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE
    Symbols.Asan.s___asan_shadow_memory_dynamic_address Symbols.Asan.s__ZN6__asan11kHighMemEndE
    Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE (proj1 _ZN6__asan12PoisonShadowEmmh_code_A) (proj2
    _ZN6__asan12PoisonShadowEmmh_code_A)) as LT.
  link_fill LT.
Qed.
Lemma poison_shadow_spec0_k : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size k v lo : Z) (junk : list byte),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv asegs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 <= size -> ablk (addr - 8) (addr + size) -> addr + size < 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) -> shlen size = k ->
  rw_cells asegs m (shad addr) [CB (Z.to_nat k) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) k ->
  evtF asegs RNG (poison_post_k ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr k v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.PoisonQShared.poison_shadow_spec0_k asegs
    Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh Symbols.Asan.s__ZN6__asanL17can_poison_memoryE 0x1f25d
    Symbols.Asan.Sec.s_rodata_p7637 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy Symbols.Asan.Sec.s_got_p50
    Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv Symbols.Asan.s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb
    0x13a24 Symbols.Asan.Sec.s_rodata_pcfc3 0x13139 Symbols.Asan.Sec.s_rodata_p7f02 Symbols.Asan.Sec.s_rodata_p2122
    Symbols.Asan.s__ZN11__sanitizer8RawWriteEPKc Symbols.Asan.s__ZN11__sanitizer3DieEv
    Symbols.Asan.s__ZN11__sanitizer5AbortEv Symbols.Asan.s_memcpy Symbols.Asan.s_memset
    Symbols.Asan.s__ZN14__interception11real_memcpyE Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE
    Symbols.Asan.s___asan_shadow_memory_dynamic_address Symbols.Asan.s__ZN6__asan11kHighMemEndE
    Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE (proj1 _ZN6__asan12PoisonShadowEmmh_code_A) (proj2
    _ZN6__asan12PoisonShadowEmmh_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_apoison0.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Module F_memsetZ.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
Import C7_1.F_memset.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(dst, dst + len)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 c) (Z.to_nat len))].
Lemma memset_specZ : forall RNG (dst c len : Z) (junk : list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 c -> a2 = Z_to_bv 64 len ->
  0 <= dst -> 0 <= len -> dst + len < 2^64 -> 0 <= c < 256 ->
  rw_cells asegs m dst [CB (Z.to_nat len) junk] ->
  mem_inv asegs m ->
  rng RNG dst len ->
  evtF asegs RNG (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x92ebc) fc None m (seg_rom asegs)).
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AsanStatementsAndOutput.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt P1.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AsanS pop_arg_c __extenddftf2_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_Asan.
Module F_pop_arg.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SoftFloat.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFW1_lemmas.
Import C7_1.F_extenddftf2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Import AsanStatementsAndOutput.F_pop_arg.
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
             Ft (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (AP, AP + 8); (ARG, ARG + 16)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' (bv_unsigned sp - 16) (bv_unsigned sp)
    /\ rw_cells asegs m' AP [C8 (Z_to_bv 64 (VA + 8 * (i + 1)))]
    /\ rw_cells asegs m' ARG [C8 (pop_arg_lo ty slot); C8 (pop_arg_hi ty slot y)]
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
    0x23cc8, which no symbol names), and the callee __extenddftf2's contract from its member here. *)
Lemma lk_pa_img : (AsanS.img_hi asegs - AsanS.img_lo asegs =? 0x5e7000)%Z = true.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma lk_pa_za : AsanS.s_pop_arg Rec_Asan.rec = Symbols.Asan.s_pop_arg%Z.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma lk_pa_code : CodeAt.code_ok asegs (AsanS.s_pop_arg Rec_Asan.rec)
  (P1.PopArg.pop_arg_items (Symbols.Asan.Sec.s_rodata + 0x139e8) (AsanS.s___extenddftf2 Rec_Asan.rec)).
Proof using . ltac2:(PinC.pin_clear []). apply CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma lk_pa_ext : __extenddftf2_c.extenddftf2.extenddftf2_c asegs Rec_Asan.rec.
Proof using . ltac2:(PinC.pin_clear []). intros RNG. exact (extenddftf2_spec RNG). Qed.
Lemma pop_arg_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte)
    (VA : Z) (slots : list word) (i ty : Z) (slot x y : word),
  rw_cells asegs m (bv_unsigned a2) [C8 (Z_to_bv 64 (VA + 8 * i))] ->
  va_area m VA slots -> nth_error slots (Z.to_nat i) = Some slot -> (0 <= i)%Z ->
  rw_cells asegs m (bv_unsigned a0) [C8 x; C8 y] ->
  stk asegs m (bv_unsigned sp - 16) (bv_unsigned sp) ->
  mem_inv asegs m ->
  a1 = Z_to_bv 64 ty -> (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = T_DBL) ->
  (16 <= bv_unsigned sp)%Z ->
  (bv_unsigned sp <= bv_unsigned a2)%Z -> (bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a2 + 8 <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= bv_unsigned a2)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned sp - 16 \/ bv_unsigned sp <= VA)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned a2 \/ bv_unsigned a2 + 8 <= VA)%Z ->
  (VA + 8 * Z.of_nat (length slots) <= bv_unsigned a0 \/ bv_unsigned a0 + 16 <= VA)%Z ->
  rng_aimg RNG -> rng RNG (bv_unsigned sp - 16) 16 -> rng RNG (bv_unsigned a2) 8 -> rng RNG (bv_unsigned a0) 16 ->
  rng RNG VA (8 * Z.of_nat (length slots)) ->
  evtF asegs RNG (pop_arg_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (bv_unsigned a0) (bv_unsigned a2) VA slots i ty slot y m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s_pop_arg) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (P1.PopArg.pop_arg_c_w asegs Rec_Asan.rec (Symbols.Asan.Sec.s_rodata + 0x139e8) lk_pa_code
    ltac:(rewrite (proj1 (Z.eqb_eq _ _) lk_pa_img); lia) ltac:(rewrite lk_pa_za; lia) ltac:(vm_compute; repeat split)
    ltac:(rewrite (proj1 (Z.eqb_eq _ _) lk_pa_img); lia) lk_pa_ext) as H.
  unfold pop_arg_c.pop_arg.pop_arg_c in H. rewrite (proj1 (Z.eqb_eq _ _) lk_pa_img) in H. exact H.
Qed.
End CANSEC2.
End F_pop_arg.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Namei.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SysPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_syscalls.
Module F_syscalls.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt SysPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Export AsanW.KitCore.F_syscalls.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma __syscall_ret_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs
  Symbols.Asan.s___syscall_ret (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.__syscall_ret_items
  Symbols.Asan.s____errno_location).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma read_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs Symbols.Asan.s_read
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.read_items Symbols.Asan.s___syscall_cp
  Symbols.Asan.s___syscall_ret).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma close_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs Symbols.Asan.s_close
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.close_items Symbols.Asan.s___aio_close
  Symbols.Asan.s___syscall_cp Symbols.Asan.s___syscall_ret).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma open_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs Symbols.Asan.s_open
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.open_items 0x9a410 Symbols.Asan.s___syscall_cp
  Symbols.Asan.s___syscall_ret Symbols.Asan.s___stack_chk_fail_local).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma syscall_cp_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs
  Symbols.Asan.s___syscall_cp (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.syscall_cp_items
  Symbols.Asan.s___syscall_cp_c).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma sccp_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs Symbols.Asan.s___syscall_cp_c
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.sccp_items.
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma errno_location_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs
  Symbols.Asan.s____errno_location OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.errno_location_items.
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma aio_close_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs
  Symbols.Asan.s___aio_close OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.aio_close_items.
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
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
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (errno_addr tp) [C4 (close_errno a errv)].
Lemma close_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd : Z) (errv : word) (lo : Z),
  stk asegs m lo (bv_unsigned sp) ->
  rw_cells asegs m (errno_addr tp) [C4 errv] ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 fd -> (3 <= fd < 2^32)%Z ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (errno_addr tp) 4 ->
  implA asegs RNG (enode (NClose fd) dec_close)
       (epostF (close_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.Asan.s_close) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.close_spec asegs 0x10000 0x5f7000
    Symbols.Asan.s___syscall_ret
    Symbols.Asan.s_read Symbols.Asan.s_close Symbols.Asan.s_open Symbols.Asan.s___syscall_cp
      Symbols.Asan.s___syscall_cp_c Symbols.Asan.s____errno_location Symbols.Asan.s___aio_close
      Symbols.Asan.s___stack_chk_fail_local 0x9a410 Symbols.Asan.s___stack_chk_guard (proj1 __syscall_ret_code_A) (proj2
    __syscall_ret_code_A) (proj1 read_code_A) (proj2 read_code_A) (proj1 close_code_A) (proj2 close_code_A) (proj1
    open_code_A) (proj2 open_code_A) (proj1 syscall_cp_code_A) (proj2 syscall_cp_code_A) (proj1 sccp_code_A) (proj2
    sccp_code_A) (proj1 errno_location_code_A) (proj2 errno_location_code_A) (proj1 aio_close_code_A) (proj2
    aio_close_code_A)) as LT.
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
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (errno_addr tp) [C4 (open_errno a errv)]
    /\ bytes_at asegs m' P (path ++ [Z_to_bv 8 0])
    /\ rw_cells asegs m' got_ssp [C8 (Z_to_bv 64 ssp_guard)]
    /\ rw_cells asegs m' ssp_guard [C8 canary]
    /\ match a with SVal fd => (3 <= fd <= 4096)%Z | SErr e => (1 <= e <= 4095)%Z end.
Lemma open_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (path : list byte) (errv canary : word) (lo : Z),
  stk asegs m lo (bv_unsigned sp) ->
  bytes_at asegs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) ->
  rw_cells asegs m (errno_addr tp) [C4 errv] ->
  rw_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] ->
  rw_cells asegs m ssp_guard [C8 canary] ->
  mem_inv asegs m ->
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
  implA asegs RNG (enode (NOpen path) dec_open)
       (epostF (open_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) path errv canary lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.Asan.s_open) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.open_spec asegs 0x10000 0x5f7000
    Symbols.Asan.s___syscall_ret
    Symbols.Asan.s_read Symbols.Asan.s_close Symbols.Asan.s_open Symbols.Asan.s___syscall_cp
      Symbols.Asan.s___syscall_cp_c Symbols.Asan.s____errno_location Symbols.Asan.s___aio_close
      Symbols.Asan.s___stack_chk_fail_local 0x9a410 Symbols.Asan.s___stack_chk_guard (proj1 __syscall_ret_code_A) (proj2
    __syscall_ret_code_A) (proj1 read_code_A) (proj2 read_code_A) (proj1 close_code_A) (proj2 close_code_A) (proj1
    open_code_A) (proj2 open_code_A) (proj1 syscall_cp_code_A) (proj2 syscall_cp_code_A) (proj1 sccp_code_A) (proj2
    sccp_code_A) (proj1 errno_location_code_A) (proj2 errno_location_code_A) (proj1 aio_close_code_A) (proj2
    aio_close_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require ABytes.
Module FsKit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg ABytes.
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
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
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
  exists bs, rw_cells asegs m A [CB (Z.to_nat n) bs].
Lemma dc_at_any2 : forall m m' A n,
  dc_at m A n -> wmono asegs m m' -> (0 <= A /\ A + n <= 0x10000 \/ 0x5f7000 <= A) -> dc_at m' A n.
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
  dc_at m A n -> wmono asegs m m' -> 0x5f7000 <= A -> dc_at m' A n.
Proof using . ltac2:(PinC.pin_clear []). intros m m' A n D W H. eapply dc_at_any2; [exact D | exact W | right; exact H].
  Qed.
Lemma seg_rom_high : forall a : word, 0x5f7000 <= bv_unsigned a -> seg_rom asegs a = None.
Proof using . ltac2:(PinC.pin_clear []). intros a Ha. unfold seg_rom. rewrite ref_memory_read_none; [reflexivity| cbn;
  lia| lia]. Qed.
Lemma mrd_high : forall m a, 0x5f7000 <= a < 2^64 -> mrd asegs m (wa a) = m (wa a).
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
Import C7_2.FsKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma wr_at_sub' : forall m a n a' n', wr_at asegs m a n -> 0 <= a -> a <= a' -> a' + n' <= a + n -> wr_at asegs m a' n'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m a n a' n' (W1 & W2 & W3) H0 H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.
Lemma chunks_ablock_shadow : forall m A n,
  0 < n -> A mod 8 = 0 -> 0 <= A -> A + n <= 2^47 ->
  rw_cells asegs m (shad A) [CB (Z.to_nat (n / 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (n / 8)))] ->
  (n mod 8 <> 0 -> rw_cells asegs m (shad A + n / 8) [C1 (Z_to_bv 8 (n mod 8))]) ->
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
    rewrite <- mrd_high by lia. pose proof (rw_cells_read asegs m _ _ 0%nat (C1 (Z_to_bv 8 (n mod 8))) (LAST NE) eq_refl) as R.
    cbn [csize cbytes] in R. rewrite Z.add_0_r in R.
    rewrite ov_rdn in R. cbn [rdn] in R.
    destruct (mrd asegs m (wa (shad A + n / 8))) as [b|] eqn:E; [| unfold mrd in E; rewrite E in R; discriminate].
    unfold mrd in E. rewrite E in R. injection R as ->. rewrite <- D6. reflexivity.
Qed.
End CANSEC1.
End AShadowChunks.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require MonadF.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Export AsanW.KitCore.MonadF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import MonadF.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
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
  implA asegs RNG t Q ms -> implS asegs RNG t Q ms.
Proof using . ltac2:(PinC.pin_clear []).
  intros R RNG t; revert RNG. induction t as [r|n k IH]; intros RNG Q ms H; cbn in *; [exact H|].
  eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp RNG' HF. apply IH. apply Hk. exact (fstepS_fstepA _ _ _ _ HF).
Qed.
Section ImplAM.
  Context {St : Type}.
  Local Notation M := (Monad.M St).
  Local Open Scope mspec_scope.
  Lemma implAM_fold : forall {A} RNG (c : M A) s Q ms, implS asegs RNG (c s) (epostF (postF RNG Q)) ms -> implAM RNG c s Q ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. exact H. Qed.
  Lemma implAM_unfold : forall {A} RNG (c : M A) s Q ms, implAM RNG c s Q ms -> implS asegs RNG (c s) (epostF (postF RNG Q)) ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. exact H. Qed.
  Lemma implAM_retF : forall {A} RNG (Q : A -> St -> machine_state -> Prop) (p : A * St) ms,
    evtF asegs RNG (Q (fst p) (snd p)) ms -> implS asegs RNG (Ret (Ok p)) (epostF (postF RNG Q)) ms.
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
    implAM RNG c s Q ms -> (forall a s' ms', Q a s' ms' -> evtF asegs RNG (Q' a s') ms') -> implAM RNG c s Q' ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros. eapply implAM_post_evt; eauto. Qed.
End ImplAM.
End CANSEC1.
Arguments implAM {St A} RNG c s Q ms.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto MonadF.
Import C7_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto MonadF.
Import C7_2.MonadF C7_2.MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require RtCells.
Module RtCells.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import RtCells.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::=
  C7_1.Defaults_Step.is_concrete_map_default R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::=
  C7_1.Defaults_Step.map_cbv_get_default.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::=
  C7_1.Defaults_Step.map_cbv_set_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  C7_1.Defaults_Step.mem_after_store_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::=
  C7_1.Defaults_Step.mem_after_store_opt_default.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::=
  MachineStepsAndNumberGoals.Step.solve_load_base.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv
  m ro ::= C7_1.Defaults_Step.step_core_default segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= C7_1.Defaults_Step.transport_chunks_default segs m a bs.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::=
  MachineStepsAndNumberGoals.Step.step;
  MachineStepsAndNumberGoals.ZBridge.zsimp.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Notation rt_got m :=
  (rw_cells asegs m Symbols.Asan.Sec.s_got_p50 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE);
    C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.Asan.s___asan_shadow_memory_dynamic_address);
                              C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                                Symbols.Asan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                                Symbols.Asan.s__ZN6__asan11kHighMemEndE)]).
Notation rt_got_ric m := (rw_cells asegs m 0x9a2f0 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan21replace_intrin_cachedE)]).
Notation rt_shbase m := (rw_cells asegs m Symbols.Asan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64
  0x7fff8000)]).
Notation rt_inited m := (rw_cells asegs m Symbols.Asan.s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8
  1)]).
Notation rt_layout m := (rw_cells asegs m Symbols.Asan.s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8
  (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Notation rt_real_mem m := (rw_cells asegs m Symbols.Asan.s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64
  Symbols.Asan.s_memcpy); C8 (Z_to_bv 64 Symbols.Asan.s_memset)]).
Notation rt_real_read m := (rw_cells asegs m Symbols.Asan.s__ZN14__interception9real_readE [C8 (Z_to_bv 64
  Symbols.Asan.s_read)]).
Notation rt_real_printf m := (rw_cells asegs m Symbols.Asan.s__ZN14__interception12real_vprintfE [C8 (Z_to_bv 64
  Symbols.Asan.s_vprintf); C8 (Z_to_bv 64 Symbols.Asan.s_vfprintf)]).
End RtCells.
From LinuxProcessSemantics.LinuxProcessSem Require StackLayout.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Bytes RegsEquiv.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AF_atexit.
Module AF_atexit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes ITree Nodes Decode SysStep RegsEquiv InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AF_atexit.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Local Ltac tr AG HP H := eapply rw_cells_magree; [exact AG| exact H| intros a Ha; apply HP; cbn in Ha; lia].
Lemma atx_cells1w_agree : forall (P : Z -> Prop) m m', magree asegs P m m' -> (forall a, atx_addrA a -> P a) -> atx_cells1w m -> atx_cells1w m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP (H & F1 & A1). split; [exact (atx_cells1_agree P m m' AG HP H)|].
  unfold atx_addrA, AATX, AATX_N in *. split; [tr AG HP F1| tr AG HP A1].
Qed.
Lemma atx_cells1w_1 : forall m, atx_cells1w m -> atx_cells1 m.  Proof using . ltac2:(PinC.pin_clear []). intros m [H _];
  exact H. Qed.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StrwF SysStepF StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AF_atexit.
Import C7_2.AF_atexit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac sort_lits :=
  repeat (match goal with H : rw_cells asegs _ (Zpos ?p) _ |- _ =>
            tryif (match goal with H' : rw_cells asegs _ (Zpos ?p') _ |- _ =>
                     lazymatch eval vm_compute in (Z.ltb (Zpos p') (Zpos p)) with true => idtac | false => fail end end)
            then fail
            else (move H at bottom; lazymatch type of H with ?T => change T with (sf_hide T) in H end)
          end); sf_unhide.
Ltac hstep := sort_lits; zstep; fix_lit_store.
Ltac astep := hstep; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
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
  pose proof (wmono_refl asegs m) as WM.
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
End CANSEC1.
End AF_atexit_proof.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_m2s
  AsanMemoryFunctionsAndOutput.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require RipPShared.
Module F_rip.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_m2s.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.F_m2s
  AsanMemoryFunctionsAndOutput.F_mem_is_zero.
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
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac acc_enrich ::= rewrite ?shad_div in *; unfold ASHOFF, KLOW, KHIGH, KEND in *; rewrite ?Z.shiftr_div_pow2 in * by lia.
Section CANSEC1.
Context {rc : runConstT}.
Lemma __asan_region_is_poisoned_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs
  Symbols.Asan.s___asan_region_is_poisoned
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.RipPShared.__asan_region_is_poisoned_items
    Symbols.Asan.Sec.s_got_p60 Symbols.Asan.Sec.s_got_p68 Symbols.Asan.Sec.s_got_p70
  Symbols.Asan.Sec.s_got_p78 Symbols.Asan.Sec.s_text_p224e4 Symbols.Asan.s__ZN11__sanitizer11mem_is_zeroEPKcm
    Symbols.Asan.Sec.s_got_p58 0x1f25d Symbols.Asan.Sec.s_rodata_pfefe
    Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy (Symbols.Asan.Sec.s_rodata + 0x507e)%Z).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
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
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).
Lemma rip_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 80)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_layout m ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) ->
  (bv_unsigned a1 <= 2^40)%Z ->
  rng_aimg RNG ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (shad (bv_unsigned a0)) (shad (bv_unsigned a0 + bv_unsigned a1 - 1) + 1 - shad (bv_unsigned a0)) ->
  evtF asegs RNG (rip_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s___asan_region_is_poisoned) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.RipPShared.rip_spec asegs 0x10000 0x5f7000
    Symbols.Asan.s___asan_region_is_poisoned
    Symbols.Asan.Sec.s_text_p224e4 Symbols.Asan.s__ZN11__sanitizer11mem_is_zeroEPKcm 0x1f25d
      Symbols.Asan.Sec.s_rodata_pfefe Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy (Symbols.Asan.Sec.s_rodata
      + 0x507e)%Z Symbols.Asan.Sec.s_got_p50 Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE
      Symbols.Asan.s___asan_shadow_memory_dynamic_address Symbols.Asan.s__ZN6__asan11kHighMemEndE
    Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE Symbols.Asan.Sec.s_rodata_pf62b (Symbols.Asan.Sec.s_rodata +
      0x6c5a)%Z (Symbols.Asan.Sec.s_rodata + 0x31e6)%Z
    (Symbols.Asan.Sec.s_rodata + 0x811e)%Z (proj1 __asan_region_is_poisoned_code_A) (proj2
    __asan_region_is_poisoned_code_A)) as LT.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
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
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN6__asan18TryAsanInitFromRtlEv_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN6__asan18TryAsanInitFromRtlEv
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.TriPShared._ZN6__asan18TryAsanInitFromRtlEv_items
  Symbols.Asan.s__ZN6__asanL11asan_initedE Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv).
Proof using . ltac2:(PinC.pin_clear []). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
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
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rt_inited m'.
Lemma tryinit_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z -> (KHIGH <= lo)%Z ->
  rt_inited m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (tryinit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN6__asan18TryAsanInitFromRtlEv) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.TriPShared.tryinit_spec asegs 0x10000 0x5f7000
    Symbols.Asan.s__ZN6__asan18TryAsanInitFromRtlEv
    Symbols.Asan.s__ZN6__asanL11asan_initedE Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv (proj1
      _ZN6__asan18TryAsanInitFromRtlEv_code_A) (proj2 _ZN6__asan18TryAsanInitFromRtlEv_code_A)) as
    LT.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
Import C7_2.F_rip C7_2.F_tryinit.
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
Notation rt_real_fwrite m := (rw_cells asegs m Symbols.Asan.s__ZN14__interception11real_fwriteE [C8 (Z_to_bv 64
  Symbols.Asan.s_fwrite)]).
Section CANSEC1.
Context {rc : runConstT}.
Definition fwrite_i_mid (ra sp gp tp s0 s1 a0 a1 a2 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 x14 x15 x16 x17 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 0x44660) (Z_to_bv 64 (bv_unsigned sp - 2128)) gp tp t0 t1 t2
                  sp a1 a0 a1 a2 a3 x14 x15 x16 x17
                  a0 a3 a2 (Z_to_bv 64 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.Asan.s_fwrite) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2144, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp - 2128) /\ stk asegs m' (bv_unsigned sp - 2128) (bv_unsigned sp - 56)
    /\ rw_cells asegs m' (bv_unsigned sp - 56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ rt_inited m'.
Section FWRITE_PRE.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2144)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis INI : rt_inited m.
  Hypothesis RFW : rt_real_fwrite m.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Lemma fwrite_i_pre :
    evtF asegs RNG (fwrite_i_mid ra sp gp tp s0 s1 a0 a1 a2 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.Asan.s____interceptor_fwrite) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    lo MI ST LO KLO INI RFW RI RSTK. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1;
    @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m;
    @lo; @MI; @ST; @LO; @KLO; @INI; @RFW; @RI; @RSTK; @STM; @R1; @FR; @GOT; @SHB; @LAY; @UNP; @WR1]).
    pose proof (munch_refl [(bv_unsigned sp + -2144, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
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
             F (ret_pc rav) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2208, bv_unsigned sp - 2128)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).
Section FWRITE_POST.
  Variables (RNG : footprint)
            (x1 sp gp tp t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 p x19 x20 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (rav s0v s1v s2v s3v s4v s5v : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo res size N : Z) (RLO RHI : Z).
  Notation P := (bv_unsigned p).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp - 2128).
  Hypothesis STM : stk asegs m (bv_unsigned sp - 2128) (bv_unsigned sp - 56).
  Hypothesis FR : rw_cells asegs m (bv_unsigned sp - 56) [C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav].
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
  Hypothesis WR1 : wr_at asegs m (shad RLO) (shad RHI - shad RLO).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RSH1 : rng RNG (shad RLO) (shad RHI - shad RLO).
  Notation POST := (fwrite_i_post_post sp gp tp s6 s7 s8 s9 s10 s11 F fc rav s0v s1v s2v s3v s4v s5v res lo m).
  Definition INV (mc : word -> option byte) : Prop :=
    rw_cells asegs mc (bv_unsigned sp + -56) [C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav]
    /\ stk asegs mc lo (bv_unsigned sp + -2128) /\ stk asegs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -56)
    /\ munch [(bv_unsigned sp + -2208, bv_unsigned sp + -2128)]%Z m mc /\ wmono asegs m mc /\ mem_inv asegs mc
    /\ rt_got mc /\ rt_shbase mc /\ rt_layout mc
    /\ unpoisoned mc P (P + N) /\ wr_at asegs mc (shad RLO) (shad RHI - shad RLO).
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
    rw_cells asegs mc (bv_unsigned sp + -56) [C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
    stk asegs mc lo (bv_unsigned sp + -2128) -> stk asegs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -56) ->
    munch [(bv_unsigned sp + -2208, bv_unsigned sp + -2128)]%Z m mc -> wmono asegs m mc -> mem_inv asegs mc ->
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
        F (Z_to_bv 64 pc) fc None mc (seg_rom asegs)) (only parsing).
  Lemma LX : forall mc x1' x5 x6 x7 x9' x11 x12 x13 x14 x15 x16 x17 x20' x21' x28 x29 x30 x31, INV mc ->
    evtF asegs RNG POST
      (MS (mkR x1' (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9' (Z_to_bv 64 res) x11 x12 x13 x14 x15 x16 x17
               p x19 x20' x21' s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 0x446c4) fc None mc (seg_rom asegs)).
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
    evtF asegs RNG POST (FWR 0x44788 (Z_to_bv 64 res) (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (P + N + -1) 3)) (Z_to_bv 64 0) x14 x15 mc).
  Proof using RNG x1 sp gp tp t0 t1 t2 a6 a7 p x19 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 rav s0v s1v s2v s3v s4v s5v F fc m lo
    res size N RLO RHI ST LO KLO HN RES APP R1 RSTK RSH1. ltac2:(PinC.pin_clear [@RNG; @x1; @sp; @gp; @tp; @t0; @t1;
    @t2; @a6; @a7; @p; @x19; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @rav; @s0v; @s1v; @s2v; @s3v; @s4v;
    @s5v; @F; @fc; @m; @lo; @res; @size; @N; @RLO; @RHI; @ST; @LO; @KLO; @HN; @RES; @APP; @R1; @RSTK; @RSH1; @MI; @STM;
    @FR; @GOT; @SHB; @LAY; @UNP; @WR1]).
    intros mc k c x14 x15 IV N1 Hk Hc. prep IV.
    revert c x14 Hk Hc. induction k as [|k IH]; intros c x14 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (P + N - 1) = 2147450880 + Z.shiftr (P + N + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd asegs mc P (P + N) c UNP1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K1; zify_cond K1.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply LX; eassumption.
  Qed.
  Lemma LE : forall mc x14 x15, INV mc -> (1 <= N <= 64)%Z ->
    evtF asegs RNG POST (FWR 0x4476c (Z_to_bv 64 res) (Z_to_bv 64 (2147450880 + Z.shiftr P 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (P + N + -1) 3))
                             (Z_to_bv 64 (P + N + -1)) x14 x15 mc).
  Proof using RNG x1 sp gp tp t0 t1 t2 a6 a7 p x19 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 rav s0v s1v s2v s3v s4v s5v F fc m lo
    res size N RLO RHI ST LO KLO HN RES APP R1 RSTK RSH1. ltac2:(PinC.pin_clear [@RNG; @x1; @sp; @gp; @tp; @t0; @t1;
    @t2; @a6; @a7; @p; @x19; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @rav; @s0v; @s1v; @s2v; @s3v; @s4v;
    @s5v; @F; @fc; @m; @lo; @res; @size; @N; @RLO; @RHI; @ST; @LO; @KLO; @HN; @RES; @APP; @R1; @RSTK; @RSH1; @MI; @STM;
    @FR; @GOT; @SHB; @LAY; @UNP; @WR1]).
    intros mc x14 x15 IV N1. prep IV.
    destruct (unpoisoned_check_rd asegs mc P (P + N) (P + N + -1) 1 UNP1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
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
    evtF asegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp t0 t1 t2 sp x9 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7
               p x19 x20 (Z_to_bv 64 1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x44660) fc None m (seg_rom asegs)).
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
      destruct (shadow_probe8 asegs m RLO RHI P WR11 ltac:(apply no_image_asan; pose proof BND_ok as B9; unfold BND in B9; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w1 P1].
      destruct (shadow_probe8 asegs m RLO RHI (P + N + -1) WR11 ltac:(apply no_image_asan; pose proof BND_ok as B9; unfold BND in B9; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      do 4 zstep. if_cases K5; zify_cond K5.
      + eapply LE; eassumption.
      + eapply LX; eassumption.
  Qed.
End FWRITE_POST.
End CANSEC1.
End I_fwrite.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SymZb ImcPShared.
Module I_memcpy.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require ShadowTac.
Import ShadowTac AsanMemoryFunctionsAndOutput.F_memcpy.
Import C7_2.F_rip.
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
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma __interceptor_memcpy_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs
  Symbols.Asan.s____interceptor_memcpy
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.ImcPShared.__interceptor_memcpy_items 0x9a2f0
  Symbols.Asan.Sec.s_got_p60 Symbols.Asan.s__ZN14__interception11real_memcpyE Symbols.Asan.s__ZN6__asan10AsanInitedEv
  Symbols.Asan.s___sanitizer_internal_memcpy Symbols.Asan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv
  Symbols.Asan.Sec.s_got_p50 Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  Symbols.Asan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  Symbols.Asan.Sec.s_rodata_p4782 Symbols.Asan.s__ZN6__asan23IsInterceptorSuppressedEPKc
  Symbols.Asan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  Symbols.Asan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE
  Symbols.Asan.s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
  Symbols.Asan.s___asan_region_is_poisoned 0x103d0 Symbols.Asan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @SRC; @DST; @SEP; @SEPS; @SEPD; @R1; @R2; @LO; @KLO;
  @NSZ]). apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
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
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2240, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at asegs m' (bv_unsigned a1) src.
Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (src junk : list byte) (RLO1 RHI1 RLO2 RHI2 : Z).
  Notation D := (bv_unsigned a0).
  Notation S := (bv_unsigned a1).
  Notation n := (bv_unsigned a2).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2240)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis RIC : rt_got_ric m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis REAL : rt_real_mem m.
  Hypothesis SRC : bytes_at asegs m S src.
  Hypothesis LEN : length src = Z.to_nat n.
  Hypothesis DST : rw_cells asegs m D [CB (Z.to_nat n) junk].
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
  Hypothesis WR1 : wr_at asegs m (shad RLO1) (shad RHI1 - shad RLO1).
  Hypothesis WR2 : wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2).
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
  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2240 /\ 17594333495296 <= lo /\ 0 <= n < 2^64 /\ 0 <= S /\ S + n + 8 <= 2^47 /\ 0 <= D /\ D + n + 8 <= 2^47
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + n + -1) 3 < 2^44 /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO1 /\ shad RLO1 <= shad S /\ shad (S + n - 1) + 1 <= shad RHI1 /\ shad RHI1 <= 17594333495296
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296)%Z.
  Lemma BL_ok : BL. Proof using sp a0 a1 a2 m lo src RLO1 RHI1 RLO2 RHI2 ST LO KLO LEN APPS APPD NSZ R1 R2.
    ltac2:(PinC.pin_clear [@sp; @a0; @a1; @a2; @m; @lo; @src; @RLO1; @RHI1; @RLO2; @RHI2; @ST; @LO; @KLO; @LEN; @APPS;
    @APPD; @NSZ; @R1; @R2; @F; @RNG; @RSTK; @SRC; @DST; @SEP; @SEPS; @SEPD]). pose proof BND_ok as B. unfold BND, KHIGH,
    KEND in B. unfold BL. lia. Qed.
  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & RIC1 & SHB1 & INI1 & LAY1 & REAL1 & US1 & UD1 & WR11 & WR21).
  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let B := fresh "BL" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2240) 2240) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in SRC; change (?P) with (sf_hide P) in DST;
    change (?P) with (sf_hide P) in SEP; change (?P) with (sf_hide P) in SEPS; change (?P) with (sf_hide P) in SEPD;
    change (?P) with (sf_hide P) in R1; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.
End Proofs.
Lemma memcpy_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (src junk : list byte) (RLO1 RHI1 RLO2 RHI2 : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2240)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
  bytes_at asegs m (bv_unsigned a1) src -> length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells asegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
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
  wr_at asegs m (shad RLO1) (shad RHI1 - shad RLO1) -> wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned a1) (bv_unsigned a2) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (memcpy_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s____interceptor_memcpy) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @SRC; @DST; @SEP; @SEPS; @SEPD; @R1; @R2; @LO; @KLO;
  @NSZ]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.ImcPShared.memcpy_i_spec asegs 0x10000 0x5f7000
    Symbols.Asan.s____interceptor_memcpy
    0x9a2f0 Symbols.Asan.s__ZN14__interception11real_memcpyE Symbols.Asan.s__ZN6__asan10AsanInitedEv
      Symbols.Asan.s___sanitizer_internal_memcpy Symbols.Asan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv
      Symbols.Asan.Sec.s_got_p50 Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
      Symbols.Asan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
      Symbols.Asan.Sec.s_rodata_p4782 Symbols.Asan.s__ZN6__asan23IsInterceptorSuppressedEPKc
      Symbols.Asan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
      Symbols.Asan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE
      Symbols.Asan.s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
      Symbols.Asan.s___asan_region_is_poisoned
    0x103d0 Symbols.Asan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb Symbols.Asan.s_memcpy Symbols.Asan.s_memset
      Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE Symbols.Asan.s___asan_shadow_memory_dynamic_address
      Symbols.Asan.s__ZN6__asanL11asan_initedE Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE
      Symbols.Asan.Sec.s_text_p224e4 Symbols.Asan.s__ZN11__sanitizer11mem_is_zeroEPKcm 0x1f25d
      Symbols.Asan.Sec.s_rodata_pfefe Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
      Symbols.Asan.Sec.s_rodata_pf62b
    (Symbols.Asan.Sec.s_rodata + 0x507e)%Z (Symbols.Asan.Sec.s_rodata + 0x6c5a)%Z (Symbols.Asan.Sec.s_rodata + 0x31e6)%Z
    (Symbols.Asan.Sec.s_rodata + 0x811e)%Z (proj1 __interceptor_memcpy_code_A) (proj2 __interceptor_memcpy_code_A)) as
    LT.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
Import C7_1.F_memset C7_2.F_rip.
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
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma __interceptor_memset_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs 0x51d3c (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.ImsPShared.__interceptor_memset_items 0x9a2f0 0x99788 0x9b5e8 0x58760 0x639ec 0x72eb8 0x99778 0x5a408 0x571c0 0x541dc 0x18a7d 0x5b3b4 0x5b41c 0x5b724 0x103d0 0x57718).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @DST; @SEPD; @R2; @LO; @KLO; @NSZ]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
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
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2224, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (bv_unsigned a0)
         [CB (Z.to_nat (bv_unsigned a2)) (repeat (Z_to_bv 8 (bv_unsigned a1 mod 256)) (Z.to_nat (bv_unsigned a2)))].
Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (junk : list byte) (RLO2 RHI2 : Z).
  Notation D := (bv_unsigned a0).
  Notation n := (bv_unsigned a2).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2224)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis RIC : rt_got_ric m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis REAL : rt_real_mem m.
  Hypothesis DST : rw_cells asegs m D [CB (Z.to_nat n) junk].
  Hypothesis SEPD : (D + n <= lo \/ bv_unsigned sp <= D)%Z.
  Hypothesis APPD : app_blk D (D + n).
  Hypothesis UDST : unpoisoned m D (D + n).
  Hypothesis NSZ : (n <= 2^40)%Z.
  Hypothesis R2 : (RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR2 : wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2).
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
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2224)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
  rw_cells asegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a0 + bv_unsigned a2 <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  (bv_unsigned a2 <= 2^40)%Z ->
  (RLO2 <= bv_unsigned a0 /\ bv_unsigned a0 + bv_unsigned a2 <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (memset_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x51d3c) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @DST; @SEPD; @R2; @LO; @KLO; @NSZ]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.ImsPShared.memset_i_spec asegs 0x10000 0x5f7000 0x51d3c
    0x9a2f0 0x58760 0x639ec 0x72eb8 0x99778 0x5a408 0x571c0 0x541dc 0x18a7d 0x5b3b4 0x5b41c 0x5b724 0x103d0 0x57718
    0x92ab8 0x92ebc 0x9b5e0 0x9f1f8 0xa19f8 0xa26d8 0x133528 0x53d50 0x63f1c 0x1f25d 0x201de 0x6b6f4 0x1f90b
    (Symbols.Asan.Sec.s_rodata + 0x507e)%Z (Symbols.Asan.Sec.s_rodata + 0x6c5a)%Z (Symbols.Asan.Sec.s_rodata + 0x31e6)%Z
    (Symbols.Asan.Sec.s_rodata + 0x811e)%Z (proj1 __interceptor_memset_code_A) (proj2 __interceptor_memset_code_A)) as
    LT.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac F_syscalls.
Import C7_2.F_syscalls C7_2.F_tryinit C7_2.F_rip.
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
  C7_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C7_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma __interceptor_read_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs
  Symbols.Asan.s____interceptor_read
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.IrdPShared.__interceptor_read_items
  Symbols.Asan.s__ZN6__asan18TryAsanInitFromRtlEv Symbols.Asan.s__ZN14__interception9real_readE
  Symbols.Asan.Sec.s_got_p60 Symbols.Asan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv Symbols.Asan.Sec.s_got_p50
  Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  Symbols.Asan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  Symbols.Asan.s___asan_region_is_poisoned Symbols.Asan.Sec.s_rodata_p56d7
  Symbols.Asan.s__ZN6__asan23IsInterceptorSuppressedEPKc Symbols.Asan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  Symbols.Asan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE 0x103d0
  Symbols.Asan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @DST; @ERR; @R2; @LO; @KLO]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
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
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2208, bv_unsigned sp); (B, B + Z.of_nat n); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ match a with
       | RdErr e => rw_cells asegs m' B [CB n junk]
                    /\ rw_cells asegs m' (errno_addr tp) [C4 (Z_to_bv 64 e)] /\ (1 <= e <= 4095)%Z
       | RdData bs => rw_cells asegs m' B [CB (length bs) bs; CB (n - length bs) (skipn (length bs) junk)]
                      /\ rw_cells asegs m' (errno_addr tp) [C4 errv] /\ (length bs <= n)%nat
       end.
Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (fd count : Z) (junk : list byte) (errv : word) (RLO2 RHI2 : Z).
  Notation B := (bv_unsigned a1).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2208)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis REAL : rt_real_read m.
  Hypothesis DST : rw_cells asegs m B [CB (Z.to_nat count) junk].
  Hypothesis ERR : rw_cells asegs m (errno_addr tp) [C4 errv].
  Hypothesis A0 : a0 = Z_to_bv 64 fd.
  Hypothesis A2 : a2 = Z_to_bv 64 count.
  Hypothesis FD : (3 <= fd < 2^32)%Z.
  Hypothesis CNT : (1 <= count <= 16777216)%Z.
  Hypothesis BHI : (0x5f7000 <= B \/ (Symbols.Asan.s_read_stage <= B /\ B + count <=
    Symbols.Asan.s_target_run_initialized /\ B + count <= errno_addr tp))%Z.
  Hypothesis SEPD : (B + count <= lo)%Z.
  Hypothesis SEPE : (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr tp + 4
    <= 0x5f7000)%Z.
  Hypothesis TP : (164 <= bv_unsigned tp)%Z.
  Hypothesis APPD : app_blk B (B + count).
  Hypothesis UDST : unpoisoned m B (B + count).
  Hypothesis R2 : (RLO2 <= B /\ B + count <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR2 : wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RERR : rng RNG (errno_addr tp) 4.
  Hypothesis RD : rng RNG B count.
  Hypothesis RSH2 : rng RNG (shad RLO2) (shad RHI2 - shad RLO2).
  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ KHIGH <= lo /\ 1 <= count <= 16777216
     /\ Symbols.Asan.s_read_stage <= B /\ (0x5f7000 <= B \/ B + count <= Symbols.Asan.s_target_run_initialized /\ B +
       count <= errno_addr tp) /\ B + count <= lo /\ B + count + 8 <= KEND
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad B /\ shad (B + count - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr B 3 < 2^44
     /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO2 <= B /\ B + count <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0
     /\ Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr tp + 4 <=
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
  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ 17594333495296 <= lo /\ 1 <= count <= 16777216 /\
      Symbols.Asan.s_read_stage <= B /\ (0x5f7000 <= B \/ B + count <= Symbols.Asan.s_target_run_initialized /\ B +
      count <= errno_addr tp) /\ B + count <= lo
     /\ B + count + 8 <= 2^47 /\ 0 <= Z.shiftr B 3 < 2^44
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad B /\ shad (B + count - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296
     /\ Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr tp + 4 <=
       0x5f7000)%Z.
  Lemma BL_ok : BL. Proof using sp tp a1 m lo count RLO2 RHI2 ST LO KLO CNT BHI SEPD SEPE APPD R2. ltac2:(PinC.pin_clear
    [@sp; @tp; @a1; @m; @lo; @count; @RLO2; @RHI2; @ST; @LO; @KLO; @CNT; @BHI; @SEPD; @SEPE; @APPD; @R2; @F; @RNG;
    @RSTK; @DST; @ERR]). pose proof BND_ok as Bf. unfold BND, KHIGH, KEND in Bf. unfold BL. lia. Qed.
  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & SHB1 & INI1 & LAY1 & REAL1 & UD1 & WR21 & BUF1 & ERR1 & LENB).
  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let Bl := fresh "BL" in pose proof BL_ok as Bl; unfold BL in Bl;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2208) 2208) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in DST; change (?P) with (sf_hide P) in ERR; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO.
End Proofs.
Lemma read_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (fd count : Z) (junk : list byte) (errv : word) (RLO2 RHI2 : Z),
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2208)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_read m ->
  rw_cells asegs m (bv_unsigned a1) [CB (Z.to_nat count) junk] ->
  rw_cells asegs m (errno_addr tp) [C4 errv] ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 count ->
  (3 <= fd < 2^32)%Z -> (1 <= count <= 16777216)%Z ->
  (0x5f7000 <= bv_unsigned a1 \/ (Symbols.Asan.s_read_stage <= bv_unsigned a1 /\ bv_unsigned a1 + count <=
    Symbols.Asan.s_target_run_initialized /\ bv_unsigned a1 + count <= errno_addr tp))%Z -> (bv_unsigned a1 + count <=
    lo)%Z ->
  (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr tp + 4 <= 0x5f7000)%Z ->
    (164 <= bv_unsigned tp)%Z ->
  app_blk (bv_unsigned a1) (bv_unsigned a1 + count) ->
  unpoisoned m (bv_unsigned a1) (bv_unsigned a1 + count) ->
  (RLO2 <= bv_unsigned a1 /\ bv_unsigned a1 + count <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at asegs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 -> rng RNG (bv_unsigned a1) count ->
  rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  implA asegs RNG (enode (NRead fd (bv_unsigned a1) count) (dec_read (bv_unsigned a1) count))
        (epostF (read_i_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk errv lo m))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 Symbols.Asan.s____interceptor_read) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @RNG; @sp; @RSTK; @DST; @ERR; @R2; @LO; @KLO]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.IrdPShared.read_i_spec asegs
    Symbols.Asan.s____interceptor_read Symbols.Asan.s__ZN6__asan18TryAsanInitFromRtlEv
    Symbols.Asan.s__ZN14__interception9real_readE Symbols.Asan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv
    Symbols.Asan.Sec.s_got_p50 Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    Symbols.Asan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
    Symbols.Asan.s___asan_region_is_poisoned Symbols.Asan.Sec.s_rodata_p56d7
    Symbols.Asan.s__ZN6__asan23IsInterceptorSuppressedEPKc Symbols.Asan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
    Symbols.Asan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE 0x103d0
    Symbols.Asan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb Symbols.Asan.s_read
    Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE Symbols.Asan.s___asan_shadow_memory_dynamic_address
    Symbols.Asan.s__ZN6__asanL11asan_initedE Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE
    Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE Symbols.Asan.s_read_stage
    Symbols.Asan.s_target_run_initialized Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv Symbols.Asan.s___syscall_ret
    Symbols.Asan.s_open Symbols.Asan.s___syscall_cp Symbols.Asan.s___syscall_cp_c Symbols.Asan.s____errno_location
    Symbols.Asan.s___aio_close Symbols.Asan.s___stack_chk_fail_local 0x9a410 Symbols.Asan.s___stack_chk_guard
    Symbols.Asan.Sec.s_text_p224e4 Symbols.Asan.s__ZN11__sanitizer11mem_is_zeroEPKcm 0x1f25d
    Symbols.Asan.Sec.s_rodata_pfefe Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    Symbols.Asan.Sec.s_rodata_pf62b (proj1 __interceptor_read_code_A) (proj2 __interceptor_read_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End I_read.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Stdio_kit.
Module Stdio_kit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Export Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_kit.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require StwPShared.
Module F_stdio_write.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import MonadF.
Import C7_2.MonadF.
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
Lemma __stdio_write_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs 0x8e7b4 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.StwPShared.__stdio_write_items 0x9a410 0x895fc 0x88f90).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma __syscall_ret_code_A : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok asegs 0x895fc
  (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.SysPShared.__syscall_ret_items 0x88f98).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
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
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - STDIO_WRITE_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ rw_cells asegs m' Fp (file_cells flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
      /\ ssp_cells m' canary
      /\ st' = st.
  Lemma stdio_write_spec :
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
           (buf s : list Z) (S lo : Z) (canary : word),
      rw_cells asegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      bytes_at asegs m B (to_bytes buf) ->
      bytes_at asegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      (fd = 1 \/ fd = 2) ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDIO_WRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv asegs m ->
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
                F (Z_to_bv 64 0x8e7b4) fc None m (seg_rom asegs)).
  Proof using St. ltac2:(PinC.pin_clear [@St; @F; @lo]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.StwPShared.stdio_write_spec asegs 0x8e7b4 0x895fc 0x88f90 0x88f98 0x8e668 0x8e7ac 0x9a410 0x5f49d0 (proj1 __stdio_write_code_A) (proj2 __stdio_write_code_A) (proj1 __syscall_ret_code_A) (proj2 __syscall_ret_code_A)) as LT.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
Import AsanStatementsAndOutput.F_printf_iface.
Import C7_2.F_stdio_write.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg MonadF.
Import C7_2.MonadF.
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
  { eapply (stdio_write_spec (St:=St) RNG) with (B := B) (fd := 2) (Fp := 646456) (buf := buf) (s := []) (S := 0) (lo := lo) (canary := canary)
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles MonadF.
Import C7_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
Import AsanStatementsAndOutput.F_pop_arg.
Import C7_2.F_pop_arg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import Printf_model Printf_mlib.
Import AsanStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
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
  pose proof (CodeAt.code_okb_sound asegs Symbols.Asan.s___towrite P5w.__towrite_items
    ltac:(vm_compute; reflexivity)) as TWC.
  exact (P5w.towrite_walk asegs Symbols.Asan.s___towrite (proj1 TWC) (proj2 TWC) RNG ra sp gp tp t0 t1 t2 s0 s1
           a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m flags mode
           (Z_to_bv 64 0xffffffff) 0 0 Symbols.Asan.s___stdio_close wend wpos wbase writefn
           Symbols.Asan.s___stdio_seek buf bufsize fd lbf [C4 (Z_to_bv 64 0); CB 80 tail] FC NOWR B0 BHI BS0 MI
           RFP).
Qed.
Lemma arg_ok_vf : forall Fp B BS RNG m m' lo sp sp' ap w a,
  arg_ok Fp B BS RNG m lo sp ap w a -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> wmono asegs m m' ->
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
  args_ok Fp B BS RNG m lo sp ap ws args -> sp' <= sp -> munch [(lo, sp); (Fp, Fp + 232)] m m' -> wmono asegs m m' ->
  appW [(lo, sp); (Fp, Fp + 232)] -> args_ok Fp B BS RNG m' lo sp' ap ws args.
Proof using . ltac2:(PinC.pin_clear []).
  intros Fp B BS RNG m m' lo sp sp' ap ws args. revert ws. induction args as [|a args IH]; intros ws H Hsp MU WM AW; [destruct ws; exact I|].
  cbn [args_ok] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_ok_vf; eassumption | apply IH; assumption].
Qed.
Lemma rwc_eq : forall m A A' cs, rw_cells asegs m A cs -> A = A' -> rw_cells asegs m A' cs.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg AProto MonadF.
Import C7_2.MonadF.
Import AsanStatementsAndOutput.F_printf_iface.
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
    implS asegs RNG (outsk OUT_stderr ps FLUSH_stderr (buf, st)) (epostF (fun p RNG' ms' => Q (snd (snd p)) RNG' ms')) ms ->
    implS asegs RNG (mbind (stderr_pieces buf ps) (fun b => stdio_write 2 b []) st) (epostF (fun p RNG' ms' => Q (snd p) RNG' ms')) ms.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros RNG ps; revert RNG. induction ps as [|p ps IH]; intros RNG buf st Q ms H; cbn [outsk stderr_pieces] in H |- *.
    -
      rewrite mbind_mret. unfold FLUSH_stderr, ebind in H.
      eapply (implF_bind_elim asegs _ _ RNG _ _ _ _ _ _ (stdio_writev_leaves 2 buf [] st)); [|exact H].
      intros [|[[] st']] RNG' ms' Hr Hi; cbn in Hi |- *; [apply evtF_done; exact I|].
      cbn in Hi. exact Hi.
    - destruct (INTERNAL_BUFSIZ - zlength buf <? zlength p) eqn:T.
      +
        unfold mbind at 1 in H. unfold OUT_stderr in H. rewrite T in H. unfold ebind in H.
        apply implF_bind_assoc_rev in H.
        unfold mbind at 1. change ((stdio_write 2 buf p ;;; stderr_pieces [] ps) st) with (ebind (stdio_write 2 buf p st) (fun q => stderr_pieces [] ps (snd q))).
        unfold ebind. apply implF_bind_assoc.
        eapply (implF_bind_ext2 asegs _ _ RNG _ _ _ _ _ _ _ (stdio_writev_leaves 2 buf p st)); [|exact H].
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma rw_cells_recast3 : forall m A cs cs', rw_cells asegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells asegs m A cs'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.
Lemma fmt_bytes_at : forall m A f, mem_inv asegs m -> ro_bytes_b asegs A (zb f) = true -> 0 <= A -> A + zlength f <= 2^64 ->
  bytes_at asegs m A (zb f).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A f MI RB H0 H1.
  pose proof (ro_cells_bytes_at asegs m A _ (ro_cells_image asegs m A (zb f) MI RB H0 ltac:(rewrite zb_length; unfold zlength in H1; lia))) as B.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells C7_2.I_memset C7_2.I_memcpy.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C7_2.I_fwrite.BND_ok as B; unfold C7_2.I_fwrite.BND,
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
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(q - 2240, q); (D, D + N)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo q
    /\ rw_cells asegs m' D [CB (Z.to_nat N) (repeat (Z_to_bv 8 (C mod 256)) (Z.to_nat N))].
Lemma memset_callZ : forall RNG (SLO SHI RLO RHI : Z) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q D C N : Z) (junk : list byte) (lo : Z),
  rw_cells asegs m D [CB (Z.to_nat N) junk] ->
  mem_inv asegs m ->
  (0 <= q < 2^64)%Z -> (0 <= D < 2^64)%Z -> (0 <= C < 2^64)%Z -> (0 <= N < 2^64)%Z ->
  stk asegs m lo q -> (lo <= q - 2240)%Z -> (KHIGH <= lo)%Z ->
  ashenv m -> shclean m SLO SHI RLO RHI -> (SLO <= D)%Z -> (D + N <= SHI)%Z ->
  (D + N <= lo \/ q <= D)%Z -> (N <= 2^40)%Z ->
  rng_aimg RNG -> rng RNG lo (q - lo) -> rng RNG D N -> rng RNG (shad RLO) (shad RHI - shad RLO) ->
  evtF asegs RNG (memset_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D C N lo m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 C) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s___interceptor_trampoline_memset) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until lo. intros DST MI Hq HD HC HN ST LO KH ENV SH S1 S2 SEP N40 RIMG RSTK RD RSH.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  assert (Ed : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; lia).
  assert (Ec : bv_unsigned (Z_to_bv 64 C) = C) by (apply unsigned_lit; lia).
  assert (En : bv_unsigned (Z_to_bv 64 N) = N) by (apply unsigned_lit; lia).
  pose proof (wmono_refl asegs m) as WM. pose proof (munch_refl [(q - 2240, q); (D, D + N)]%Z m) as MU.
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
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(q - 2240, q); (D, D + bv_unsigned a2)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo q
    /\ rw_cells asegs m' D [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at asegs m' (bv_unsigned a1) src.
Lemma memcpy_callZ : forall RNG (SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 : Z) ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q D : Z) (src junk : list byte) (lo : Z),
  bytes_at asegs m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells asegs m D [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (0 <= q < 2^64)%Z -> (0 <= D < 2^64)%Z ->
  (bv_unsigned a1 + bv_unsigned a2 <= D \/ D + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  mem_inv asegs m ->
  stk asegs m lo q -> (lo <= q - 2240)%Z -> (KHIGH <= lo)%Z ->
  ashenv m ->
  shclean m SLO1 SHI1 RLO1 RHI1 -> (SLO1 <= bv_unsigned a1)%Z -> (bv_unsigned a1 + bv_unsigned a2 <= SHI1)%Z ->
  shclean m SLO2 SHI2 RLO2 RHI2 -> (SLO2 <= D)%Z -> (D + bv_unsigned a2 <= SHI2)%Z ->
  (bv_unsigned a1 + bv_unsigned a2 <= q - 2240 \/ q <= bv_unsigned a1)%Z ->
  (D + bv_unsigned a2 <= lo \/ q <= D)%Z ->
  (bv_unsigned a2 <= 2^40)%Z ->
  rng_aimg RNG -> rng RNG lo (q - lo) -> rng RNG (bv_unsigned a1) (bv_unsigned a2) -> rng RNG D (bv_unsigned a2) ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (memcpy_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D a1 a2 src lo m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s___interceptor_trampoline_memcpy) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until lo. intros SRC LEN DST Hq HD SEP MI ST LO KH ENV SH1 S11 S12 SH2 S21 S22 SEPS SEPD N40 RIMG RSTK RS RD RSH1 RSH2.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  assert (E : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; lia).
  pose proof (bv_unsigned_in_range 64 a1) as R1. pose proof (bv_unsigned_in_range 64 a2) as R2. unfold bv_modulus in R1, R2. cbn in R1, R2.
  pose proof (wmono_refl asegs m) as WM.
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
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(q - 2240, q); (Dst, Dst + N)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo q
    /\ rw_cells asegs m' Dst [CB (Z.to_nat N) src]
    /\ bytes_at asegs m' Src src.
Lemma memcpy_callw : forall RNG (SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 : Z) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q Dst Src N : Z) (src junk : list byte) (lo : Z),
  bytes_at asegs m Src src -> length src = Z.to_nat N -> rw_cells asegs m Dst [CB (Z.to_nat N) junk] ->
  (Src + N <= Dst \/ Dst + N <= Src)%Z -> (0 <= N < 2^64)%Z -> (0 <= Src < 2^64)%Z -> (0 <= Dst < 2^64)%Z -> mem_inv asegs m ->
  (0 <= q < 2^64)%Z ->
  stk asegs m lo q -> (lo <= q - 2240)%Z -> (KHIGH <= lo)%Z ->
  ashenv m ->
  shclean m SLO1 SHI1 RLO1 RHI1 -> (SLO1 <= Src)%Z -> (Src + N <= SHI1)%Z ->
  shclean m SLO2 SHI2 RLO2 RHI2 -> (SLO2 <= Dst)%Z -> (Dst + N <= SHI2)%Z ->
  (Src + N <= q - 2240 \/ q <= Src)%Z ->
  (Dst + N <= lo \/ q <= Dst)%Z ->
  (N <= 2^40)%Z ->
  rng_aimg RNG -> rng RNG lo (q - lo) -> rng RNG Src N -> rng RNG Dst N ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (memcpy_postv ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Dst Src N src lo m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) (Z_to_bv 64 Src) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s___interceptor_trampoline_memcpy) fc None m (seg_rom asegs)).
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles Stdio_kit.
Import C7_2.Stdio_kit C7_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::= pose
  proof C7_2.I_fwrite.BND_ok as B; unfold C7_2.I_fwrite.BND,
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
             F (Z_to_bv 64 wfn) fc None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Lemma fwritex_code_A : CodeAt.code_ok asegs Symbols.Asan.s___fwritex
  (P2.__fwritex_items Symbols.Asan.s___towrite Symbols.Asan.s___interceptor_trampoline_memcpy).
Proof using . apply CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.

Lemma fwx_nofit : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) (S l lo : Z),
  rw_cells asegs m Fp (file_cells flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos <= wend) -> (wend - wpos < l < 2^64) -> (0 <= S < 2^64) -> (0 <= wfn < 2^64) -> (wfn mod 2 = 0) ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) ->
  mem_inv asegs m ->
  (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 ->
  evtF asegs RNG (fwx_nofit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp S l wfn lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.Asan.s___fwritex) fc None m (seg_rom asegs)).
Proof using . exact (P2.fwx_nofit_g asegs Symbols.Asan.s___fwritex Symbols.Asan.s___towrite
  Symbols.Asan.s___interceptor_trampoline_memcpy Symbols.Asan.s___stdio_close Symbols.Asan.s___stdio_seek
  (proj1 fwritex_code_A) (proj2 fwritex_code_A)). Qed.

Definition fwx_ret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (cap : nat) (junk src : list byte) (S l r lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' Fp (file_cells flags wend (wpos + l) wbase wfn bufp bufsize fd mode lbf tail)
    /\ rw_cells asegs m' wpos [CB (length src) src; CB (cap - length src) (skipn (length src) junk)]
    /\ bytes_at asegs m' S src.

Lemma fwx_fit_plain : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (cap : nat) (junk src : list byte) (S l lo : Z) (SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 : Z),
  rw_cells asegs m Fp (file_cells flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  rw_cells asegs m wpos [CB cap junk] -> Z.of_nat cap = wend - wpos ->
  bytes_at asegs m S src -> Z.of_nat (length src) = l ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos) -> (l <= wend - wpos) -> (S < 2^64) ->
  (2^31 <= lbf < 2^32) ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) -> (bv_unsigned sp < 2^63) ->
  mem_inv asegs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  (wend <= lo \/ bv_unsigned sp <= wpos) -> (wend <= Fp \/ Fp + 232 <= wpos) ->
  (S + l <= wpos \/ wend <= S) -> (S + l <= lo \/ bv_unsigned sp <= S) -> (S + l <= Fp \/ Fp + 232 <= S) ->
  (KHIGH <= lo) -> (lo <= bv_unsigned sp - 64 - 2240) -> (l <= 2^40) ->
  ashenv m -> ashsafe [(Fp + 40, Fp + 48); (wpos, wpos + l)] -> appW [(Fp + 40, Fp + 48); (wpos, wpos + l)] ->
  shclean m SLO1 SHI1 RLO1 RHI1 -> (SLO1 <= S) -> (S + l <= SHI1) -> (SLO1 < SHI1) ->
  shclean m SLO2 SHI2 RLO2 RHI2 -> (SLO2 <= wpos) -> (wpos + l <= SHI2) -> (SLO2 < SHI2) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG Fp 232 -> rng RNG S l -> rng RNG wpos (Z.of_nat cap) ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF asegs RNG (fwx_ret_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp flags wend wpos wbase wfn bufp bufsize fd mode lbf tail cap junk src S l l lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.Asan.s___fwritex) fc None m (seg_rom asegs)).
Proof using . exact (P2.fwx_fit_plain_w asegs 0x10000 0x5f7000 Symbols.Asan.s___fwritex Symbols.Asan.s___towrite
  Symbols.Asan.s___interceptor_trampoline_memcpy Symbols.Asan.s___stdio_close Symbols.Asan.s___stdio_seek
  Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p100 (proj1 fwritex_code_A) (proj2 fwritex_code_A)
  ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
  ashenv ashsafe appW appW_cons shclean_transport_app memcpy_postv eq_refl ashenv_transport
  ashsafe_cons_high memcpy_callw). Qed.
End CANSEC1.
End F_fwritex_gen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Driver ProgramModel ProgA
  AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AsanStatementsAndWalkKit
  AExit AsanOutputAndExit.
Local Ltac AsanOutputAndExit.F_module_dtor.hstep ::= AsanOutputAndExit.F_module_dtor.hstep_of_f_module_dtor.
Module ADriver_iface.
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image SysStep ITree Nodes
  Decode Arr FP.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad STree Stdio
  Driver AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree Stdio Driver
  ProgramModel.Adapter AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AProto.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto
  AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.
Import AsanStatementsAndWalkKit.AUri_kit AsanStatementsAndWalkKit.AHarness_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import MonadF.
Import C7_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AExit.
Import AsanOutputAndExit.F_module_dtor.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Export AF_atexit.
Export C7_2.AF_atexit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Import AsanOutputAndExit.ADriver_iface.
Import C7_2.AF_atexit.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma atarget_alloc_init_spec : forall RNG (bitmap : Z) (s : APS)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem),
  implMA RNG (alloc_initA AAllocAsan bitmap) s
        (fun _ s' RNG' ms' => RNG' = RNG /\ s' = s /\
           ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom asegs))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ATARGET_ALLOC_INIT) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros. unfold alloc_initA, ProgramModel.Adapter.target_alloc_init, ATARGET_ALLOC_INIT. apply implMA_ret.
  step. apply evtF_done. repeat split; reflexivity.
Qed.
Lemma atarget_alloc_count_spec : forall RNG (s : APS)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem),
  implMA RNG (alloc_countA AAllocAsan) s
        (fun r s' RNG' ms' => RNG' = RNG /\ s' = s /\ r = 0 /\
           ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (ret_pc ra) fc None m (seg_rom asegs))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ATARGET_ALLOC_COUNT) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros. unfold alloc_countA, ProgramModel.Adapter.target_alloc_count, ATARGET_ALLOC_COUNT. apply implMA_ret.
  step. step. apply evtF_done. repeat split; reflexivity.
Qed.
End CANSEC1.
End ADriver_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Keeps.
Module AD_kit.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image SysStep ITree Nodes
  Decode Arr FP Bytes InitMem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP Bytes InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad STree Stdio Driver AsanCtrl AsanEmbed AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AProto.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto
  AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_syscalls.
Import AsanStatementsAndWalkKit.AUri_kit AsanStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles Stdio_kit.
Import C7_2.Stdio_kit.
Import AsanOutputAndExit.ADriver_iface.
Import C7_2.AF_atexit C7_2.ADriver_iface.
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
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition dcli (CI : list (Z * Z)) (LB : list ablock) (SP : Z) (a : Z) : Prop :=
  aclient_addr CI LB SP a \/ (shad ATOP <= a < shad SP).
Lemma magree_of_dpost : forall CI LB SP m m',
  aheap_pres CI LB SP m m' -> astk_shadow_pres SP m m' -> magree asegs (dcli CI LB SP) m m'.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @m; @m']).
  intros CI LB SP m m' HP HS a Ha [Hc | Hs].
  - apply HP; assumption.
  - pose proof (HS a Hs) as E. split; [exact E|]. unfold wview, mrd. rewrite E. auto.
Qed.
Lemma dcli_weaken : forall CI LB LB' SP SP' a,
  dcli CI LB' SP' a -> SP <= SP' -> SP' <= 2^47 -> SP mod 8 = 0 -> (forall b, In b LB' -> In b LB) -> dcli CI LB SP a.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros CI LB LB' SP SP' a H HS HS' H8 HL. destruct H as [H | H].
  - left. revert H. unfold aclient_addr, in_block, in_fake. intros [X|[X|[(b & Hb & R)|(a' & X & E)]]].
    + left; lia. + right; left; exact X.
    + right; right; left. exists b. split; [apply HL; exact Hb| exact R].
    + right; right; right. exists a'. split; [| exact E].
      destruct X as [X|[X|(c & A & n & Hin & R)]]; [left; lia| right; left; exact X| right; right].
      exists c, A, n. split; [apply HL; exact Hin| exact R].
  -
    left. right; right; right. exists (8 * (a - ASHOFF)). split.
    + left. rewrite !shad_div in *. unfold ASHOFF in *. atop_facts. pose proof ATOP_al16. Z.div_mod_to_equations. lia.
    + rewrite shad_div. unfold ASHOFF. rewrite Z.mul_comm, Z.div_mul by lia. lia.
Qed.
Section Transport.
  Variable P : Z -> Prop.
  Variables (m m' : amem).
  Hypothesis AG : magree asegs P m m'.
  Lemma stdout_file_magree : forall so, (forall a, (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024) -> P a) ->
    stdout_file m so -> stdout_file m' so.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG]).
    intros so HP (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
    exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| split; [exact F4| split; [exact F5| exact F6]]]]].
    - eapply rw_cells_magree; [exact AG| exact F1|]. intros a Ha. apply HP. left. cbn in Ha. lia.
    - eapply rw_cells_magree; [exact AG| exact F3|]. intros a Ha. apply HP. right. cbn in Ha. lia.
  Qed.
  Lemma shadow_bytes_magree : forall s1 s2 f, (forall a, s1 <= a < s2 -> P a) -> shadow_bytes m s1 s2 f -> shadow_bytes m' s1 s2 f.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG; @f; @B]).
    intros s1 s2 f HP SB. pose proof SB as (A & B & _). eapply shadow_bytes_agree; [exact SB|].
    intros s Hs. destruct (AG s ltac:(lia) ltac:(apply HP; lia)) as [E _]. exact E.
  Qed.
  Lemma unpoisoned_magree : forall lo hi, (forall a, shad lo <= a <= shad (hi - 1) -> P a) -> 0 <= lo -> hi <= KEND ->
    unpoisoned m lo hi -> unpoisoned m' lo hi.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG]).
    intros lo hi HP H0 H1 U. eapply unpoisoned_agree; [exact U|].
    intros s Hs. destruct (AG s ltac:(rewrite !shad_div in Hs; unfold ASHOFF, KEND in *; Z.div_mod_to_equations; lia) ltac:(apply HP; lia)) as [E _]. exact E.
  Qed.
  Lemma rclean_magree : forall r, (forall a, shad (r_rlo r) <= a < shad (r_rhi r) -> P a) -> rclean m r -> rclean m' r.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG]).
    intros r HP [(U & HL & W & AB) LT]. pose proof HL as (H1 & H2 & H3 & H4 & H5 & H6). split; [| exact LT].
    split; [| split; [exact HL| split; [| exact AB]]].
    - eapply unpoisoned_magree; [| lia | unfold KEND in *; lia | exact U].
      intros a Ha. apply HP. pose proof (shad_mono (r_rlo r) (r_lo r) H1). pose proof (shad_mono (r_hi r - 1) (r_rhi r - 1) ltac:(lia)).
      assert (shad (r_rhi r - 1) < shad (r_rhi r)) by (rewrite !shad_div; Z.div_mod_to_equations; lia). lia.
    - eapply wr_at_magree; [exact AG| exact W|]. intros a Ha. apply HP. lia.
  Qed.
  Lemma rodata_sh0_magree : (forall a, shad 0x10000 <= a < shad Symbols.Asan.s__ZN6__lsanL16kStdSuppressionsE_p5 -> P a)
    -> rodata_sh0 m -> rodata_sh0 m'.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG]).
    intros HP [SB W]. split; [eapply shadow_bytes_magree; [exact HP| exact SB]|].
    eapply wr_at_magree; [exact AG| exact W|]. intros a Ha. apply HP. lia.
  Qed.
  Lemma harness_invA_magree :
    (forall a, (0x7fffc20c <= a < 0x7fffc28c \/ 0x7fffc2ac <= a < 0x7fffc4ac \/ 0x7fffc52c <= a < 0x7fffc53c) -> P a) ->
    harness_invA m -> harness_invA m'.
  Proof using P m m' AG. ltac2:(PinC.pin_clear [@P; @m; @m'; @AG]).
    intros HP (S1 & S2 & S3). split; [| split].
    - eapply shadow_bytes_magree; [| exact S1]. intros a Ha. apply HP. rewrite !shad_div in Ha. unfold ASHOFF in Ha. lia.
    - eapply shadow_bytes_magree; [| exact S2]. intros a Ha. apply HP. rewrite !shad_div in Ha. unfold ASHOFF in Ha. lia.
    - eapply shadow_bytes_magree; [| exact S3]. intros a Ha. apply HP. rewrite !shad_div in Ha. unfold ASHOFF in Ha. lia.
  Qed.
End Transport.
Lemma RSTDOUT_eq : RSTDOUT = Symbols.Asan.s___stdout_FILE. Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma RSTDOUT_BUF_eq : RSTDOUT_BUF = Symbols.Asan.Sec.s_bss_p556d60. Proof using . ltac2:(PinC.pin_clear []).
  reflexivity. Qed.
Section Relro.
  Variable AI : AMallocIface.
  Lemma relro_C8 : forall L RNG st LB m A v,
    AHEAP AI L RNG st LB m -> ARELRO_LO <= A -> A + 8 <= ARELRO_HI ->
    rw_bytes_b asegs A (le8 (Z_to_bv 64 v)) = true ->
    rw_cells asegs m A [C8 (Z_to_bv 64 v)].
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI; @m]).
    intros L RNG st LB m A v AH HLO HHI HB. pose proof (AI_relro AI L RNG st LB m AH) as R.
    eapply rw_cells_recast; [apply (rw_cells_image0 asegs m A (le8 (Z_to_bv 64 v)));
      [ intros a Ha; rewrite <- (Z_to_bv_bv_unsigned a); apply R; rewrite length_le8 in Ha; lia
      | exact HB | unfold ARELRO_LO in *; lia | rewrite length_le8; unfold ARELRO_HI in *; lia ]
      | cbn; split; exact I | reflexivity | reflexivity].
  Qed.
  Lemma drv_got_of_aheap : forall L RNG st LB m, AHEAP AI L RNG st LB m ->
    rw_cells asegs m AGOT_STDERRP [C8 (Z_to_bv 64 ASTDERRP)]
    /\ rw_cells asegs m ASTDERRP [C8 (Z_to_bv 64 RSTDERR)]
    /\ rw_cells asegs m AGOT_FUZZ_INIT [C8 (Z_to_bv 64 AFUZZ_INIT)]
    /\ rw_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)].
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI; @m]).
    intros L RNG st LB m AH. unfold AGOT_STDERRP, ASTDERRP, AGOT_FUZZ_INIT, AFUZZ_INIT, got_ssp, ssp_guard.
    repeat match goal with |- _ /\ _ => split end;
      (eapply relro_C8; [exact AH | unfold ARELRO_LO; lia | unfold ARELRO_HI; lia | vm_compute; reflexivity]).
  Qed.
End Relro.
End CANSEC1.
Ltac sort_lits :=
  repeat (match goal with H : rw_cells asegs _ (Zpos ?p) _ |- _ =>
            tryif (match goal with H' : rw_cells asegs _ (Zpos ?p') _ |- _ =>
                     lazymatch eval vm_compute in (Z.ltb (Zpos p') (Zpos p)) with true => idtac | false => fail end end)
            then fail
            else (move H at bottom; lazymatch type of H with ?T => change T with (sf_hide T) in H end)
          end); sf_unhide.
Section CANSEC2.
Context {rc : runConstT}.
Lemma land3_range : forall c, 0 <= c -> 0 <= Z.land c 3 <= 3.
Proof using . ltac2:(PinC.pin_clear []).
  intros c Hc. split; [apply Z.land_nonneg; lia|].
  change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (Z.ones 2) with 3. pose proof (Z.mod_pos_bound c 4 ltac:(lia)). change (2^2) with 4. lia.
Qed.
Lemma Forall_skipn' : forall {A} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (skipn n l).
Proof using . ltac2:(PinC.pin_clear [@P]).
  intros A P n. induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|x l]; cbn; [constructor|].
  inversion H; subst. apply IH. assumption.
Qed.
Lemma unsigned_wz_mod32 : forall r, bv_unsigned (Z_to_bv 64 r) mod 2^32 = r mod 2^32.
Proof using . ltac2:(PinC.pin_clear []).
  intros r. rewrite unsigned_lit_wrap. apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.
Section ApsKeeps.
  Context {B : Type} (f : APS -> B).
  Hypothesis FSO : forall v s, f (aset_so v s) = f s.
  Lemma a_upd_so_k : forall g, keeps f (upd_so aps_so aset_so g).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros g. unfold upd_so. apply keeps_upd. intros s. apply
    FSO. Qed.
  Lemma a_rd_so_k : keeps f (rd_so (St:=APS) aps_so).
  Proof using B f. ltac2:(PinC.pin_clear [@B; @f]). unfold rd_so. keeps_tac. Qed.
  Lemma a_stdio_write_loop_k : forall fuel fd iov, keeps f (stdio_write_loop (St:=APS) fuel fd iov).
  Proof using B f. ltac2:(PinC.pin_clear [@B; @f]). induction fuel as [|fuel IH]; intros fd iov; cbn; keeps_tac. Qed.
  Lemma a_stdio_write_k : forall fd buf s, keeps f (stdio_write (St:=APS) fd buf s).
  Proof using B f. ltac2:(PinC.pin_clear [@B; @f]). intros fd buf s. unfold stdio_write. pose proof
    a_stdio_write_loop_k. keeps_tac. Qed.
  Lemma a_stdout_stdio_write_k : forall s, keeps f (stdout_stdio_write aps_so aset_so s).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros s. unfold stdout_stdio_write. pose proof a_rd_so_k.
    pose proof a_upd_so_k. pose proof a_stdio_write_k. keeps_tac. Qed.
  Lemma a_stdout_writefn_k : forall s, keeps f (stdout_writefn aps_so aset_so s).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros s. unfold stdout_writefn. pose proof a_rd_so_k.
    pose proof a_upd_so_k. pose proof a_stdout_stdio_write_k. keeps_tac. Qed.
  Lemma a_stdout_towrite_k : keeps f (stdout_towrite aps_so aset_so).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). unfold stdout_towrite. apply a_upd_so_k. Qed.
  Lemma a_stdout_fwritex_k : forall s, keeps f (stdout_fwritex aps_so aset_so s).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros s. unfold stdout_fwritex. pose proof a_rd_so_k.
    pose proof a_upd_so_k. pose proof a_stdout_writefn_k. pose proof a_stdout_towrite_k. keeps_tac. Qed.
  Lemma a_out_pieces_k : forall ps, keeps f (out_pieces aps_so aset_so ps).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). induction ps as [|p ps IH]; cbn; [apply keeps_ret|]. pose
    proof a_stdout_fwritex_k. keeps_tac. Qed.
  Lemma a_s_emit_k : forall v, keeps f (s_emit aps_so aset_so v).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros v. unfold s_emit, stdout_vprintf. pose proof
    a_stdout_towrite_k. pose proof a_out_pieces_k. keeps_tac. Qed.
End ApsKeeps.
Definition aps_mra (s : APS) : astate * list (Z * Z) * Z := (aps_m s, aps_resv s, aps_atop s).
Lemma s_emit_aps_mra : forall v, keeps aps_mra (s_emit aps_so aset_so v).
Proof using . ltac2:(PinC.pin_clear []). intros v. apply a_s_emit_k. intros; reflexivity. Qed.
Lemma implF_etall : forall {R} RNG (t : itree node (exc R)) (P : R -> Prop) (Q : R -> footprint -> machine_state -> Prop) ms,
  implS asegs RNG t (epostF Q) ms -> tall P t ->
  implS asegs RNG t (epostF (fun r RNG' ms' => Q r RNG' ms' /\ P r)) ms.
Proof using . ltac2:(PinC.pin_clear [@P]).
  intros R RNG t. revert RNG. induction t as [[|r]|n k IH]; cbn; intros RNG P Q ms H HP.
  - exact H.
  - eapply evtF_mono; [exact H|]. cbn. intros ms' HQ. split; [exact HQ| exact HP].
  - eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp RNG' HF. apply IH; [apply Hk; exact HF| apply HP].
Qed.
Lemma implMA_keeps : forall {B A} (f : APS -> B) RNG (c : @Monad.M APS A) s Q ms,
  implMA RNG c s Q ms -> keeps f c -> implMA RNG c s (fun r s' RNG' ms' => Q r s' RNG' ms' /\ f s' = f s) ms.
Proof using . ltac2:(PinC.pin_clear [@B; @f]).
  intros B A f RNG c s Q ms H K. unfold implMA in *.
  eapply implF_epost_mono; [eapply implF_etall; [exact H| apply K]|]. cbn. intros [a s'] RNG' ms' [HQ E]. split; [exact HQ| exact E].
Qed.
End CANSEC2.
End AD_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require MonadX.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Stdio_iface.
Module AD_ctx.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image SysStep ITree Nodes
  Decode Arr FP MonadX Bytes InitMem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP MonadX Bytes InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg ABase.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AProto.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto
  AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_syscalls.
Import AsanStatementsAndWalkKit.AUri_kit AsanStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Stdio_iface MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Stdio_iface
  AsanStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.MonadF.
Import C7_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AExit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AExit
  AsanOutputAndExit.F_module_dtor
  AsanOutputAndExit.ADriver_iface.
Import C7_2.AF_atexit C7_2.ADriver_iface C7_2.AD_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma implMA_of_implAM : forall {A} RNG (c : @Monad.M APS A) (s : APS) (Q : A -> APS -> machine_state -> Prop) ms,
  implAM RNG c s Q ms -> implMA RNG c s (fun a s' RNG' ms' => RNG' = RNG /\ Q a s' ms') ms.
Proof using . ltac2:(PinC.pin_clear [@AG; @HP; @DRV_CI; @AI]). intros A RNG c s Q ms H. exact H. Qed.
Section CTX.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variables (usp : Z) (TID : Z).
  Variables (S0 S1 S2 S3 S4 S5 S6 S7 : word) (J8 : list byte).
  Definition ALO : Z := usp - 6144512.
  Definition AMFRAME (mm : amem) : Prop :=
    rw_cells asegs mm (usp + -128) [CB 8 J8; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 (Z_to_bv 64 ASTAGE2_RET)].
  Definition ASTAT (mm : amem) : Prop :=
       rw_cells asegs mm 0x5d48e8 [C4 (Z_to_bv 64 TID)]
    /\ rw_cells asegs mm Symbols.Asan.s_exit_exit_lock [C4 (Z_to_bv 64 0)]
    /\ (exists cdt thr sec tm1, rw_cells asegs mm Symbols.Asan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4
      tm1])
    /\ rw_cells asegs mm Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE [C1 (Z_to_bv 8 0)]
    /\ rw_cells asegs mm Symbols.Asan.s___do_fini___finalized [C1 (Z_to_bv 8 0)]
    /\ (exists dso, rw_cells asegs mm Symbols.Asan.s___dso_handle [C8 dso])
    /\ rw_cells asegs mm Symbols.Asan.Sec.s_bss_p556d48 [C8 (Z_to_bv 64 0)] /\ rw_cells asegs mm
      Symbols.Asan.s___stdin_used [C8 (Z_to_bv 64 RSTDIN)]
    /\ rw_cells asegs mm RSTDIN stdin_cells
    /\ rw_cells asegs mm Symbols.Asan.s___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells asegs mm
      Symbols.Asan.s___stderr_used [C8 (Z_to_bv 64 RSTDERR)]
    /\ rw_cells asegs mm Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 [C4 (Z_to_bv 64 1)]
    /\ rw_cells asegs mm Symbols.Asan.s____asan_globals_registered [C8 (Z_to_bv 64 1)]
    /\ rw_cells asegs mm Symbols.Asan.Sec.s_bss_pf70 [C8 (Z_to_bv 64 0)]
    /\ gdesc mm Symbols.Asan.Sec.s_asan_globals Symbols.Asan.Sec.s_rodata_p10a20 0xd 0x20
      Symbols.Asan.Sec.s_rodata_pbcd6 Symbols.Asan.Sec.s_rodata_p10d40 (2^64 - 1)
    /\ gdesc mm 0x9e070 Symbols.Asan.Sec.s_rodata_p10a40 0x34 0x60 0x1e701 Symbols.Asan.Sec.s_rodata_p10d40 (2^64 - 1)
    /\ gdesc mm 0x9e0b0 Symbols.Asan.Sec.s_rodata_p10aa0 0x17 0x40 Symbols.Asan.Sec.s_rodata_pf4ba
      Symbols.Asan.Sec.s_rodata_p10d40 (2^64 - 1)
    /\ gdesc mm 0x9e0f0 Symbols.Asan.Sec.s_rodata_p10ae0 0xd 0x20 Symbols.Asan.Sec.s_rodata_p10196
      Symbols.Asan.Sec.s_rodata_p10d40 (2^64 - 1)
    /\ gdesc mm 0x9e130 Symbols.Asan.Sec.s_rodata_p10b00 0x49 0x80 Symbols.Asan.Sec.s_rodata_p448e
      Symbols.Asan.Sec.s_rodata_p10d40 (2^64 - 1)
    /\ gdesc mm Symbols.Asan.Sec.s_asan_globals_p140 Symbols.Asan.Sec.s_rodata_p10b80 0x45 0x80 0x136f4
      Symbols.Asan.Sec.s_rodata_p10d40 (2^64 - 1)
    /\ gdesc mm 0x9e1b0 Symbols.Asan.Sec.s_rodata_p10c00 0x47 0x80 Symbols.Asan.Sec.s_rodata_pcc7a
      Symbols.Asan.Sec.s_rodata_p10d40 (2^64 - 1)
    /\ gdesc mm 0x9e1f0 Symbols.Asan.Sec.s_rodata_p10c80 0x11 0x40 Symbols.Asan.Sec.s_rodata_p844c
      Symbols.Asan.Sec.s_rodata_p10d40 (2^64 - 1)
    /\ gdesc mm 0x9e230 Symbols.Asan.Sec.s_rodata_p10cc0 0x55 0x80 Symbols.Asan.Sec.s_rodata_pa145
      Symbols.Asan.Sec.s_rodata_p10d40 (2^64 - 1)
    /\ gdesc mm 0x9e270 Symbols.Asan.s_crc_table 0x400 0x500 Symbols.Asan.Sec.s_rodata_p552c
      Symbols.Asan.Sec.s_rodata_p12720 (2^64 - 1)
    /\ gdesc mm 0x9e2b0 Symbols.Asan.s_crc_braid_table 0x1000 0x1400 Symbols.Asan.Sec.s_rodata_p8453
      Symbols.Asan.Sec.s_rodata_p12720 (2^64 - 1)
    /\ gdesc mm 0x9e2f0 Symbols.Asan.Sec.s_rodata_p12680 0x80 0xa0 Symbols.Asan.Sec.s_rodata_p5bd3
      Symbols.Asan.Sec.s_rodata_p12720 (2^64 - 1)
    /\ (exists j, rw_cells asegs mm 0x7fffc1a0 [CB 4 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc1a4 [CB 12 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc1b0 [CB 8 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc1b8 [CB 4 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc1bc [CB 16 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc1cc [CB 16 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc1dc [CB 16 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc1ec [CB 8 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc1f4 [CB 16 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc20c [CB 160 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc2ac [CB 640 j])
    /\ (exists j, rw_cells asegs mm 0x7fffc52c [CB 20 j])
    /\ (exists j, rw_cells asegs mm 0x8000bc06 [CB 96 j]).
  Definition astat_app (a : Z) : Prop :=
       (0x5d48e8 <= a < 0x5d48ec) \/ (Symbols.Asan.s_exit_exit_lock <= a < 0x5f4c08) \/ (Symbols.Asan.s___libc <= a <
         0x5f4c30)
    \/ (Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE <= a < 0x1338a1) \/
      (Symbols.Asan.s___do_fini___finalized <= a < 0x9e391) \/ (Symbols.Asan.s___dso_handle <= a < 0x9b488)
    \/ (Symbols.Asan.s_ofl_lock <= a < 0x5f50a0) \/ (Symbols.Asan.s___stdin_used <= a < 0x9e008) \/
      (Symbols.Asan.Sec.s_data_p2a98 <= a < 0x9dfa8) \/ (Symbols.Asan.s___stdout_used <= a < 0x9df18) \/
      (Symbols.Asan.s___stderr_used <= a < 0x9de28)
    \/ (Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 <= a < 0x9f214) \/ (Symbols.Asan.Sec.s_asan_globals
      <= a < 0x9e348) \/ (Symbols.Asan.Sec.s_bss_pf70 <= a < 0x9f2b8).
  Definition astat_sh (a : Z) : Prop :=
       (0x7fffc1a0 <= a < 0x7fffc204) \/ (0x7fffc20c <= a < 0x7fffc52c) \/ (0x7fffc52c <= a < 0x7fffc540) \/ (0x8000bc06 <= a < 0x8000bc66).
  Definition astat_addr (a : Z) : Prop := astat_app a \/ astat_sh a.
  Lemma gdesc_magree : forall (P : Z -> Prop) m m' d b sz szr nm mn odr,
    magree asegs P m m' -> (forall a, d <= a < d + 64 -> P a) -> gdesc m d b sz szr nm mn odr -> gdesc m' d b sz szr nm mn odr.
  Proof using . ltac2:(PinC.pin_clear [@m; @m'; @AG; @HP; @DRV_CI; @AI]).
    intros P m m' d b sz szr nm mn odr AG HP [G1 G2]. split.
    - eapply rw_cells_magree; [exact AG | exact G1 | intros a Ha; apply HP; cbn in Ha; lia].
    - eapply rw_cells_magree; [exact AG | exact G2 | intros a Ha; apply HP; cbn in Ha; lia].
  Qed.
  Lemma ASTAT_agree : forall (P : Z -> Prop) m m', magree asegs P m m' -> (forall a, astat_addr a -> P a) -> ASTAT m -> ASTAT m'.
  Proof using TID. ltac2:(PinC.pin_clear [@TID; @m; @m'; @AG; @HP; @DRV_CI; @AI]).
    intros P m m' AG HP ST. unfold ASTAT in *.
    Ltac tr1 AG HP := eapply rw_cells_magree; [exact AG | eassumption | intros a Ha; apply HP; unfold astat_addr, astat_app, astat_sh; cbn in Ha; unfold RSTDIN in Ha; lia].
    Ltac tr_lock AG HP H :=
      lazymatch type of H with
      | _ /\ _ => let HcL := fresh "HcL" in let HcR := fresh "HcR" in destruct H as [HcL HcR]; split; [clear HcR; tr_lock AG HP HcL | clear HcL; tr_lock AG HP HcR]
      | exists _, _ => let j := fresh "j" in let HcE := fresh "HcE" in destruct H as [j HcE]; exists j; tr_lock AG HP HcE
      | gdesc _ _ _ _ _ _ _ _ => eapply gdesc_magree; [exact AG | intros a Ha; apply HP; unfold astat_addr, astat_app; lia | exact H]
      | _ => eapply rw_cells_magree; [exact AG | exact H | intros a Ha; apply HP; unfold astat_addr, astat_app, astat_sh; cbn in Ha; unfold RSTDIN in Ha; lia]
      end.
    tr_lock AG HP ST.
  Qed.
  Definition astring (mm : amem) (P : Z) (s : list Z) (slack : list byte) (r : region) : Prop :=
    bytes_at asegs mm P (zb s ++ Z_to_bv 8 0 :: slack)
    /\ Forall (fun c => 0 < c < 256) s
    /\ ((- (P + zlength s + 1)) mod 8 <= zlength slack)
    /\ (zlength s <= 131071)
    /\ usp + 24 <= P
    /\ rclean mm r /\ inreg r P (zlength s + 1 + zlength slack) /\ usp + -128 <= r_rlo r.
  Lemma astring_facts : forall m P s slack r, astring m P s slack r ->
    usp + 24 <= P /\ P + zlength s + 1 + zlength slack <= r_hi r /\ r_lo r <= P /\ usp + -128 <= r_rlo r /\ r_rlo r <= r_lo r
    /\ r_hi r <= r_rhi r /\ r_rhi r <= 2^47 /\ 0 <= zlength slack /\ 0 <= zlength s <= 131071.
  Proof using usp. ltac2:(PinC.pin_clear [@usp; @m; @AG; @HP; @DRV_CI; @AI]).
    intros m P s slack r (BY & HF & SL & LEN & LO & RC & IR & RLO).
    pose proof (rclean_shclean _ _ RC) as (_ & HUL & _ & _). unfold hull64, KEND in HUL. unfold inreg in IR.
    unfold zlength in *. repeat split; lia.
  Qed.
  Lemma astring_magree : forall (P0 : Z -> Prop) m m' P s slack r,
    magree asegs P0 m m' ->
    (forall a, usp + -128 <= a < 2^47 -> P0 a) -> (forall a, shad (usp + -128) <= a < shad (2^47) -> P0 a) ->
    astring m P s slack r -> astring m' P s slack r.
  Proof using usp. ltac2:(PinC.pin_clear [@usp; @m; @m'; @AG; @HP; @DRV_CI; @AI]).
    intros P0 m m' P s slack r AG H1 H2 AS. pose proof (astring_facts _ _ _ _ _ AS) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    destruct AS as (BY & HF & SL & LEN & LO & RC & IR & RLO).
    unfold astring. repeat match goal with |- _ /\ _ => split end; try assumption.
    - eapply bytes_at_magree; [exact AG | exact BY |]. intros a Ha. rewrite length_app, zb_length in Ha. cbn [length] in Ha. apply H1. unfold zlength in *. lia.
    - eapply rclean_magree; [exact AG | | exact RC]. intros a Ha. apply H2.
      pose proof (shad_mono (usp + -128) (r_rlo r) ltac:(lia)). pose proof (shad_mono (r_rhi r) (2^47) ltac:(lia)). lia.
  Qed.
  Variable RSTK : region.
  Hypothesis RSTK_lo : r_lo RSTK <= ALO.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Variable canary : word.
  Definition ABASE (so : stdout_st) (mm : amem) : Prop :=
    stk asegs mm ALO (usp + -128) /\ mem_inv asegs mm /\ AMFRAME mm /\ ASTAT mm
    /\ stderr_wfile0 mm /\ rw_cells asegs mm ssp_guard [C8 canary]
    /\ atrun_cells0 mm /\ harness_invA mm /\ rodata_sh0 mm /\ rclean mm RSTK /\ rclean mm RBstdout
    /\ rclean mm RSTG
    /\ (exists errv, rw_cells asegs mm (errno_addr (Z_to_bv 64 ATP)) [C4 errv])
    /\ stdout_file mm so.
  Lemma geo : ATOP <= ALO /\ ALO + 6144512 = usp /\ KHIGH <= ALO /\ usp + 24 <= 2^47 /\ usp mod 16 = 0.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @AG; @HP; @DRV_CI;
    @AI]). unfold ALO, KHIGH in *. repeat split; lia. Qed.
  Lemma errno_addr_ATP : errno_addr (Z_to_bv 64 ATP) = 0x5d48ec.
  Proof using . ltac2:(PinC.pin_clear [@AG; @HP; @DRV_CI; @AI]). reflexivity. Qed.
  Section AfterCallee.
    Variables (LB : list ablock) (m m' : amem).
    Hypothesis HP : aheap_pres CI LB (usp + -128) m m'.
    Hypothesis HS : astk_shadow_pres (usp + -128) m m'.
    Hypothesis HLB : forall b, In b LB -> 0x5f7000 <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP.
    Let AG : magree asegs (dcli CI LB (usp + -128)) m m' := magree_of_dpost _ _ _ _ _ HP HS.
    Lemma ci_drv : forall lo' hi' a, In (lo', hi') drv_img_ranges -> lo' <= a < hi' -> dcli CI LB (usp + -128) a.
    Proof using rc AI usp DRV_CI LB. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @DRV_CI; @LB; @AG; @HP]). intros lo' hi' a
      Hin Ha. left. right; left. exists (lo', hi'). split; [apply DRV_CI; exact Hin| cbn; lia]. Qed.
    Lemma ci_drv_sh : forall lo' hi' a, In (lo', hi') drv_img_ranges -> shad lo' <= a < shad hi' -> lo' mod 8 = 0 -> hi' mod 8 = 0 -> dcli CI LB (usp + -128) a.
    Proof using rc AI usp DRV_CI LB. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @DRV_CI; @LB; @AG; @HP]).
      intros lo' hi' a Hin Ha M1 M2. left. right; right; right. exists (8 * (a - ASHOFF)). split; [| symmetry; apply shad_unshad].
      right; left. exists (lo', hi'). split; [apply DRV_CI; exact Hin|]. cbn. rewrite !shad_div in Ha. unfold ASHOFF in *. Z.div_mod_to_equations. lia.
    Qed.
    Lemma ci_drv_sh' : forall lo' hi' a, In (lo', hi') drv_img_ranges -> shad lo' <= a <= shad (hi' - 1) -> lo' mod 8 = 0 -> dcli CI LB (usp + -128) a.
    Proof using rc AI usp DRV_CI LB. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @DRV_CI; @LB; @AG; @HP]).
      intros lo' hi' a Hin Ha M1. left. right; right; right. exists (8 * (a - ASHOFF)). split; [| symmetry; apply shad_unshad].
      right; left. exists (lo', hi'). split; [apply DRV_CI; exact Hin|]. cbn. rewrite !shad_div in Ha. unfold ASHOFF in *. Z.div_mod_to_equations. lia.
    Qed.
    Lemma stack_dcli : forall a, usp + -128 <= a < 2^47 -> dcli CI LB (usp + -128) a.
    Proof using rc AI usp LB. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @LB; @AG; @HP; @DRV_CI]). intros a Ha. left. left.
      lia. Qed.
    Lemma stack_sh_dcli : forall RLO RHI a, ATOP <= RLO -> RHI <= KEND -> shad RLO <= a < shad RHI -> dcli CI LB (usp + -128) a.
    Proof using rc AI usp USP16 USPLO LB. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @USP16; @USPLO; @LB; @AG; @HP;
      @DRV_CI]).
      intros RLO RHI a H1 H2 Ha. destruct (Z.lt_ge_cases a (shad (usp + -128))) as [LT|GE].
      - right. pose proof (shad_mono ATOP RLO H1). lia.
      - left. right; right; right. exists (8 * (a - ASHOFF)). split; [| symmetry; apply shad_unshad]. left.
        rewrite !shad_div in *. unfold ASHOFF, KEND in *. Z.div_mod_to_equations. lia.
    Qed.
    Lemma ABASE_after_dpost : forall L RNG st LB' so, AHEAP AI L RNG st LB' m' -> mem_inv asegs m' -> stk asegs m' ALO (usp + -128) ->
      ABASE so m -> ABASE so m'.
    Proof using rc AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK RSTK_rlo USP16 USPLO USPHI DRV_CI canary LB m m' HP HS.
      ltac2:(PinC.pin_clear [@rc; @AI; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @J8; @RSTK; @RSTK_rlo;
      @USP16; @USPLO; @USPHI; @DRV_CI; @canary; @LB; @m; @m'; @HP; @HS; @AG]).
      intros L RNG st LB' so AH' MI' ST' (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] &
        SOF).
      pose proof geo as (G1 & G2 & G3 & G4 & G5). pose proof RSTK_rlo as RSC. atop_facts. unfold KHIGH in G3.
      split; [exact ST'|]. split; [exact MI'|].
      split. { unfold AMFRAME in *. eapply rw_cells_magree; [exact AG| exact FR| intros a Ha; apply stack_dcli; cbn in
        Ha; lia]. }
      split. { eapply ASTAT_agree; [exact AG| | exact AS]. intros a [Ha|Ha].
               - unfold astat_app in Ha. left. right; left.
                 Ltac tryr lo hi := lazymatch goal with Hx : (lo <= _ < _) |- _ => idtac end;
                   exists (lo, hi); split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear; tauto | cbn; lia].
                 repeat match type of Ha with _ \/ _ => destruct Ha as [Ha|Ha] end;
                   first [ tryr 0x5d48e8 0x5d48f0 | tryr Symbols.Asan.s_exit_exit_lock%Z 0x5f4c08 | tryr
                     Symbols.Asan.s___libc%Z 0x5f4c30 
                         | tryr Symbols.Asan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE%Z 0x1338a1 | tryr
                           Symbols.Asan.s___do_fini___finalized%Z 0x9e391 | tryr Symbols.Asan.s___dso_handle%Z 0x9b488
                         | tryr Symbols.Asan.s_ofl_lock%Z 0x5f54d0 | tryr Symbols.Asan.s___stdin_used%Z 0x9e008 | tryr
                           Symbols.Asan.Sec.s_data_p2a98%Z 0x9dfa8 | tryr Symbols.Asan.s___stdout_used%Z 0x9df18 |
                           tryr Symbols.Asan.s___stderr_used%Z 0x9de28
                         | tryr Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18%Z 0x9f214 | tryr
                           Symbols.Asan.Sec.s_asan_globals%Z 0x9e348 | tryr Symbols.Asan.Sec.s_bss_pf70%Z 0x9f2b8 ].
               - unfold astat_sh in Ha. destruct Ha as [Ha|[Ha|[Ha|Ha]]].
                 + apply (ci_drv_sh' Symbols.Asan.Sec.s_rodata_p10a20 0x21020); [unfold drv_img_ranges; cbn; clear;
                   tauto | rewrite !shad_div;
                   unfold ASHOFF; lia | reflexivity].
                 + apply (ci_drv_sh' Symbols.Asan.s_crc_table 0x22960); [unfold drv_img_ranges; cbn; clear; tauto |
                   rewrite !shad_div;
                   unfold ASHOFF; lia | reflexivity].
                 + apply (ci_drv_sh' Symbols.Asan.Sec.s_rodata_p12680 0x22a00); [unfold drv_img_ranges; cbn; clear;
                   tauto | rewrite !shad_div;
                   unfold ASHOFF; lia | reflexivity].
                 + apply (ci_drv_sh' Symbols.Asan.Sec.s_asan_globals 0x9e348); [unfold drv_img_ranges; cbn; clear; tauto
                   | rewrite !shad_div;
                   unfold ASHOFF; lia | reflexivity]. }
      split. { destruct SE as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [|
        exact HR].
               eapply rw_cells_magree; [exact AG| exact Hc|]. intros a Ha. apply (ci_drv RSTDERR (RSTDERR + 232));
                 [unfold drv_img_ranges; cbn; clear; tauto| cbn in Ha; lia]. }
      split. { eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. apply (ci_drv
        Symbols.Asan.s___stack_chk_guard 0x5f49d8); [unfold
        drv_img_ranges; cbn; clear; tauto| unfold ssp_guard in Ha; cbn in Ha; lia]. }
      split. { unfold atrun_cells0 in *. destruct TR as (TR & TI & TX & (cdt & thr & sec & tm1 & TL)). split.
                 - eapply rw_cells_magree; [exact AG| exact TR| intros a Ha; apply (ci_drv
                   Symbols.Asan.s_target_run_initialized 0x5d4070); [unfold
                   drv_img_ranges; cbn; clear; tauto| unfold AINIT_FLAG in Ha; cbn in Ha; lia]].
                 - split. { eapply rw_cells_magree; [exact AG| exact TI| intros a Ha; apply (ci_drv
                   Symbols.Asan.s_target_run_initialized 0x5d4070);
                   [unfold drv_img_ranges; cbn; clear; tauto| unfold AAEF_INCB in Ha; cbn in Ha; lia]]. }
                   split. { eapply atx_cells1w_agree; [exact AG| | exact TX]. intros a Ha. apply (ci_drv
                     Symbols.Asan.s_finished_atexit
                     0x5f4c00); [unfold drv_img_ranges; cbn; clear; tauto| unfold atx_addrA, AATX, AATX_N in Ha; lia]. }
                   exists cdt, thr, sec, tm1. eapply rw_cells_magree; [exact AG| exact TL| intros a Ha; apply (ci_drv
                     Symbols.Asan.s___libc 0x5f4c30); [unfold drv_img_ranges; cbn; clear; tauto| unfold ALIBC in Ha; cbn
                       in Ha;
                     lia]]. }
      split.
      { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha.
        destruct (Z.lt_ge_cases a 0x7fffc52c);
          [ apply (ci_drv_sh Symbols.Asan.s_crc_table 0x22960); [unfold drv_img_ranges; cbn; clear; tauto| rewrite
            !shad_div; unfold
            ASHOFF; lia| reflexivity| reflexivity]
          | apply (ci_drv_sh Symbols.Asan.Sec.s_rodata_p12680 0x22a00); [unfold drv_img_ranges; cbn; clear; tauto|
            rewrite !shad_div; unfold
            ASHOFF; lia| reflexivity| reflexivity] ]. }
      split. { eapply rodata_sh0_magree; [exact AG| | exact ROD]. intros a Ha. apply (ci_drv_sh 0x10000 0x20cc0); [left;
        reflexivity| exact Ha| reflexivity| reflexivity]. }
      split. { eapply rclean_magree; [exact AG| | exact RCS]. intros a Ha. destruct RCS as [(_ & HL64 & _) _]. unfold
        hull64 in HL64.
               apply (stack_sh_dcli (r_rlo RSTK) (r_rhi RSTK)); [atop_facts; lia| lia| exact Ha]. }
      split. { eapply rclean_magree; [exact AG| | exact RCB]. intros a Ha. unfold RBstdout in Ha. cbn [r_rlo r_rhi] in
        Ha.
               apply (ci_drv_sh Symbols.Asan.s_ofl_lock 0x5f54d0); [unfold drv_img_ranges; cbn; clear; tauto| |
                 reflexivity
                 | reflexivity].
               rewrite !shad_div in *. unfold ASHOFF in *. lia. }
      split. { eapply rclean_magree; [exact AG| | exact RSG]. intros a Ha. unfold RSTG in Ha. cbn [r_rlo r_rhi] in Ha.
               apply (ci_drv_sh 0x5c4040 0x5d4080); [unfold drv_img_ranges; cbn; clear; tauto| | reflexivity
                 | reflexivity].
               rewrite !shad_div in *. unfold ASHOFF in *. lia. }
      split. { exists errv. eapply rw_cells_magree; [exact AG| exact ERR|]. intros a' Ha'. rewrite errno_addr_ATP in
        Ha'. cbn in Ha'.
               apply (ci_drv 0x5d48e8 0x5d48f0); [unfold drv_img_ranges; cbn; clear; tauto| lia]. }
      eapply stdout_file_magree; [exact AG| | exact SOF]. intros a [Ha|Ha].
      - apply (ci_drv RSTDOUT (RSTDOUT + 232)); [unfold drv_img_ranges; cbn; clear; tauto| exact Ha].
      - apply (ci_drv Symbols.Asan.s_ofl_lock 0x5f54d0); [unfold drv_img_ranges; cbn; clear; tauto| cbn in Ha |- *;
        lia].
    Qed.
    Lemma astring_after_dpost : forall P str slack r, astring m P str slack r -> astring m' P str slack r.
    Proof using rc AI usp USP16 USPLO USPHI LB m m' HP HS. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @USP16; @USPLO;
      @USPHI; @LB; @m; @m'; @HP; @HS; @AG; @DRV_CI]).
      intros P str slack r AS. eapply astring_magree; [exact AG| | | exact AS].
      - intros a Ha. apply stack_dcli. lia.
      - intros a Ha. pose proof geo as (G1 & _). apply (stack_sh_dcli (usp + -128) (2^47)); [atop_facts; lia| unfold KEND; lia| exact Ha].
    Qed.
  End AfterCallee.
  Definition WOKb (hi : Z) (iv : Z * Z) : Prop :=
    (ALO <= fst iv /\ snd iv <= hi)
    \/ (fst iv = 0x5d48ec /\ snd iv = 0x5d48f0)
    \/ (fst iv = RSTDERR /\ snd iv = RSTDERR + 232)
    \/ ablk (fst iv) (snd iv)
    \/ (ASTAGE <= fst iv /\ snd iv <= ASTAGE + 65536).
  Definition WOK : Z * Z -> Prop := WOKb (usp + -128).
  Lemma WOKb_outside : forall hi W a, ALO <= hi -> Forall (WOKb hi) W ->
    (hi <= a
     \/ (a < 0x5f7000 /\ ~ (0x5d48ec <= a < 0x5d48f0) /\ ~ (RSTDERR <= a < RSTDERR + 232) /\ ~
       (Symbols.Asan.s_read_stage <= a < 0x5d4050))
     \/ (0x7fff7000 <= a < 0x10007fff8000)) -> outside W a.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @AG; @HP; @DRV_CI;
    @AI]).
    pose proof geo as (G1 & G2 & G3 & _). unfold KHIGH in *. atop_facts.
    intros hi. induction W as [|[lo1 hi1] W IH]; intros a Hhi HW Ha; cbn; [exact I|].
    inversion HW as [|x l H1 H2]; subst. split; [| apply IH; assumption].
    unfold WOKb, ablk, ASTAGE, AIMG_HI, KLS in H1. cbn [fst snd] in H1. lia.
  Qed.
  Lemma WOK_outside : forall W a, Forall WOK W ->
    (usp + -128 <= a
     \/ (a < 0x5f7000 /\ ~ (0x5d48ec <= a < 0x5d48f0) /\ ~ (RSTDERR <= a < RSTDERR + 232) /\ ~
       (Symbols.Asan.s_read_stage <= a < 0x5d4050))
     \/ (0x7fff7000 <= a < 0x10007fff8000)) -> outside W a.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @AG; @HP; @DRV_CI;
    @AI]). intros W a HW Ha. pose proof geo as (_ & G2 & _). eapply WOKb_outside; [| exact HW| exact Ha]. lia. Qed.
  Lemma WOKb_appW : forall hi W, hi <= usp + 24 -> Forall (WOKb hi) W -> appW W.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @AG; @HP; @DRV_CI;
    @AI]).
    pose proof geo as (G1 & G2 & G3 & _). unfold KHIGH in G3. atop_facts. intros hi W Hhi.
    induction W as [|[lo1 hi1] W IH]; intros HW; [apply Forall_nil|]. inversion HW as [|x l H1 H2]; subst.
    constructor; [| apply IH; exact H2]. unfold WOKb, ablk, ASTAGE, AIMG_HI, KLS, KHIGH in H1. cbn [fst snd] in H1 |- *. unfold KLOW, KHIGH. lia.
  Qed.
  Lemma ABASE_of_parts : forall hi W m m' so, ALO <= hi <= usp + 24 -> Forall (WOKb hi) W -> munch W m m' -> wmono asegs m m' ->
    ASTAT m -> rw_cells asegs m ssp_guard [C8 canary] -> atrun_cells0 m -> harness_invA m -> rodata_sh0 m ->
    rclean m RSTK -> rclean m RBstdout -> rclean m RSTG -> stdout_file m so ->
    stk asegs m' ALO (usp + -128) -> mem_inv asegs m' -> AMFRAME m' -> stderr_wfile0 m' ->
    (exists errv, rw_cells asegs m' (errno_addr (Z_to_bv 64 ATP)) [C4 errv]) ->
    ABASE so m'.
  Proof using rc usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary. ltac2:(PinC.pin_clear [@rc; @usp;
    @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @J8; @RSTK; @USP16; @USPLO; @USPHI; @canary; @m; @m'; @AG; @HP;
    @DRV_CI; @AI]).
    intros hi W m m' so Hhi HW MU WM AS GU TR HI ROD RCS RCB RSG SOF ST' MI' FR' SE' ERR'.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof (magree_of_munch asegs _ _ _ MU WM) as AG. pose proof (WOKb_appW hi W ltac:(lia) HW) as AW.
    assert (OUT : forall a, (hi <= a \/ (a < 0x5f7000 /\ ~ (0x5d48ec <= a < 0x5d48f0) /\ ~ (RSTDERR <= a < RSTDERR +
      232) /\ ~ (Symbols.Asan.s_read_stage <= a < 0x5d4050))
                             \/ (0x7fff7000 <= a < 0x10007fff8000)) ->
                            (fun x => outside W x) a) by (intros a Ha; eapply WOKb_outside; [| eassumption| exact Ha]; lia).
    split; [exact ST'|]. split; [exact MI'|]. split; [exact FR'|].
    split. { eapply ASTAT_agree; [exact AG| | exact AS]. intros a Ha. apply OUT. right.
             unfold astat_addr, astat_app, astat_sh in Ha. rewrite ?shad_div in Ha. unfold ASHOFF in Ha. lia. }
    split; [exact SE'|].
    split. { eapply rw_cells_magree; [exact AG| exact GU| intros a Ha; apply OUT; unfold ssp_guard in Ha; cbn in Ha; lia]. }
    split. { unfold atrun_cells0 in *. destruct TR as (TR & TI & TX & (cdt & thr & sec & tm1 & TL)). split; [eapply rw_cells_magree; [exact AG| exact TR| intros a Ha; apply OUT; unfold AINIT_FLAG in Ha; cbn in Ha; lia]|].
             split; [eapply rw_cells_magree; [exact AG| exact TI| intros a Ha; apply OUT; unfold AAEF_INCB in Ha; cbn in Ha; lia]|].
             split; [eapply atx_cells1w_agree; [exact AG| | exact TX]; intros a Ha; apply OUT; unfold atx_addrA, AATX, AATX_N in Ha; lia|].
             exists cdt, thr, sec, tm1. eapply rw_cells_magree; [exact AG| exact TL| intros a Ha; apply OUT; unfold ALIBC in Ha; cbn in Ha; lia]. }
    split. { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha. apply OUT. lia. }
    split; [eapply rodata_sh0_frame; [exact ROD| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCS| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCB| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RSG| exact MU| exact WM| exact AW]|]. split; [exact ERR'|].
    eapply stdout_file_magree; [exact AG| | exact SOF]. intros a Ha. apply OUT. cbn in Ha. lia.
  Qed.
  Lemma ABASE_munch : forall W m m' so, ABASE so m -> Forall WOK W -> munch W m m' -> wmono asegs m m' ->
    mem_inv asegs m' -> stk asegs m' ALO (usp + -128) -> stderr_wfile0 m' ->
    (exists errv, rw_cells asegs m' (errno_addr (Z_to_bv 64 ATP)) [C4 errv]) ->
    ABASE so m'.
  Proof using rc usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary. ltac2:(PinC.pin_clear [@rc; @usp;
    @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @J8; @RSTK; @USP16; @USPLO; @USPHI; @canary; @m; @m'; @AG; @HP;
    @DRV_CI; @AI]).
    intros W m m' so (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & ERR & SOF) HW MU WM MI' ST' SE' ERR'.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    eapply (ABASE_of_parts (usp + -128)); try eassumption; [lia|].
    unfold AMFRAME in *. eapply rw_cells_magree; [eapply magree_of_munch; [exact MU| exact WM]| exact FR|].
    intros a Ha. apply WOK_outside; [exact HW|]. cbn in Ha. lia.
  Qed.
  Lemma astring_munch : forall hi W m m' P str slack r, ALO <= hi <= usp + 24 -> Forall (WOKb hi) W -> munch W m m' -> wmono asegs m m' ->
    astring m P str slack r -> astring m' P str slack r.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @m; @m'; @AG; @HP;
    @DRV_CI; @AI]).
    intros hi W m m' P str slack r Hhi HW MU WM AS. pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof (astring_facts _ _ _ _ _ AS) as (F1 & _).
    destruct AS as (BY & HF & SL & LEN & LO & RC & IR & RLO). pose proof (magree_of_munch asegs _ _ _ MU WM) as AG.
    pose proof (bytes_at_bound _ _ _ _ BY) as B. rewrite length_app, zb_length in B. cbn [length] in B.
    pose proof (rclean_shclean _ _ RC) as (_ & HUL & _). unfold hull64, KEND in HUL. unfold inreg in IR.
    unfold astring. repeat match goal with |- _ /\ _ => split end; try assumption.
    - eapply bytes_at_magree; [exact AG | exact BY |]. intros a Ha. rewrite length_app, zb_length in Ha. cbn [length] in Ha.
      eapply WOKb_outside; [| exact HW|]; unfold zlength, KHIGH in *; lia.
    - eapply rclean_magree; [exact AG | | exact RC]. intros a Ha. eapply WOKb_outside; [| exact HW|]; [lia|]. right; right.
      rewrite !shad_div in Ha. unfold ASHOFF in Ha. unfold KHIGH, KEND in *. atop_facts. Z.div_mod_to_equations. lia.
  Qed.
  Lemma exit_relro_of_aheap : forall L RNG st LB m, AHEAP AI L RNG st LB m ->
       rw_cells asegs m 0x9a440 [C8 (Z_to_bv 64 Symbols.Asan.s__ZL7preinit); C8 (Z_to_bv 64
         Symbols.Asan.Sec.s_fini_array)]
    /\ rw_cells asegs m Symbols.Asan.Sec.s_fini_array [C8 (Z_to_bv 64 Symbols.Asan.s_asan_module_dtor); C8 (Z_to_bv 64
      Symbols.Asan.s___do_fini)]
    /\ rw_cells asegs m 0x99758 [C8 (Z_to_bv 64 Symbols.Asan.s___cxa_finalize); C8 (Z_to_bv 64 0)]
    /\ rw_cells asegs m 0x9a400 [C8 (Z_to_bv 64 Symbols.Asan.Sec.s_asan_globals); C8 (Z_to_bv 64 0x9e330)]
    /\ rw_cells asegs m Symbols.Asan.Sec.s_got_p80 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN14__interception11real_memsetE)]
    /\ rw_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)].
  Proof using rc AI usp. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @LB; @m; @AG; @HP; @DRV_CI]).
    intros L RNG st LB m AH. unfold got_ssp, ssp_guard.
    Ltac relro_tac AH bs :=
      eapply rw_cells_recast;
      [ apply (rw_cells_image0 asegs _ _ bs);
        [ intros a Ha; rewrite <- (Z_to_bv_bv_unsigned a); apply (AI_relro AI _ _ _ _ _ AH); rewrite ?length_app, ?length_le8 in Ha; unfold ARELRO_LO, ARELRO_HI; lia
        | vm_compute; reflexivity | lia | rewrite ?length_app, ?length_le8; lia ]
      | cbn; repeat split; exact I | reflexivity | reflexivity ].
    split; [relro_tac AH (le8 (Z_to_bv 64 Symbols.Asan.s__ZL7preinit) ++ le8 (Z_to_bv 64
      Symbols.Asan.Sec.s_fini_array))|].
    split; [relro_tac AH (le8 (Z_to_bv 64 Symbols.Asan.s_asan_module_dtor) ++ le8 (Z_to_bv 64
      Symbols.Asan.s___do_fini))|].
    split; [relro_tac AH (le8 (Z_to_bv 64 Symbols.Asan.s___cxa_finalize) ++ le8 (Z_to_bv 64 0))|].
    split; [relro_tac AH (le8 (Z_to_bv 64 Symbols.Asan.Sec.s_asan_globals) ++ le8 (Z_to_bv 64 0x9e330))|].
    split; [relro_tac AH (le8 (Z_to_bv 64 Symbols.Asan.s__ZN14__interception11real_memsetE))| relro_tac AH (le8 (Z_to_bv
      64 Symbols.Asan.s___stack_chk_guard))].
  Qed.
  Lemma mdtor_rt_of_aheap : forall L RNG st LB m, AHEAP AI L RNG st LB m -> rw_cells asegs m
    Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 [C4 (Z_to_bv 64 1)] -> mdtor_rt m.
  Proof using rc AI usp. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @LB; @m; @AG; @HP; @DRV_CI]).
    intros L RNG st LB m AH RG. pose proof (AI_rtcells AI _ _ _ _ _ AH) as RT. unfold artcells in RT. decompose [and] RT.
    destruct (exit_relro_of_aheap _ _ _ _ _ AH) as (_ & _ & _ & _ & X5 & _).
    unfold mdtor_rt. repeat match goal with |- _ /\ _ => split end; try assumption.
  Qed.
  Lemma aat_exit_intro : forall (code : Z) (s : APS) L (LB : list ablock) (SP : Z) RNG
      (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem),
    stk asegs m ALO SP -> ALO <= SP - 48 - MDTOR_DEPTH -> usp + -128 <= SP <= usp ->
    ASTAT m -> atx_exit m -> AHEAP AI L RNG (aps_m s) LB m -> stdout_file m (aps_so s) -> stderr_file m -> rw_cells asegs m ssp_guard [C8 canary] ->
    mem_inv asegs m -> 0 < TID < 4194304 ->
    rng RNG ALO (usp - ALO) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng0 RNG ->
    aat_exit code s RNG (MS (mkR ra (Z_to_bv 64 SP) (Z_to_bv 64 Symbols.Asan.Sec.s_rodata_p520) (Z_to_bv 64 ATP) t0 t1
      t2 s0 s1 (Z_to_bv 64 code) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (Z_to_bv 64 AEXIT_PC) fc None m (seg_rom asegs)).
  Proof using rc AI usp TID USP16 USPLO USPHI canary. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @TID; @USP16; @USPLO;
    @USPHI; @canary; @m; @AG; @HP; @DRV_CI]).
    intros until m. intros ST LOS SPR AS ATX AH SOF SEF GU MI HT RSTK' RIMG RIMSH RG0.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof AS as (A1 & A2 & (cdt & thr & sec & tm1 & A3) & A11 & A12 & [dso A13] & A14 & A15 & A15' & A16 & A17
                      & D1 & D2 & D3 & GD0 & GD1 & GD2 & GD3 & GD4 & GD5 & GD6 & GD7 & GD8 & GD9 & GD10 & GD11 & SH0 & SH1 & SH2 & SH3 & SH4 & SH5 & SH6 & SH7 & SH8 & SH9 & SH10 & SH11 & SH12).
    destruct (exit_relro_of_aheap _ _ _ _ _ AH) as (X1 & X2 & X3 & X4 & X5 & X6).
    pose proof (mdtor_rt_of_aheap _ _ _ _ _ AH D1) as RT.
    unfold aat_exit. do 33 eexists. exists m, ALO, TID, cdt, thr, sec, tm1, dso, canary.
    split; [reflexivity|]. rewrite !unsigned_lit by lia.
    split. { unfold mdtor_pre. repeat match goal with |- _ /\ _ => split end; try assumption; eexists; eassumption. }
    repeat match goal with |- _ /\ _ => split end; try assumption; try reflexivity; try lia.
    - eapply rng_sub'; [exact RSTK'| lia].
    - unfold MDTOR_W. repeat (apply Forall_cons; [cbn [fst snd]|]); [..| apply Forall_nil].
      all: first [ eapply rng_sub'; [exact RIMG| lia] | eapply rng_sub'; [exact RIMSH| lia] ].
  Qed.
  Lemma amain_return : forall (code : Z) (s : APS) L (LB : list ablock) RNG
      (x1 t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : amem),
    AMFRAME m -> stk asegs m ALO (usp + -128) -> ASTAT m -> atx_exit m -> AHEAP AI L RNG (aps_m s) LB m ->
    stdout_file m (aps_so s) -> stderr_file m -> rw_cells asegs m ssp_guard [C8 canary] -> mem_inv asegs m -> 0 < TID < 4194304 ->
    rng RNG ALO (usp - ALO) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng0 RNG ->
    evtF asegs RNG (aat_exit code s RNG)
      (MS (mkR x1 (Z_to_bv 64 (usp + -128)) (Z_to_bv 64 Symbols.Asan.Sec.s_rodata_p520) (Z_to_bv 64 ATP) t0 t1 t2
        (Z_to_bv 64 code) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.Asan.s_main_p1fc) fc None m (seg_rom asegs)).
  Proof using rc AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 USP16 USPLO USPHI canary. ltac2:(PinC.pin_clear [@rc; @AI; @usp;
    @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @J8; @USP16; @USPLO; @USPHI; @canary; @m; @AG; @HP; @DRV_CI]).
    intros until m. intros FR ST AS ATX AH SOF SEF GU MI HT RSTK' RIMG RIMSH RG0.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    unfold AMFRAME, ASTAGE2_RET in FR.
    do 11 zstep. release_frame FR ST (usp + -48). zstep.
    replace (ret_pc (Z_to_bv 64 Symbols.Asan.s_libc_start_main_stage2_p44)) with (Z_to_bv 64
      Symbols.Asan.s_libc_start_main_stage2_p44) by (symmetry; rpc).
    zstep.
    apply evtF_done. unfold AEXIT_PC.
    eapply aat_exit_intro; first [eassumption | lia | unfold MDTOR_DEPTH; lia].
  Qed.
  Lemma aexit2_tail : forall (s : APS) L (LB : list ablock) RNG
      (x1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : amem),
    stk asegs m ALO (usp + -128) -> ASTAT m -> atx_exit m -> AHEAP AI L RNG (aps_m s) LB m ->
    stdout_file m (aps_so s) -> stderr_file m -> rw_cells asegs m ssp_guard [C8 canary] -> mem_inv asegs m -> 0 < TID < 4194304 ->
    rng RNG ALO (usp - ALO) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng0 RNG ->
    evtF asegs RNG (aat_exit 2 s RNG)
      (MS (mkR x1 (Z_to_bv 64 (usp + -128)) (Z_to_bv 64 Symbols.Asan.Sec.s_rodata_p520) (Z_to_bv 64 ATP) t0 t1 t2 s0 s1
        a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x802fc) fc None m (seg_rom asegs)).
  Proof using rc AI usp TID USP16 USPLO USPHI canary. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @TID; @USP16; @USPLO;
    @USPHI; @canary; @m; @AG; @HP; @DRV_CI]).
    intros until m. intros ST AS ATX AH SOF SEF GU MI HT RSTK' RIMG RIMSH RG0.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    zstep. zstep.
    apply evtF_done. unfold AEXIT_PC.
    eapply aat_exit_intro; first [eassumption | lia | unfold MDTOR_DEPTH; lia].
  Qed.
End CTX.
End CANSEC1.
End AD_ctx.
Module F_fwrite.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
Import AsanStatementsAndOutput.F_printf_iface.
Import C7_2.F_stdio_write C7_2.F_fwritex_gen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_iface StdioFiles
  Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import MonadF.
Import C7_2.MonadF.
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
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt P2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Section CANSEC2.
Context {rc : runConstT}.
Lemma fwrite_code_A : CodeAt.code_ok asegs Symbols.Asan.s_fwrite
  (P2.fwrite_items Symbols.Asan.s___lockfile Symbols.Asan.s___fwritex Symbols.Asan.s___unlockfile).
Proof using . apply CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.

Theorem fwrite_diag_proof {St : Type} : @fwrite_diag_stmt St.
Proof using .
  exact (P2.fwrite_diag_w (St := St) asegs 0x10000 0x5f7000 Symbols.Asan.s_fwrite Symbols.Asan.s___lockfile
    Symbols.Asan.s___unlockfile Symbols.Asan.s___fwritex Symbols.Asan.s___towrite
    Symbols.Asan.s___interceptor_trampoline_memcpy Symbols.Asan.s___stdio_close Symbols.Asan.s___stdio_seek
    Symbols.Asan.s___stdio_write Symbols.Asan.s___stderr_FILE got_ssp ssp_guard Symbols.Asan.s_ofl_lock
    (proj1 fwrite_code_A) (proj2 fwrite_code_A) (proj1 C7_2.F_fwritex_gen.fwritex_code_A) (proj2
      C7_2.F_fwritex_gen.fwritex_code_A)
    ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
    ltac:(split; apply Z.leb_le; reflexivity) eq_refl eq_refl ltac:(split; apply Z.leb_le; reflexivity)
    (@AsanW.MonadF.implAM_post_evt) (fun St' => stdio_write_spec (St := St'))).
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import F_syscalls.
Import C7_2.F_syscalls.
Import AsanStatementsAndOutput.F_printf_iface.
Import C7_2.F_stdio_write C7_2.F_fwritex_gen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import StdioFiles Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import Stdio_kit.
Import C7_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg MonadF.
Import C7_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import RtCells.
Import C7_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow SysStepF.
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
  change asegs with asegs in *.
  destruct SSP as [GOT GUARD]. change asegs with asegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : length (zb bs) = length bs) by apply zb_length.
  pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LR : 0 <= zlength rest) by (unfold zlength; lia).
  assert (LS : 0 <= zlength bs) by (unfold zlength; lia).
  unfold zlength in *.
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  assert (SAFE : forall wpos l, B <= wpos -> 0 <= l -> ashsafe [(646456 + 40, 646456 + 48); (wpos, wpos + l)]).
  { intros wpos l H1 H2. unfold ashsafe; cbn [disjoint_from]. unfold GLOBALS_TOP in *. repeat split; lia. }
  assert (APW : forall wpos l, B <= wpos -> 0 <= l -> wpos + l <= B + 80 -> appW [(646456 + 40, 646456 + 48); (wpos, wpos + l)]).
  { intros wpos l H1 H2 H3. pose proof (shclean_app_blk _ _ _ _ _ SH2) as AB. unfold app_blk in AB.
    apply appW_cons; [left; cbn; unfold KLOW; lia|]. apply appW_cons; [cbn [fst snd]; unfold KLOW, KHIGH in *; lia|]. apply appW_nil. }
  pose proof BUF as BUF0.
  apply (rw_cells_split_CB asegs _ _ [] 80 (zb buf ++ rest) [] [length buf; 80 - length buf]%nat) in BUF; [| cbn; unfold zlength in *; lia].
  cbn [mk_CB_cells app] in BUF.
  rewrite firstn_app, zb_length, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 in BUF by (rewrite zb_length; lia).
  rewrite skipn_app, zb_length, Nat.sub_diag, skipn_O, skipn_all2 in BUF by (rewrite zb_length; lia). cbn [app] in BUF.
  apply (proj1 (rw_cells_app asegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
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
    transport_after_call asegs m m1 MU1 WM1.
    unfold INTERNAL_BUFSIZ. cbv beta iota zeta. match goal with |- context [if ?c then _ else _] => replace c with true by (symmetry; exact CMP) end. cbv beta iota zeta.
    eapply implF_ebind.
    { eapply (stdio_write_spec (St:=St) RNG) with (B := B) (fd := 2) (Fp := 646456) (buf := buf) (s := bs) (S := S) (lo := lo) (canary := canary)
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
    pose proof (rw_cells_transport asegs _ m1 m2 _ _ BUF0 MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport asegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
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
        (Fp := 646456) (wend := B + 80) (wpos := B + Z.of_nat (length buf)) (junk := rest)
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
    assert (GOT2 : rw_cells asegs m2 631824 [C8 (Z_to_bv 64 6244816)]).
    { eapply (rw_cells_transport asegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
    assert (GUARD2 : rw_cells asegs m2 6244816 [C8 canary]).
    { eapply (rw_cells_transport asegs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
    assert (BUFa2 : rw_cells asegs m2 B [CB (length buf) (zb buf)]).
    { eapply (rw_cells_transport asegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
    split.
    {
      exists flags, mode, tail, (skipn (length (zb bs)) rest). cbn [fst].
      split. { unfold zlength. rewrite length_app, Nat2Z.inj_add, Z.add_assoc. exact FC2. }
      split; [exact FL32|]. split; [exact FL8|].
      split.
      {
        assert (J : rw_cells asegs m2 B ([] ++ [CB (length buf) (zb buf); CB (length (zb bs)) (zb bs); CB (80 - length buf - length (zb bs))%nat (skipn (length (zb bs)) rest)] ++ [])).
        { cbn [app]. apply (proj2 (rw_cells_app asegs _ _ [_] _)); split; [exact BUFa2|].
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
