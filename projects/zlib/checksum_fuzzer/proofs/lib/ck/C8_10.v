(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: AD_target_run.v (release lines
   27-35, 86, 88-98, 104, 143-146, 148-152, 154-158, 160-161, 163-165, 167-173, 175-185, 187-190, 192-197, 199-208,
   210-211, 213-217, 219-265, 277-294, 296-328, 330-341, 344-387, 389-424, 426-438, 440-471, 473-624, 626-642, 644, 646,
   648-715, 717-719, 721-722, 724-727, 729-747, 749-755, 757-977, 980-1000; addresses written as Symbols names),
   AD_diag.v (release lines 50-53, 58-68, 70-84, 86-156, 159-163, 169-181, 183-255, 257-273, 275-288, 290-378, 380-431),
   AD_main_A.v (release lines 31-33, 38, 61-63, 65-69, 72-76, 78-85, 87-89, 91-92, 94-95, 97-109, 111-120, 122-133,
   136-150, 152-168, 170-176, 178-219, 221-233, 235-248, 250-301; addresses written as Symbols names), AD_main_B1.v
   (release lines 31-33, 38-39, 41-47, 49-61, 65, 92, 94-96, 107-109, 111, 113-117, 119, 121-122, 124-131, 133-139,
   141-146, 148-158, 160-169, 171-183, 185-224; addresses written as Symbols names), AD_main_B2.v (release lines 31-33,
   38-44, 46-58, 60-69, 73, 96, 98, 100, 102-104, 115-117, 120, 123, 128-332, 334-358; addresses written as Symbols
   names), AD_main_B3.v (release lines 31-33, 39-45, 47-53, 55-61, 65, 88, 90, 92-96, 107-109, 111-115, 118-132,
   134-150, 152-164, 166-343, 345-377, 379-383, 385-396; addresses written as Symbols names), AD_main_B4.v (release
   lines 32-34, 43, 66, 68, 70, 72-74, 85-87, 89-90, 93, 95-96, 99-105, 107-111, 113-263; addresses written as Symbols
   names), AD_main_C.v (release lines 31-33, 40-41, 43-51, 53-91, 93-112, 117, 140, 142, 144, 146-148, 163-165, 168,
   170-176, 178-189, 191-195, 197-201, 203-205, 207-213, 215-279, 281-370; addresses written as Symbols names),
   AD_main_D.v (release lines 31-33, 36-38, 42, 70-72, 90, 94-96, 98-100, 102-105, 107-109, 113-143, 146-187, 189-252;
   addresses written as Symbols names), PrimaryShadow0.v (release lines 14-36, 39, 41-86), RT_stubs.v (release lines
   20-21, 23-26, 28-29, 36-37, 48-63), F_ammap.v (release lines 21, 23, 26-32, 35-44, 46-47, 49-63, 65-79, 81-89,
   91-191; addresses written as Symbols names), F_aalloc2s.v (release lines 27-35, 89-94, 98-141, 143, 145-149, 159-166,
   168-175, 177-181, 187-190, 192-211, 213-579); in the 13 modules made from release files, these sentences that the
   release texts do not have: 65 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run
   the hypothesis selection of ZArithSel (a Require of ZArithSel in all 13 modules); 37 Local redefinitions that set the
   tactic hooks addr_diff, is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store, mem_after_store_opt, step_core,
   transport_after_call, transport_chunks, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies,
   copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 17 other Local redefinitions, of solve_load,
   transport_chunks, zify_convert_to_euclidean_division_equations_flag and zstep, each with the body that a release file
   gives that tactic (5 of them with names in the body written with a longer module path in front, for example
   solve_load_base as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base);
   2 release sentences in which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of
   them Local redefinitions); Proof using lines on 102 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which
   clears from the proof's context the section variables that its list does not name, but not one that the goal depends
   on, nor a section Let whose hypotheses all stay; in 1 sentence besides the Local redefinitions, a name written with a
   longer module path in front (AF_atexit_proof.atexit_guard_proofA as C8_2.AF_atexit_proof.atexit_guard_proofA); in
   those modules, besides the Requires of ZArithSel, 273 Require, Import and Export sentences that the release texts do
   not have (100 Import sentences of modules of the merged ck/ files (for example Import C8_2.RtCells); 99 release
   sentences with some of their names only; 72 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 1 release sentence (whole, or with only
   some of its names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written asan_agrees_alloc_forced_only.AsanW;
   1 other (From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
   ACanary APoisonR_iface)), in place of 84 of theirs; in the 13 modules made from release files, against the release
   texts, leaving out changes only of white space or of these kinds (Require, Import and Export sentences; numbers
   written as Symbols names; names written with a longer module path; module paths of
   asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines; pin_clear
   steps; and Local redefinitions of tactics): 17 new or changed proofs, in the modules AD_target_run, AD_main_A,
   AD_main_B1, AD_main_B2, AD_main_B3, AD_main_B4, AD_main_C and AD_main_D; besides the cited lines, the modules with
   cited lines copy word for word these lines of the same release files (each release line counted once): 75 lines of
   Require and Import sentences; 272 lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 15
   lines of Let definitions; 13 lines of Unset sentences; 22 lines of Open Scope sentences; and 197 lines of Ltac
   definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 13 release lines whose
   only change is white space (line breaks or indentation), 38 whose only change, apart from white space, is that
   numbers are written as Symbols names, and 73 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (71 lines of Require
   sentences and 2 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 32 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 13 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require BothWalks.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.

Module AD_target_run.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image
  MachineStepsAndNumberGoals SysStep ITree Nodes Decode Arr FP MonadX Bytes InitMem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP MonadX Bytes InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps F_fmt_fp_lib Printf_fmts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver ProgramModel AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndWalkKit.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Strnlen_iface
  BothStatementsAndOutput.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Strnlen_iface
  BothStatementsAndOutput.F_printf_iface.
Import C8_2.I_memcpy.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BothOutputAndExit.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface C8_3.AD_kit BothWalks.C8_9.AD_emit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Local Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof. induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto]. Qed.
Local Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof.
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Local Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ]; Stdlib.micromega.Lia.lia.
Local Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Local Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; first [left; fp_cheap8 | right; fp_find8c | right; fp_find8] | ]); apply Forall_nil.
Local Ltac transport_after_call segs m m' MU WM ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  sf_hide_poison;
  (repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                [ first [ fp_cover8
                        | unfold sub_fp; cbn [outside]; intros; Zify.zify; xlia zchecker
                        | unfold sub_fp; cbn [outside]; sf_unhide; zify_prune_plain; intros; Zify.zify; xlia zchecker
                        | unfold sub_fp; cbn [outside]; intros; tslia ]
                | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end);
  transport_call_extra segs W m m' MU WM;
  sf_unhide.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
Notation wz := (Z_to_bv 64).
Lemma bad_test : forall r, -2^31 <= r < 2^31 ->
  negb (bv_ltu (Z_to_bv 64 (bv_swrap 32 (Z.land r 18446744073709551615 + -1))) (Z_to_bv 64 (-2))) = ((r =? 0) || (r =? -1))%bool.
Proof.
  intros r Hr. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64)%Z with 18446744073709551616%Z. change (2 ^ Z.of_N 32)%Z with 4294967296%Z.
  change (4294967296 / 2)%Z with 2147483648%Z. change (2^64) with 18446744073709551616.
  destruct (Z.eqb_spec r 0) as [->|N0]; [vm_compute; reflexivity|].
  destruct (Z.eqb_spec r (-1)) as [->|N1]; [vm_compute; reflexivity|].
  cbn [orb]. apply Bool.negb_false_iff. apply Z.ltb_lt. Z.div_mod_to_equations. lia.
Qed.
Section CANSEC1.
Context {rc : runConstT}.
Section RUN.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Hypothesis ATEXIT : atexit_guard_specA_stmt.
  Let EMIT : emit_printf_stmtA := emit_printf_proofA HSTRN.
  Variables (L : alayout) (RNG00 : footprint) (rstk : region) (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m0 : amem)
            (LB : list ablock) (p : AsanCtrl.aptr) (A cap Lc : Z) (content : list Z) (lo : Z) (canary : word).
  Hypothesis INLB : In (HB p A cap) LB.
  Hypothesis HLBH : forall b, In b LB -> exists p' A' n', b = HB p' A' n'.
  Hypothesis FC : Forall (fun c => 0 <= c < 256) content.
  Hypothesis LC : zlength content <= cap.
  Hypothesis CAP : cap <= 2^26.
  Hypothesis L0 : 0 <= Lc.
  Hypothesis L6 : 6 + Lc <= zlength content.
  Hypothesis SP16 : bv_unsigned sp mod 16 = 0.
  Hypothesis SPG : bv_unsigned sp + 128 = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= lo.
  Hypothesis CEIL : ATOP <= lo.
  Hypothesis SPHI : bv_unsigned sp < 2^47.
  Hypothesis LO : lo <= bv_unsigned sp - ATARGET_RUN_STACK.
  Hypothesis RSlo : r_lo rstk <= lo.
  Hypothesis RShi : bv_unsigned sp <= r_hi rstk.
  Hypothesis RSceil : ATOP <= r_rlo rstk.
  Hypothesis HUL : HU L.
  Hypothesis UM1 : In [AMALLOC_PC; Symbols.AsanUbsan.s_target_run_p64] (al_U L).
  Hypothesis UF1 : In [AFREE_PC; Symbols.AsanUbsan.s_target_run_pf8] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).
  Hypothesis HLB : forall b, In b LB -> 0x5f7000 <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Notation usp := (bv_unsigned sp).
  Notation tpv := (Z_to_bv 64 ATP).
  Notation SPF := (Z_to_bv 64 (bv_unsigned sp + -80)).
  Notation M2 := (Z_to_bv 64 (-2)).
  Definition plen : Z := zlength content - 6 - Lc.
  Definition PAY : Z := A + 6 + Lc.
  Definition payload : list Z := skipn (Z.to_nat (6 + Lc)) content.
  Definition cfg : Z := if 0 <? Lc then znth content 2 else 0.
  Definition calls : Z := 1 + Z.land cfg 3.
  Definition LBT (own : option (AsanCtrl.aptr * Z)) : list ablock :=
    match own with None => LB | Some (q, D) => HB q D plen :: LB end.
  Definition dptr (own : option (AsanCtrl.aptr * Z)) : Z := match own with None => AEMPTY | Some (_, D) => D end.
  Definition oreg (own : option (AsanCtrl.aptr * Z)) : Z := match own with None => 0 | Some (_, D) => D end.
  Definition omodel (own : option (AsanCtrl.aptr * Z)) : option AsanCtrl.aptr := match own with None => None | Some (q, _) => Some q end.
  Definition FRAME (m : amem) : Prop :=
    exists j0 : list byte, rw_cells bsegs m (usp + -80) [CB 8 j0; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Definition RNGS (RNG : footprint) : Prop :=
    rng RNG lo (usp + 128 - lo) /\ rng RNG lo (al_top L - lo) /\ rng_aimg RNG /\ rng_aimg_sh RNG /\ rng_fs L RNG
    /\ rrng RNG rstk /\ rrng RNG RFMT /\ rrng RNG RBstdout /\ fp_le RNG00 RNG.
  Lemma RNGS_mono : forall R R', fp_le R R' -> RNGS R -> RNGS R'.
  Proof using rng_fs rng_fs_mono L RNG00 rstk sp lo. ltac2:(PinC.pin_clear [@rng_fs; @rng_fs_mono; @L; @RNG00; @rstk;
    @sp; @lo; @m; @m']).
    intros R R' LE (G0 & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8). unfold RNGS, rrng in *.
    repeat match goal with |- _ /\ _ => split end; try (eapply rng_fp_le; [exact LE|]; assumption).
    - eapply rng_fs_mono; eauto.
    - eapply fp_le_trans; eauto.
  Qed.
  Definition BASE (c : Z) (st : APS) (m : amem) : Prop :=
    FRAME m /\ harness_invA m
    /\ rodata_sh0 m /\ rclean m rstk /\ rclean m RBstdout
    /\ mem_inv bsegs m /\ stk bsegs m lo (usp + -80)
    /\ stdout_file m (aps_so st) /\ aps_ok L st /\ rw_cells bsegs m ssp_guard [C8 canary]
    /\ rw_cells bsegs m AAEF_INCB [C1 (Z_to_bv 8 c)] /\ atx_cells2 m
    /\ adrv_pres AI LB usp m0 m.
  Definition INV0 (own : option (AsanCtrl.aptr * Z)) (st : APS) (m : amem) : Prop :=
    BASE 0 st m /\ bytes_at bsegs m (dptr own) (zbytes payload).
  Definition INV (own : option (AsanCtrl.aptr * Z)) (RNG : footprint) (st : APS) (m : amem) : Prop :=
    AHEAP AI L RNG (aps_m st) (LBT own) m /\ RNGS RNG /\ INV0 own st m.
  Notation DST own pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 rcw k b t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 SPF gp tpv t0 t1 t2 (wz plen) (wz (dptr own)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (oreg own)) rcw (wz AINIT_FLAG) (wz k) (wz b) M2 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).
  Definition RUNST0 (own : option (AsanCtrl.aptr * Z)) (pc : Z) (k : Z) (rcw : word) (b : Z) (RNG : footprint) (st : APS) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : amem),
      ms = DST own pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 rcw k b t3 t4 t5 t6 F fc m
      /\ frm0 fc /\ INV own RNG st m.
  Definition RUNST (own : option (AsanCtrl.aptr * Z)) (pc : Z) (k b : Z) (RNG : footprint) (st : APS) (ms : machine_state) : Prop :=
    (exists rcw, RUNST0 own pc k rcw b RNG st ms) /\ 0 <= b <= 1.
  Lemma facts : 0 <= plen /\ plen < 2^26 /\ zlength payload = plen /\ 0 <= cfg < 256 /\ 1 <= calls <= 4 /\ PAY = A + 6 + Lc.
  Proof using rc sp A cap Lc content FC LC CAP L0 L6. ltac2:(PinC.pin_clear [@rc; @sp; @A; @cap; @Lc; @content; @FC;
    @LC; @CAP; @L0; @L6; @m; @m']).
    unfold calls, cfg, plen, payload, PAY. unfold zlength in *. rewrite length_skipn.
    assert (CF : 0 <= (if 0 <? Lc then znth content 2 else 0) < 256).
    { destruct (0 <? Lc); [|lia]. unfold znth. destruct (Z.ltb_spec 2 0); [lia|].
      assert (LT : (Z.to_nat 2 < length content)%nat) by lia.
      pose proof (proj1 (Forall_forall _ _) FC _ (nth_In content 0 LT)) as X. cbn beta in X. lia. }
    pose proof (land3_range (if 0 <? Lc then znth content 2 else 0) ltac:(lia)).
    repeat split; lia.
  Qed.
  Lemma LO' : lo <= usp - 80 - AHARNESS_STACK.
  Proof using rc sp lo LO. ltac2:(PinC.pin_clear [@rc; @sp; @lo; @LO; @m; @m']). unfold ATARGET_RUN_STACK in LO. lia.
    Qed.
  Lemma geo : 0x10007fff8000 <= lo /\ 0x7fff7f800000 <= lo /\ lo <= usp - 80 - 16384 /\ 0 <= usp < 2^47 /\ usp mod 16 = 0.
  Proof using rc sp lo SP16 BOT CEIL SPHI LO. ltac2:(PinC.pin_clear [@rc; @sp; @lo; @SP16; @BOT; @CEIL; @SPHI; @LO; @m;
    @m']).
    pose proof LO' as L'. unfold AHARNESS_STACK in L'. pose proof CEIL as C. atop_facts.
    pose proof (bv_unsigned_in_range 64 sp). repeat split; try lia.
  Qed.
  Lemma trun_init : forall RNG (Q : machine_state -> Prop) (tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem),
    stk bsegs m lo usp -> mem_inv bsegs m -> atrun_cells0 m ->
    rw_cells bsegs m AGOT_FUZZ_INIT [C8 (wz AFUZZ_INIT)] ->
    rng RNG lo (usp + 128 - lo) -> rng_aimg RNG ->
    (forall (m' : amem) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
        FRAME m' -> stk bsegs m' lo (usp + -80) ->
        munch [(usp - 128, usp); (AINIT_FLAG, AINIT_FLAG + 1); (AATX, AATX + AATX_N)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
        rw_cells bsegs m' AINIT_FLAG [C1 (Z_to_bv 8 1)] -> rw_cells bsegs m' AAEF_INCB [C1 (Z_to_bv 8 0)] -> atx_cells2 m' ->
        evtF bsegs RNG Q (MS (mkR x1 SPF gp tp x5 x6 x7 a3 a2 (wz 0) x11 x12 x13 x14 x15 x16 x17
                                   a1 a0 (wz AINIT_FLAG) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                             F (Z_to_bv 64 0x80314) fc None m' (seg_rom bsegs))) ->
    evtF bsegs RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 ATARGET_RUN) fc None m (seg_rom bsegs)).
  Proof using rc ATEXIT ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo SP16 BOT CEIL SPHI LO. ltac2:(PinC.pin_clear
    [@rc; @ATEXIT; @ra; @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @lo; @SP16; @BOT; @CEIL;
    @SPHI; @LO; @m; @m']).
    intros until m. intros ST MI TR GFI RSTK RIMG K. pose proof geo as (G1 & G2 & G3 & G4 & G5).
    destruct TR as (PI & CB0 & (AX1 & F1 & A1) & (cdt & thr & sec & tm1 & LIBC)).
    unfold AINIT_FLAG, AGOT_FUZZ_INIT, AFUZZ_INIT, AAEF_INCB, ALIBC in *.
    pose proof (munch_refl [(usp - 128, usp); (AINIT_FLAG, AINIT_FLAG + 1); (AATX, AATX + AATX_N)] m) as MU. pose proof
      (wmono_refl bsegs m) as WM.
    pose proof (munch_refl [(usp - 128, usp); (AINIT_FLAG, AINIT_FLAG + 1)] m) as MU1.
    unfold AINIT_FLAG, AATX, AATX_N in MU. unfold AINIT_FLAG in MU1.
    assert (EATX : AATX = Symbols.AsanUbsan.s_finished_atexit) by reflexivity. assert (EATXN : AATX_N = 544) by
      reflexivity.
    unfold ATARGET_RUN. sort_lits.
    zstep. carve_frame 80%nat ST.
    do 9 zstep.
    do 8 zstep. if_cases K0; zify_cond K0; [| exfalso; lia]. clear K0.
    do 5 zstep.
    lazymatch type of MU1 with munch _ _ ?mx =>
      pose proof (atx_cells1_agree _ m mx (magree_of_munch bsegs _ _ _ MU1 WM) ltac:(intros a Ha; unfold atx_addrA in
        Ha; rewrite EATX, EATXN in Ha; cbn; lia) AX1) as AX1' end.
    clear MU1. let T := type of F1 in change T with (id T) in F1. let T := type of A1 in change T with (id T) in A1.
    call_sp (ATEXIT RNG);
      try first [ eassumption
                | unfold AAEF_GUARD; reflexivity
                | lia
                | eapply rng_sub'; [exact RSTK | lia] ].
    clear F1 A1. zstep. if_cases K1; zify_cond K1; [| exfalso; revert K1; clear; intros K1; rewrite ?unsigned_lit in K1
      by lia; lia]. clear K1.
    do 3 zstep. if_cases K2; zify_cond K2; [| exfalso; revert K2; clear; intros K2; rewrite ?unsigned_lit in K2 by lia;
      lia]. clear K2.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => eapply (K mx) end.
    - lazymatch goal with H : rw_cells bsegs _ (usp + -80) _ |- _ => eexists; exact H end.
    - assumption.
    - assumption.
    - assumption.
    - assumption.
    - assumption.
    - assumption.
    - assumption.
  Qed.
  Section AfterCallee.
    Variables (LX : list ablock) (SP' : Z) (m m' : amem).
    Hypothesis HP : aheap_pres CI LX SP' m m'.
    Hypothesis HS : astk_shadow_pres SP' m m'.
    Hypothesis SPlo : lo <= SP'.
    Hypothesis SPhi : SP' <= usp + -80.
    Hypothesis SP8 : SP' mod 8 = 0.
    Hypothesis HL : forall b, In b LB -> In b LX.
    Let AG : magree bsegs (dcli CI LX SP') m m' := magree_of_dpost CI LX SP' m m' HP HS.
    Lemma ci_drv : forall lo' hi' a, In (lo', hi') drv_img_ranges -> lo' <= a < hi' -> dcli CI LX SP' a.
    Proof using rc AI DRV_CI sp LX SP'. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @sp; @LX; @SP'; @m; @m']). intros lo'
      hi' a Hin Ha. left. right; left. exists (lo', hi'). split; [apply DRV_CI; exact Hin| cbn; lia]. Qed.
    Lemma ci_drv_sh : forall lo' hi' a, In (lo', hi') drv_img_ranges -> shad lo' <= a < shad hi' -> lo' mod 8 = 0 -> hi' mod 8 = 0 -> dcli CI LX SP' a.
    Proof using rc AI DRV_CI sp LX SP'. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @sp; @LX; @SP'; @m; @m']).
      intros lo' hi' a Hin Ha H8' H8. left. right; right; right. exists (8 * (a - ASHOFF)). split.
      - right; left. exists (lo', hi'). split; [apply DRV_CI; exact Hin|]. cbn. rewrite !shad_div in Ha. unfold ASHOFF in *. Z.div_mod_to_equations. lia.
      - rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia.
    Qed.
    Lemma stack_dcli : forall a, usp + -80 <= a < usp -> dcli CI LX SP' a.
    Proof using rc AI sp lo SP16 BOT CEIL SPHI LO LX SP' SPlo SPhi. ltac2:(PinC.pin_clear [@rc; @AI; @sp; @lo; @SP16;
      @BOT; @CEIL; @SPHI; @LO; @LX; @SP'; @SPlo; @SPhi; @m; @m']). intros a Ha. pose proof geo. left. left. lia. Qed.
    Lemma stack_sh_dcli : forall RLO RHI a, ATOP <= RLO -> RHI <= KEND -> shad RLO <= a < shad RHI -> dcli CI LX SP' a.
    Proof using rc AI sp lo BOT LX SP' SPlo SPhi SP8. ltac2:(PinC.pin_clear [@rc; @AI; @sp; @lo; @BOT; @LX; @SP'; @SPlo;
      @SPhi; @SP8; @m; @m']).
      intros RLO RHI a H1 H2 Ha. destruct (Z.lt_ge_cases a (shad SP')) as [LT|GE].
      - right. pose proof (shad_mono ATOP RLO H1). lia.
      - left. right; right; right. exists (8 * (a - ASHOFF)). split.
        + left. rewrite !shad_div in *. unfold ASHOFF, KEND in *. Z.div_mod_to_equations. lia.
        + rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia.
    Qed.
    Lemma BASE_after_dpost : forall c st st' RNG' LX',
      BASE c st m ->
      AHEAP AI L RNG' (aps_m st') LX' m' -> aps_rest st' = aps_rest st ->
      mem_inv bsegs m' -> stk bsegs m' lo (usp + -80) ->
      BASE c st' m'.
    Proof using rc AI DRV_CI L rstk ra sp s0 s1 s2 s3 s4 s5 s6 s7 m0 LB lo canary SP16 BOT CEIL SPHI LO RSceil LX SP' m
      m' HP HS SPlo SPhi SP8 HL. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @L; @rstk; @ra; @sp; @s0; @s1; @s2; @s3; @s4;
      @s5; @s6; @s7; @m0; @LB; @lo; @canary; @SP16; @BOT; @CEIL; @SPHI; @LO; @RSceil; @LX; @SP'; @m; @m'; @HP; @HS;
      @SPlo; @SPhi; @SP8; @HL; @AG]).
      intros c st st' RNG' LX' (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK & GU & CB & AX2 & DP) AH' ESO MI' ST'.
      pose proof geo as (G1 & G2 & G3 & G4 & G5). pose proof RSceil as RSC. atop_facts.
      split. { unfold FRAME in *. destruct FR as [j0 FR]. exists j0. eapply rw_cells_magree; [exact AG| exact FR| intros
        a Ha; apply stack_dcli; cbn in Ha; lia]. }
      split.
      { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha.
        destruct (Z.lt_ge_cases a 0x7fffc51c);
          [ apply (ci_drv_sh Symbols.AsanUbsan.s_crc_table 0x228e0); [unfold drv_img_ranges; cbn; clear; tauto| rewrite
            !shad_div; unfold
            ASHOFF; lia| reflexivity| reflexivity]
          | apply (ci_drv_sh Symbols.AsanUbsan.Sec.s_rodata_p12600 0x22980); [unfold drv_img_ranges; cbn; clear; tauto|
            rewrite !shad_div; unfold
            ASHOFF; lia| reflexivity| reflexivity] ]. }
      split. { eapply rodata_sh0_magree; [exact AG| | exact ROD]. intros a Ha. apply (ci_drv_sh 0x10000 0x20cc0);
        [unfold drv_img_ranges; cbn; clear; tauto| exact Ha| reflexivity| reflexivity]. }
      split. { eapply rclean_magree; [exact AG| | exact RCS]. intros a Ha. destruct RCS as [(_ & HL64 & _) _]. unfold
        hull64 in HL64.
               apply (stack_sh_dcli (r_rlo rstk) (r_rhi rstk)); [atop_facts; lia| lia| exact Ha]. }
      split. { eapply rclean_magree; [exact AG| | exact RCB]. intros a Ha. unfold RBstdout in Ha. cbn [r_rlo r_rhi] in
        Ha.
               apply (ci_drv_sh Symbols.AsanUbsan.s_ofl_lock 0x5f55d0); [unfold drv_img_ranges; cbn; clear; tauto| |
                 reflexivity
                 | reflexivity].
               rewrite !shad_div in *. unfold ASHOFF in *. lia. }
      split; [exact MI'|]. split; [exact ST'|].
      split. { rewrite (aps_so_of_rest _ _ ESO). eapply stdout_file_magree; [exact AG| | exact SO]. intros a [Ha|Ha].
               - apply (ci_drv RSTDOUT (RSTDOUT + 232)); [unfold drv_img_ranges; cbn; clear; tauto| exact Ha].
               - apply (ci_drv Symbols.AsanUbsan.s_ofl_lock 0x5f55d0); [unfold drv_img_ranges; cbn; clear; tauto| cbn in
                 Ha |- *; lia]. }
      split. { eapply aps_ok_rest; [exact ESO| exact RK]. }
      split. { eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. apply (ci_drv
        Symbols.AsanUbsan.s___stack_chk_guard 0x5f4ad8); [unfold
        drv_img_ranges; cbn; clear; tauto|].
               unfold ssp_guard in Ha. cbn in Ha. lia. }
      split. { eapply rw_cells_magree; [exact AG| exact CB|]. intros a Ha. apply (ci_drv
        Symbols.AsanUbsan.s_target_run_initialized 0x5d4170); [unfold
        drv_img_ranges; cbn; clear; tauto|]. unfold AAEF_INCB in Ha. cbn in Ha. lia. }
      split. { eapply atx_cells2_agree; [exact AG| | exact AX2]. intros a Ha. apply (ci_drv
        Symbols.AsanUbsan.s_finished_atexit 0x5f4d00); [unfold
        drv_img_ranges; cbn; clear; tauto|]. unfold atx_addrA, AATX, AATX_N in Ha. lia. }
      eapply adrv_pres_trans; [exact DP|]. intros a Ha [Hc|Hs] Hx.
      - apply AG; [exact Ha|]. eapply dcli_weaken; [left; exact Hc| lia| lia| lia| exact HL].
      - apply AG; [exact Ha|]. eapply dcli_weaken; [right; exact Hs| lia| lia| lia| exact HL].
    Qed.
    Lemma bytes_after_dpost : forall D bs,
      bytes_at bsegs m D bs ->
      ((exists q n, In (HB q D n) LX /\ Z.of_nat (length bs) <= n) \/ (exists lo' hi', In (lo', hi') drv_img_ranges /\ lo' <= D /\ D + Z.of_nat (length bs) <= hi')
       \/ (exists q B n, In (HB q B n) LX /\ B <= D /\ D + Z.of_nat (length bs) <= B + n)) ->
      bytes_at bsegs m' D bs.
    Proof using rc AI DRV_CI sp lo BOT LX SP' m m' HP HS SPlo SPhi. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @sp; @lo;
      @BOT; @LX; @SP'; @m; @m'; @HP; @HS; @SPlo; @SPhi; @AG]).
      intros D bs HBY HW. eapply bytes_at_magree; [exact AG| exact HBY|]. intros a Ha.
      destruct HW as [(q & n & Hin & Hn)|[(lo' & hi' & Hin & H1 & H2)|(q & B & n & Hin & H1 & H2)]].
      - left. right; right; left. exists (HB q D n). split; [exact Hin| cbn; lia].
      - apply (ci_drv lo' hi'); [exact Hin| lia].
      - left. right; right; left. exists (HB q B n). split; [exact Hin| cbn; lia].
    Qed.
  End AfterCallee.
  Lemma BASE_after_emit : forall cb st st' m m',
    BASE cb st m ->
    munch [(lo, usp + -80); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m' -> wmono bsegs m m' ->
    mem_inv bsegs m' -> stk bsegs m' lo (usp + -80) -> stdout_file m' (aps_so st') -> aps_resv st' = aps_resv st -> aps_atop st' = aps_atop st ->
    BASE cb st' m'
    /\ forall own, match own with None => plen = 0 | Some (_, D) => 0x5f7000 <= D /\ D + plen <= lo end ->
          bytes_at bsegs m (dptr own) (zbytes payload) -> bytes_at bsegs m' (dptr own) (zbytes payload).
  Proof using rc AI L rstk ra sp s0 s1 s2 s3 s4 s5 s6 s7 m0 LB A cap Lc content lo canary FC LC CAP L0 L6 SP16 BOT CEIL
    SPHI LO HLB CI_WF. ltac2:(PinC.pin_clear [@rc; @AI; @L; @rstk; @ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7;
    @m0; @LB; @A; @cap; @Lc; @content; @lo; @canary; @FC; @LC; @CAP; @L0; @L6; @SP16; @BOT; @CEIL; @SPHI; @LO; @HLB;
    @CI_WF; @m; @m'; @AG]).
    intros cb st st' m m' (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK & GU & CB & AX2 & DP) MU WM MI' ST' SO' ERV EAT.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). pose proof facts as (PL0 & PLM & PLEN & _).
    pose proof (magree_of_munch bsegs _ _ _ MU WM) as AG.
    assert (AW : appW [(lo, usp + -80); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]%Z).
    { unfold appW. repeat constructor; cbn; unfold KLOW, KHIGH; lia. }
    assert (OUT : forall a, (usp + -80 <= a \/ (0x5f7000 <= a < lo) \/ (a < 0x10007fff8000 /\ ~
      (Symbols.AsanUbsan.s___stdout_FILE <= a < Symbols.AsanUbsan.s___stdout_FILE + 232) /\ ~ (0x5f51a0 <= a < 0x5f51a0
      + 1024)))
                            -> (fun a0 : Z => outside [(lo, usp + -80); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] a0) a).
    { intros a Ha. cbn. lia. }
    split.
    2:{ intros own HD PB. eapply bytes_at_magree; [exact AG| exact PB|]. intros a Ha. apply OUT. rewrite zbytes_length in Ha. unfold zlength in PLEN.
        destruct own as [[q D]|]; cbn [dptr] in Ha |- *; [lia| unfold AEMPTY in Ha; lia]. }
    split. { unfold FRAME in *. destruct FR as [j0 FR]. exists j0. eapply rw_cells_magree; [exact AG| exact FR| intros a Ha; apply OUT; cbn in Ha; lia]. }
    split. { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha. apply OUT. lia. }
    split; [eapply rodata_sh0_frame; [exact ROD| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCS| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCB| exact MU| exact WM| exact AW]|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact SO'|]. split; [destruct RK as [RK1 RK2]; split; [rewrite ERV; exact RK1| rewrite EAT; exact RK2]|].
    split. { eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. apply OUT. unfold ssp_guard in Ha. cbn in Ha. lia. }
    split. { eapply rw_cells_magree; [exact AG| exact CB|]. intros a Ha. apply OUT. unfold AAEF_INCB in Ha. cbn in Ha. lia. }
    split. { eapply atx_cells2_agree; [exact AG| | exact AX2]. intros a Ha. apply OUT. unfold atx_addrA, AATX, AATX_N in Ha. lia. }
    eapply adrv_pres_trans; [exact DP|]. intros a Ha Hc Hx. apply AG; [exact Ha|]. apply OUT.
    unfold atrun_ivs, AINIT_FLAG in Hx. cbn in Hx. atop_facts.
    destruct Hc as [Hc|Hs].
    - destruct Hc as [X|[X|[(b & Hb & R)|(a' & X & ->)]]].
      + left; lia.
      + right; right. destruct X as (iv & Hiv & R). pose proof (AI_aci_img AI iv (DRV_CI' iv Hiv)) as B1 || pose proof (AI_aci_img AI iv Hiv) as B1.
        pose proof (CI_WF iv Hiv) as B0. unfold AIMG_HI in B1. lia.
      + right; left. destruct (HLB b Hb) as (B1 & B2 & B3). lia.
      + right; right. rewrite shad_div. unfold ASHOFF.
        assert (R : 0 <= a' < 2^47).
        { destruct X as [X|[(iv & Hiv & R)|(c & FA & n & Hin & R)]]; [atop_facts; lia| |].
          - pose proof (AI_aci_img AI iv Hiv). pose proof (CI_WF iv Hiv). unfold AIMG_HI in *. lia.
          - destruct (HLB _ Hin) as (B1 & B2 & B3). cbn in B1, B2, B3. lia. }
        Z.div_mod_to_equations. lia.
    - right; right. rewrite !shad_div in Hs. unfold ASHOFF in Hs. pose proof geo. Z.div_mod_to_equations. lia.
  Qed.
  Lemma BASE_after_munch : forall cb st W m m',
    BASE cb st m -> munch W m m' -> wmono bsegs m m' -> appW W ->
    (forall a, a < 0x5f7000 \/ 0x7fff7000 <= a < 0x10007fff8000 -> outside W a) ->
    (forall a, usp + -80 <= a -> outside W a) ->
    (forall b a, In b LB -> ab_addr b <= a < ab_addr b + ab_size b -> outside W a) ->
    mem_inv bsegs m' -> stk bsegs m' lo (usp + -80) ->
    BASE cb st m'.
  Proof using rc AI L rstk ra sp s0 s1 s2 s3 s4 s5 s6 s7 m0 LB lo canary SP16 BOT CEIL SPHI LO HLB CI_WF.
    ltac2:(PinC.pin_clear [@rc; @AI; @L; @rstk; @ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @m0; @LB; @lo;
    @canary; @SP16; @BOT; @CEIL; @SPHI; @LO; @HLB; @CI_WF; @m; @m'; @AG]).
    intros cb st W m m' (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK & GU & CB & AX2 & DP) MU WM AW Wlow Wstk Wblk MI' ST'.
    pose proof geo as (G1 & G2 & G3 & G4 & G5).
    pose proof (magree_of_munch bsegs _ _ _ MU WM) as AG.
    split. { unfold FRAME in *. destruct FR as [j0 FR]. exists j0. eapply rw_cells_magree; [exact AG| exact FR| intros a Ha; apply Wstk; cbn in Ha; lia]. }
    split. { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha. apply Wlow. lia. }
    split; [eapply rodata_sh0_frame; [exact ROD| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCS| exact MU| exact WM| exact AW]|].
    split; [eapply rclean_transport; [exact RCB| exact MU| exact WM| exact AW]|].
    split; [exact MI'|]. split; [exact ST'|].
    split. { eapply stdout_file_magree; [exact AG| | exact SO]. intros a Ha. apply Wlow. lia. }
    split; [exact RK|].
    split. { eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. apply Wlow. unfold ssp_guard in Ha. cbn in Ha. lia. }
    split. { eapply rw_cells_magree; [exact AG| exact CB|]. intros a Ha. apply Wlow. unfold AAEF_INCB in Ha. cbn in Ha. lia. }
    split. { eapply atx_cells2_agree; [exact AG| | exact AX2]. intros a Ha. apply Wlow. unfold atx_addrA, AATX, AATX_N in Ha. lia. }
    eapply adrv_pres_trans; [exact DP|]. intros a Ha Hc Hx. apply AG; [exact Ha|].
    destruct Hc as [Hc|Hs].
    - destruct Hc as [X|[X|[(b & Hb & R)|(a' & X & ->)]]].
      + apply Wstk. lia.
      + apply Wlow. destruct X as (iv & Hiv & R). pose proof (AI_aci_img AI iv Hiv). unfold AIMG_HI in *. lia.
      + apply (Wblk b a Hb R).
      + apply Wlow. rewrite shad_div. unfold ASHOFF.
        assert (R : 0 <= a' < 2^47).
        { destruct X as [X|[(iv & Hiv & R)|(c & FA & n & Hin & R)]]; [atop_facts; lia| |].
          - pose proof (AI_aci_img AI iv Hiv). pose proof (CI_WF iv Hiv). destruct R as [R1 R2]. unfold AIMG_HI in *. lia.
          - destruct (HLB _ Hin) as (B1 & B2 & B3). cbn in B1, B2, B3. atop_facts. lia. }
        right. Z.div_mod_to_equations. lia.
    - apply Wlow. rewrite !shad_div in Hs. unfold ASHOFF in Hs. right. atop_facts. Z.div_mod_to_equations. lia.
  Qed.
  Lemma AHEAP_after_emit : forall RNG st LX m m',
    AHEAP AI L RNG st LX m ->
    munch [(lo, usp + -80); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m' -> wmono bsegs m m' ->
    AHEAP AI L RNG st LX m'.
  Proof using rc AI DRV_CI L ra sp m0 lo SP16 BOT CEIL SPHI LO. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @L; @ra; @sp;
    @m0; @lo; @SP16; @BOT; @CEIL; @SPHI; @LO; @LX; @m; @m']).
    intros RNG st LX m m' AH MU WM. pose proof geo as (G1 & G2 & G3 & G4 & G5).
    pose proof (AI_layout AI _ _ _ _ _ AH) as (Y1 & Y2 & Y3 & Y4 & _). atop_facts.
    eapply (AI_frame AI); [exact AH| exact MU| exact WM|].
    constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
    - left. left. lia.
    - left. right; left. exists (RSTDOUT, RSTDOUT + 232)%Z. split; [apply DRV_CI; cbn; clear; tauto| cbn; lia].
    - left. right; left. exists (Symbols.AsanUbsan.s_ofl_lock, 0x5f55d0)%Z. split; [apply DRV_CI; cbn; clear; tauto|
      cbn; lia].
  Qed.
  Lemma after_incb : forall c c' own RNG st m m',
    BASE c st m -> AHEAP AI L RNG (aps_m st) (LBT own) m -> bytes_at bsegs m (dptr own) (zbytes payload) ->
    match own with None => plen = 0 | Some (_, D) => 0x5f7000 <= D end ->
    munch [(AAEF_INCB, AAEF_INCB + 1)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' -> stk bsegs m' lo (usp + -80) ->
    rw_cells bsegs m' AAEF_INCB [C1 (Z_to_bv 8 c')] ->
    BASE c' st m' /\ AHEAP AI L RNG (aps_m st) (LBT own) m' /\ bytes_at bsegs m' (dptr own) (zbytes payload).
  Proof using rc AI DRV_CI L rstk ra sp s0 s1 s2 s3 s4 s5 s6 s7 m0 LB A cap Lc content lo canary FC LC CAP L0 L6 SP16
    BOT CEIL SPHI LO. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI; @L; @rstk; @ra; @sp; @s0; @s1; @s2; @s3; @s4; @s5; @s6;
    @s7; @m0; @LB; @A; @cap; @Lc; @content; @lo; @canary; @FC; @LC; @CAP; @L0; @L6; @SP16; @BOT; @CEIL; @SPHI; @LO; @m;
    @m'; @AG]).
    intros c c' own RNG st m m' (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK & GU & CB & AX2 & DP) PX PB HD MU WM MI'
      ST' CB'.
    pose proof geo as (G1 & G2 & G3 & G4 & G5). pose proof facts as (PL0 & PLM & PLEN & _).
    pose proof (magree_of_munch bsegs _ _ _ MU WM) as AG.
    assert (OUT : forall a, ~ (AAEF_INCB <= a < AAEF_INCB + 1) -> (fun a0 : Z => outside [(AAEF_INCB, AAEF_INCB + 1)]
      a0) a) by (intros a Ha; cbn; lia).
    assert (AW : appW [(AAEF_INCB, AAEF_INCB + 1)]%Z) by (unfold appW, AAEF_INCB; repeat constructor; cbn; unfold KLOW,
      KHIGH; lia).
    unfold AAEF_INCB in OUT.
    split; [| split].
    - split. { destruct FR as [j0 FR]. exists j0. eapply rw_cells_magree; [exact AG| exact FR| intros a Ha; apply OUT;
      cbn in Ha; lia]. }
      split. { eapply harness_invA_magree; [exact AG| | exact HI]. intros a Ha. apply OUT. lia. }
      split; [eapply rodata_sh0_frame; [exact ROD| exact MU| exact WM| exact AW]|].
      split; [eapply rclean_transport; [exact RCS| exact MU| exact WM| exact AW]|].
      split; [eapply rclean_transport; [exact RCB| exact MU| exact WM| exact AW]|].
      split; [exact MI'|]. split; [exact ST'|].
      split. { eapply stdout_file_magree; [exact AG| | exact SO]. intros a Ha. apply OUT. rewrite ?RSTDOUT_eq,
        ?RSTDOUT_BUF_eq in Ha. cbn in Ha. lia. }
      split; [exact RK|].
      split. { eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. apply OUT. unfold ssp_guard in Ha. cbn in Ha.
        lia. }
      split; [exact CB'|].
      split. { eapply atx_cells2_agree; [exact AG| | exact AX2]. intros a Ha. apply OUT. unfold atx_addrA, AATX, AATX_N
        in Ha. lia. }
      eapply adrv_pres_trans; [exact DP|]. intros a Ha Hc Hx. apply AG; [exact Ha|]. apply OUT. intros E. apply Hx.
      unfold atrun_ivs, AINIT_FLAG. cbn [rin_ivs]. right; right; left. lia.
    - eapply (AI_frame AI); [exact PX| exact MU| exact WM|].
      constructor; [| constructor]. cbn [fst snd]. left. right; left. exists
        (Symbols.AsanUbsan.s_target_run_initialized, 0x5d4170)%Z. split; [apply
        DRV_CI; unfold drv_img_ranges; cbn; clear; tauto| cbn; unfold AAEF_INCB; lia].
    - eapply bytes_at_magree; [exact AG| exact PB|]. intros a Ha. apply OUT. rewrite zbytes_length in Ha. unfold zlength
      in PLEN.
      destruct own as [[q D]|]; cbn [dptr] in Ha |- *; [lia| unfold AEMPTY in Ha; lia].
  Qed.
  Lemma call_body : forall own k (rcw : word) b RNG st ms {B} (K : Z -> @Monad.M APS B) (Q : B -> APS -> footprint -> machine_state -> Prop),
    1 <= k <= 4 -> 0 <= b <= 1 -> match own with None => plen = 0 | Some _ => 0 < plen end -> RUNST0 own 0x80384 k rcw b RNG st ms ->
    (forall rc' RNG' st' ms', RUNST own (if k =? 1 then 0x803bc else 0x80384) (k - 1) (bad_upd b rc') RNG' st' ms' -> implMA RNG' (K rc') st' Q ms') ->
    implMA RNG (rc' <- fuzz_oneA AAllocAsan payload ;; io_emit (ioA AAllocAsan) rc' ;;; K rc') st Q ms.
  Proof using rc AI rng_fs rng_fs_mono DRV_CI ASHENV FUZZ HSTRN L RNG00 rstk ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 m0 LB A cap Lc content lo canary HLBH FC LC CAP L0 L6 SP16 SPG BOT CEIL SPHI LO RSlo RShi RSceil HUL HLB CI_WF.
    ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @ASHENV; @FUZZ; @HSTRN; @L; @RNG00; @rstk; @ra;
    @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m0; @LB; @A; @cap; @Lc; @content; @lo;
    @canary; @HLBH; @FC; @LC; @CAP; @L0; @L6; @SP16; @SPG; @BOT; @CEIL; @SPHI; @LO; @RSlo; @RShi; @RSceil; @HUL; @HLB;
    @CI_WF; @m; @EMIT; @m']).
    intros own k rcw b RNG st ms B K Q HK HB01 OWNZ R HKONT.
    destruct R as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & m & -> & FRM
      & (PX & RG & [BA PB])).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & LE00).
    pose proof facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY). pose proof geo as (G1 & G2 & G3 & G4 & G5).
    assert (BOWN : match own with None => True | Some (_, D) => ablock_range D plen /\ 0x5f7000 <= D /\ D + plen <= ATOP
      end).
    { destruct own as [[q D]|]; [| exact I].
      pose proof (AI_block AI _ _ _ _ _ q D plen PX ltac:(left; reflexivity)) as (_ & BR & _).
      pose proof (AI_block_bounds AI _ _ _ _ _ (HB q D plen) PX ltac:(left; reflexivity)) as (B1 & B2 & B3). cbn in B1,
        B2, B3.
      unfold AIMG_HI in B1. split; [exact BR| lia]. }
    assert (HD : match own with None => plen = 0 | Some (_, D) => 0x5f7000 <= D end) by (destruct own as [[q D]|];
      [exact (proj1 (proj2 BOWN))| exact OWNZ]).
    pose proof BA as (_ & _ & _ & _ & _ & MI & ST & _ & _ & _ & CB & _ & _).
    pose proof (munch_refl [(AAEF_INCB, AAEF_INCB + 1)] m) as MU0. pose proof (wmono_refl bsegs m) as WM0. unfold
      AAEF_INCB in MU0, CB.
    pose proof (conj BA (conj PX PB)) as KEEP. clear BA PX PB.
    unfold AINIT_FLAG. apply implMA_from_evtF. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
    destruct KEEP as (BA & PX & PB).
    lazymatch goal with |- implMA _ _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mA end.
    lazymatch goal with H : rw_cells bsegs mA Symbols.AsanUbsan.s_oft_in_callback _ |- _ => rename H into CBA end.
    lazymatch goal with H : mem_inv bsegs mA |- _ => rename H into MIA end.
    lazymatch goal with H : stk bsegs mA _ _ |- _ => rename H into STA end.
    destruct (after_incb 0 1 own RNG st m mA BA PX PB HD MU0 WM0 MIA STA CBA) as (BA1 & P & PB1).
    clear MU0 WM0 BA PX PB. try clear MI. try clear ST.
    pose proof BA1 as (FRa & HIa & RODa & RCSa & RCBa & _ & _ & SOa & RKa & GUa & CBa & AX2a & DPa).
    eapply implMA_bind.
    {
      eapply (FUZZ L RNG) with (lo := lo) (LB := LBT own) (D := dptr own) (payload := payload) (rstk := rstk);
        rewrite ?(unsigned_lit (usp + -80)) by lia.
      - exact P.
      - intros b0 Hb. destruct own as [[q D]|]; cbn [LBT] in Hb; [destruct Hb as [<-|Hb]; [exists q, D, plen;
        reflexivity|]|]; exact (HLBH b0 Hb).
      - destruct own as [[q D]|]; cbn [dptr LBT].
        + left. exists q. rewrite PLEN. split; [left; reflexivity| lia].
        + right. split; [| reflexivity]. apply length_zero_iff_nil. unfold zlength in PLEN. lia.
      - exact PB1.
      - unfold payload. apply Forall_skipn'. exact FC.
      - destruct own as [[q D]|]; cbn [dptr]; [destruct BOWN as ((_ & _ & _ & X) & _); exact X| reflexivity].
      - lia.
      - exact HIa.
      - exact STA.
      - exact BOT.
      - pose proof LO'. lia.
      - lia.
      - clear -SP16 G4. Z.div_mod_to_equations. lia.
      - exact RCSa.
      - exact RSlo.
      - lia.
      - exact RSceil.
      - rewrite PLEN. reflexivity.
      - exact MIA.
      - exact FRM.
      - reflexivity.
      - reflexivity.
      - rewrite PLEN. reflexivity.
      - reflexivity.
      - exact HUL.
      - exact RGtop.
      - exact RGimg.
      - exact RGimsh.
      - exact RGfs.
      - exact RRS.
      - exact RKa. }
    cbv beta. intros r st1 RNG1 ms1 PO.
    destruct PO as (LE1 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1
                    & -> & RR & MI1 & FRM1 & ST1 & HPR & HSP & P1 & HI1 & SOE).
    rewrite ?(unsigned_lit (usp + -80)) in ST1, HPR, HSP by lia.
    unfold ATRUN_RET. fix_ret.
    assert (RG1 : RNGS RNG1) by (eapply RNGS_mono; [exact LE1| exact RG]).
    pose proof RG1 as (RGstk1 & RGtop1 & RGimg1 & RGimsh1 & RGfs1 & RRS1 & RRF1 & RRB1 & LE01).
    assert (BA2 : BASE 1 st1 m1).
    { eapply (BASE_after_dpost (LBT own) (usp + -80) mA m1 HPR HSP); [lia| lia| clear -SP16 G4; Z.div_mod_to_equations;
      lia| | exact BA1| exact P1| exact SOE| exact MI1| exact ST1].
      intros bb Hb; destruct own as [[q D]|]; [right|]; exact Hb. }
    assert (PB2 : bytes_at bsegs m1 (dptr own) (zbytes payload)).
    { eapply (bytes_after_dpost (LBT own) (usp + -80) mA m1 HPR HSP ltac:(lia) ltac:(lia)); [exact PB1|].
      rewrite zbytes_length. unfold zlength in PLEN. destruct own as [[q D]|]; cbn [dptr LBT].
      + left. exists q, plen. split; [left; reflexivity| lia].
      + right; left. exists Symbols.AsanUbsan.s_target_run_initialized, 0x5d4170. split; [unfold drv_img_ranges; cbn;
        clear; tauto
        |]. unfold AEMPTY. lia. }
    clear HPR HSP BA1 PB1 P FRa HIa RODa RCSa RCBa SOa RKa GUa CBa AX2a DPa MIA STA CBA.
    pose proof BA2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CB & _ & _). unfold AAEF_INCB in CB.
    pose proof (munch_refl [(AAEF_INCB, AAEF_INCB + 1)] m1) as MU1. pose proof (wmono_refl bsegs m1) as WM1. unfold
      AAEF_INCB in MU1.
    pose proof (conj BA2 (conj P1 PB2)) as KEEP. clear BA2 P1 PB2.
    apply implMA_from_evtF. zstep. zstep. zstep. zstep. apply evtF_done.
    destruct KEEP as (BA2 & P1 & PB2).
    lazymatch goal with |- implMA _ _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mB end.
    lazymatch goal with H : rw_cells bsegs mB Symbols.AsanUbsan.s_oft_in_callback _ |- _ => rename H into CBB end.
    lazymatch goal with H : mem_inv bsegs mB |- _ => rename H into MIB end.
    lazymatch goal with H : stk bsegs mB _ _ |- _ => rename H into STB end.
    destruct (after_incb 1 0 own RNG1 st1 m1 mB BA2 P1 PB2 HD MU1 WM1 MIB STB CBB) as (BA3 & P3 & PB3).
    clear MU1 WM1 BA2 P1 PB2. try clear MI1. try clear ST1.
    pose proof BA3 as (FR & HI & ROD & RCS & RCB & _ & _ & SO & RK & GU & CB3 & AX2 & DP).
    eapply implMA_bind.
    { eapply implMA_keeps with (f := aps_mra); [| apply s_emit_aps_mra].
      unfold io_emit, ioA, io_S. cbn [a_so a_set_so AAllocAsan].
      destruct (drv_got_of_aheap AI _ _ _ _ _ P3) as (_ & _ & _ & GSSP).
      eapply (EMIT RNG1 rstk) with (lo := lo) (canary := canary) (v := r);
        rewrite ?(unsigned_lit (usp + -80)) by lia.
      - exact SO.
      - lia.
      - apply unsigned_wz_mod32.
      - exact STB.
      - pose proof LO'. unfold AEMIT_DEPTH, AHARNESS_STACK in *. lia.
      - unfold KHIGH. lia.
      - lia.
      - split; [exact GSSP | exact GU].
      - exact MIB.
      - exact FRM1.
      - exact (ASHENV _ _ _ _ _ P3).
      - exact RCS.
      - exact RSlo.
      - lia.
      - exact ROD.
      - exact RCB.
      - eapply rng_sub'; [eapply rng_fp_le; [exact LE1 | exact RGstk] | lia].
      - eapply rng_fp_le; [exact LE1 | exact RGimg].
      - unfold rrng. eapply rng_fp_le; [exact LE1 | exact RRS].
      - unfold rrng. eapply rng_fp_le; [exact LE1 | exact RRF].
      - unfold rrng. eapply rng_fp_le; [exact LE1 | exact RRB]. }
    cbv beta. intros [] st2 RNG2 ms2 [PO EH].
    destruct PO as (ER & v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 & -> &
      MUc & WMc & MI2 & FRM2 & FEQ & ST2 & SO2 & SSP2).
    subst RNG2.
    rewrite ?(unsigned_lit (usp + -80)) in MUc, ST2 by lia.
    fix_ret.
    unfold aps_mra in EH. pose proof (f_equal snd EH) as EAT. apply (f_equal fst) in EH. pose proof (f_equal snd EH) as
      ERV. apply (f_equal fst) in EH. cbn [fst snd] in EH, ERV, EAT.
    assert (P4 : AHEAP AI L RNG1 (aps_m st2) (LBT own) m2).
    { rewrite EH. eapply AHEAP_after_emit; [exact P3| exact MUc| exact WMc]. }
    assert (IV4 : INV0 own st2 m2).
    { destruct (BASE_after_emit 0 st1 st2 mB m2 BA3 MUc WMc MI2 ST2 SO2 ERV EAT) as [BA4 PBK]. split; [exact BA4|].
      apply PBK; [| exact PB3]. destruct own as [[q D]|]; [| exact OWNZ]. destruct BOWN as (_ & B1 & B2). lia. }
    clear MUc WMc.
    assert (HB' : 0 <= bad_upd b r <= 1) by (apply bad_upd_01; exact HB01).
    assert (TAIL : forall (x19 x22 : word), x22 = wz (bad_upd b r) ->
      evtF bsegs RNG1 (fun ms' => RUNST own (if k =? 1 then 0x803bc else 0x80384) (k - 1) (bad_upd b r) RNG1 st2 ms')
          (MS (mkR (Z_to_bv 64 0x803a8) SPF gp tpv v0 v1 v2 (wz plen) (wz (dptr own)) c0 c1 c2 c3 c4 c5 c6 c7
                   (wz (oreg own)) x19 (wz AINIT_FLAG) (wz k) x22 M2 s8 s9 s10 s11 v3 v4 v5 v6)
              F2 (Z_to_bv 64 0x803b4) fc2 None m2 (seg_rom bsegs))).
    { intros x19 x22 ->. unfold AINIT_FLAG.
      zstep. rewrite (swrap32_small (k + -1)) by lia. zstep. if_cases KK; zify_cond KK.
      - replace (k =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
        apply evtF_done. split; [| exact HB']. eexists. unfold RUNST0. do 16 eexists. exists F2, fc2, m2.
        split; [unfold AINIT_FLAG; reflexivity|]. split; [exact FRM2|]. split; [exact P4| split; [exact RG1| exact
          IV4]].
      - replace (k =? 1) with true by (symmetry; apply Z.eqb_eq; lia).
        apply evtF_done. split; [| exact HB']. eexists. unfold RUNST0. do 16 eexists. exists F2, fc2, m2.
        split; [unfold AINIT_FLAG; reflexivity|]. split; [exact FRM2|]. split; [exact P4| split; [exact RG1| exact
          IV4]]. }
    eapply implMA_evtF; [| intros ms' H; exact (HKONT _ _ _ _ H)].
    unfold AINIT_FLAG in TAIL |- *.
    zstep. zstep. rewrite (bad_test r) by lia. if_cases KB.
    -
      eapply TAIL. unfold bad_upd. rewrite KB. reflexivity.
    - zstep. eapply TAIL. unfold bad_upd. rewrite KB. reflexivity.
  Qed.
  Lemma calls_loop : forall (n : nat) own b (rcw : word) RNG st ms,
    (1 <= n <= 4)%nat -> 0 <= b <= 1 -> match own with None => plen = 0 | Some _ => 0 < plen end ->
    RUNST0 own 0x80384 (Z.of_nat n) rcw b RNG st ms ->
    implMA RNG (run_calls (fuzz_oneA AAllocAsan) (io_emit (ioA AAllocAsan)) n payload b) st
           (fun b' st' RNG' ms' => RUNST own 0x803bc 0 b' RNG' st' ms') ms.
  Proof using rc AI rng_fs rng_fs_mono DRV_CI ASHENV FUZZ HSTRN L RNG00 rstk ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 m0 LB A cap Lc content lo canary HLBH FC LC CAP L0 L6 SP16 SPG BOT CEIL SPHI LO RSlo RShi RSceil HUL HLB CI_WF.
    ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @ASHENV; @FUZZ; @HSTRN; @L; @RNG00; @rstk; @ra;
    @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m0; @LB; @A; @cap; @Lc; @content; @lo;
    @canary; @HLBH; @FC; @LC; @CAP; @L0; @L6; @SP16; @SPG; @BOT; @CEIL; @SPHI; @LO; @RSlo; @RShi; @RSceil; @HUL; @HLB;
    @CI_WF; @m; @m']).
    induction n as [|n IH]; intros own b rcw RNG st ms HN HB01 OWNZ R; [lia|].
    cbn [run_calls].
    eapply (call_body own (Z.of_nat (S n)) rcw b RNG st ms (fun rc' => run_calls (fuzz_oneA AAllocAsan) (io_emit (ioA AAllocAsan)) n payload (bad_upd b rc')));
      [lia| exact HB01| exact OWNZ| exact R|].
    intros rc' RNG' st' ms' R'. destruct n as [|n'].
    - cbn [run_calls]. replace (Z.of_nat 1 =? 1) with true in R' by reflexivity. apply implMA_ret. apply evtF_done.
      replace (Z.of_nat 1 - 1) with 0 in R' by lia. exact R'.
    - replace (Z.of_nat (S (S n')) =? 1) with false in R' by (symmetry; apply Z.eqb_neq; lia).
      destruct R' as [[rcw' R'] HB01'].
      apply (IH own (bad_upd b rc') rcw' RNG'); [lia| exact HB01'| exact OWNZ|]. replace (Z.of_nat (S n')) with (Z.of_nat (S (S n')) - 1) by lia. exact R'.
  Qed.
  Notation POST s RNG := (atarget_run_postA AI L RNG ra sp gp tpv s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB lo canary m0).
  Definition retv (b : Z) : Z := if b =? 0 then 0 else 78.
  Lemma run_tail : forall own b RNG st ms,
    RUNST own 0x803bc 0 b RNG st ms ->
    implMA RNG ((match omodel own with Some q => afree_M q | None => mret tt end) ;;; mret (retv b)) st
           (POST st RNG00) ms.
  Proof using rc AI rng_fs rng_fs_mono DRV_CI DFREE DFREEN L RNG00 rstk ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m0 LB A cap Lc content lo canary FC LC CAP L0 L6 SP16 BOT CEIL SPHI LO RSceil UF1 UF0. ltac2:(PinC.pin_clear [@rc;
    @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @DFREE; @DFREEN; @L; @RNG00; @rstk; @ra; @sp; @gp; @s0; @s1; @s2; @s3; @s4;
    @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m0; @LB; @A; @cap; @Lc; @content; @lo; @canary; @FC; @LC; @CAP; @L0; @L6;
    @SP16; @BOT; @CEIL; @SPHI; @LO; @RSceil; @UF1; @UF0; @m; @m'; @p]).
    intros own b RNG st ms [[rcw R] HB01].
    destruct R as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & m & -> & FRM
      & (P & RG & [BA PB])).
    pose proof BA as (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK & GU & CB & AX2 & DP).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & LE00).
    pose proof facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY). pose proof geo as (G1 & G2 & G3 & G4 & G5).
    unfold FRAME in FR. destruct FR as [j0 FR].
    unfold AINIT_FLAG. apply implMA_from_evtF. zstep. zstep. apply evtF_done.
    eapply implMA_bind with (Q1 := fun _ st' RNG' ms' => fp_le RNG RNG' /\ exists (x1' t0' t1' t2' a0' a1' a2' a3' a4'
      a5' a6' a7' t3' t4' t5' t6' : word) (m' : amem),
        ms' = MS (mkR x1' SPF gp tpv t0' t1' t2' (wz plen) (wz (dptr own)) a0' a1' a2' a3' a4' a5' a6' a7'
                      (wz (oreg own)) rcw (wz Symbols.AsanUbsan.s_target_run_initialized) (wz 0) (wz b) M2 s8 s9 s10 s11
                        t3' t4' t5' t6')
                 F (Z_to_bv 64 Symbols.AsanUbsan.s_target_run_pf8) fc None m' (seg_rom bsegs)
        /\ AHEAP AI L RNG' (aps_m st') LB m' /\ FRAME m'
        /\ mem_inv bsegs m' /\ stk bsegs m' lo (usp + -80)
        /\ stdout_file m' (aps_so st') /\ aps_ok L st' /\ rw_cells bsegs m' ssp_guard [C8 canary] /\ adrv_pres AI LB usp
          m0 m'
        /\ rw_cells bsegs m' AAEF_INCB [C1 (Z_to_bv 8 0)] /\ atx_cells2 m').
    { destruct own as [[q D]|]; cbn [omodel oreg dptr LBT] in *.
      -
        eapply implMA_mono.
        { eapply (dfree_M AI DFREE L RNG) with (lo := lo) (p := q) (A := D) (n := plen); try reflexivity;
            rewrite ?(unsigned_lit (usp + -80)) by lia;
            first [ exact P | left; reflexivity | exact MI | exact ST | exact BOT | exact UF1
                  | exact UF0 | exact RGtop | match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _
                    _ Hr); lia end | exact RK | unfold AFREE_STACK; pose proof LO'; lia | idtac ]. all: rewrite
                    ?unsigned_lit by lia; unfold AFREE_PC; lia. }
        cbv beta. intros [] st' RNG' ms' [SOE PO].
        destruct PO as (LE & w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 &
          ST3 & HPR3 & HSP3 & HEAP3).
        rewrite ?(unsigned_lit (usp + -80)) in ST3, HPR3, HSP3 by lia.
        fix_ret. cbn [aps_m aset_m fst] in HEAP3.
        pose proof (AI_hb_ids AI _ _ _ _ _ P) as ND.
        rewrite (lb_remove_headA q D plen LB ND) in HPR3, HEAP3.
        destruct (BASE_after_dpost LB (usp + -80) m m3 HPR3 HSP3 ltac:(lia) ltac:(lia) ltac:(clear -SP16 G4;
          Z.div_mod_to_equations; lia)
                    ltac:(intros bb Hb; exact Hb) 0 st st' _ _ BA HEAP3 SOE MI3 ST3) as (FR3 & _ & _ & _ & _ & _ & _ &
                      SO3 & RK3 & GU3 & CB3 & AX3 & DP3).
        split; [exact LE|]. do 16 eexists. exists m3.
        split; [reflexivity|]. split; [exact HEAP3|]. split; [exact FR3|]. split; [exact MI3|]. split; [exact ST3|].
        split; [exact SO3|]. split; [exact RK3|]. split; [exact GU3|]. split; [exact DP3|]. split; [exact CB3| exact
          AX3].
      -
        apply implMA_ret.
        eapply evtF_mono.
        { eapply (DFREEN L RNG) with (lo := lo); try reflexivity; rewrite ?(unsigned_lit (usp + -80)) by lia;
            first [ exact P | exact MI | exact ST | exact BOT | exact UF1 | exact UF0 | exact RGtop | match goal with Hr
              : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _ Hr); lia end | unfold AFREE_STACK; pose proof
              LO'; lia | idtac ].
          all: rewrite ?unsigned_lit by lia; unfold AFREE_PC; lia. }
        cbv beta. intros ms' PO.
        destruct PO as (w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3
          & HPR3 & HSP3 & HEAP3).
        rewrite ?(unsigned_lit (usp + -80)) in ST3, HPR3, HSP3 by lia. fix_ret.
        destruct (BASE_after_dpost LB (usp + -80) m m3 HPR3 HSP3 ltac:(lia) ltac:(lia) ltac:(clear -SP16 G4;
          Z.div_mod_to_equations; lia)
                    ltac:(intros bb Hb; exact Hb) 0 st st _ _ BA HEAP3 eq_refl MI3 ST3) as (FR3 & _ & _ & _ & _ & _ & _
                      & SO3 & RK3 & GU3 & CB3 & AX3 & DP3).
        split; [apply fp_le_refl|]. do 16 eexists. exists m3.
        split; [reflexivity|]. split; [exact HEAP3|]. split; [exact FR3|]. split; [exact MI3|]. split; [exact ST3|].
        split; [exact SO3|]. split; [exact RK3|]. split; [exact GU3|]. split; [exact DP3|]. split; [exact CB3| exact
          AX3]. }
    cbv beta. intros [] st' RNG' ms' (LE & x1' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' &
      t4' & t5' & t6' & m' & -> & P' & [j0' FR'] & MI' & ST' & SO' & RK' & GU' & DP' & CB' & AX').
    apply implMA_ret.
    pose proof (RNGS_mono _ _ LE RG) as (RGstk' & _).
    zstep. zstep. zstep.
    match goal with |- context [Z_to_bv 64 (Z.land ?e 78)] =>
      replace (Z.land e 78) with (retv b)
        by (unfold retv; assert (Eb : b = 0 \/ b = 1) by lia; destruct Eb as [-> | ->]; vm_compute; reflexivity) end.
    do 9 zstep. release_frame FR' ST' (bv_unsigned sp). zstep. zstep.
    apply evtF_done. unfold atarget_run_postA. split; [eapply fp_le_trans; [exact LE00| exact LE]|].
    destruct (drv_got_of_aheap AI _ _ _ _ _ P') as (_ & _ & _ & GSSP').
    do 14 eexists. exists F, fc, m'.
    split; [reflexivity|].
    split; [unfold retv; destruct (b =? 0); lia|]. split; [exact MI'|]. split; [exact FRM|]. split; [exact ST'|].
    split; [exact DP'|]. split; [exact P'|]. split; [exact SO'|]. split; [split; [exact GSSP'| exact GU']|]. split;
      [exact RK'|].
    split; [exact AX'| exact CB'].
  Qed.
  Lemma implMA_retb : forall {X Y} RNG (a : X) (f : X -> @Monad.M APS Y) (s : APS) Q ms,
    implMA RNG (f a) s Q ms -> implMA RNG (Monad.mbind (Monad.mret a) f) s Q ms.
  Proof using . ltac2:(PinC.pin_clear [@m; @m']). intros X Y RNG a f s Q ms H. exact H. Qed.
  Definition PRE1 (RNG : footprint) (s : APS) (m : amem) : Prop :=
    AHEAP AI L RNG (aps_m s) LB m /\ RNGS RNG /\ BASE 0 s m /\ bytes_at bsegs m A (zbytes content).
  Notation EST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 SPF gp tpv t0 t1 t2 (Z_to_bv 64 plen) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 x19 (Z_to_bv 64 AINIT_FLAG) (Z_to_bv 64 calls) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).
  Lemma trun_empty : forall RNG s x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : amem),
    plen = 0 -> frm0 fc -> PRE1 RNG s m ->
    implMA RNG (runA AAllocAsan cfg payload) s (POST s RNG00) (EST 0x80374 x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 t3 t4 t5 t6 F fc m).
  Proof using rc AI rng_fs rng_fs_mono DRV_CI DFREE DFREEN ASHENV FUZZ HSTRN L RNG00 rstk ra sp gp s0 s1 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 m0 LB A cap Lc content lo canary HLBH FC LC CAP L0 L6 SP16 SPG BOT CEIL SPHI LO RSlo RShi RSceil
    HUL UF1 UF0 HLB CI_WF. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @DFREE; @DFREEN; @ASHENV;
    @FUZZ; @HSTRN; @L; @RNG00; @rstk; @ra; @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m0;
    @LB; @A; @cap; @Lc; @content; @lo; @canary; @HLBH; @FC; @LC; @CAP; @L0; @L6; @SP16; @SPG; @BOT; @CEIL; @SPHI; @LO;
    @RSlo; @RShi; @RSceil; @HUL; @UF1; @UF0; @HLB; @CI_WF; @m; @m']).
    intros until m. intros PZ FRM (P & RG & BA & CT).
    pose proof facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY).
    unfold runA, ProgramModel.Adapter.target_run. rewrite PLEN. replace (plen =? 0) with true by (symmetry; apply
      Z.eqb_eq; exact PZ).
    change (1 + Z.land cfg 3) with calls.
    apply implMA_retb. cbv beta iota.
    unfold AINIT_FLAG. apply implMA_from_evtF. zstep. zstep. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (calls_loop (Z.to_nat calls) None 0 x19 RNG); [lia| lia| exact PZ|].
      unfold RUNST0. do 16 eexists. exists F, fc, m. rewrite Z2Nat.id by lia.
      split; [cbn [dptr oreg]; unfold AEMPTY, AINIT_FLAG; reflexivity|].
      split; [exact FRM|]. split; [exact P|]. split; [exact RG|]. split; [exact BA|].
      assert (PE : payload = []). { apply length_zero_iff_nil. unfold zlength in PLEN. lia. }
      cbn [dptr]. rewrite PE. cbn [zbytes map]. apply bytes_at_nil. unfold AEMPTY. lia. }
    cbv beta. intros b st' RNG' ms' R. apply (run_tail None b RNG' st' ms' R).
  Qed.
  Lemma implMA_bind_assoc : forall {X Y W} RNG (ma : @Monad.M APS X) (g : X -> @Monad.M APS Y) (f : Y -> @Monad.M APS W) s Q ms,
    implMA RNG (Monad.mbind ma (fun a => Monad.mbind (g a) f)) s Q ms -> implMA RNG (Monad.mbind (Monad.mbind ma g) f) s Q ms.
  Proof using . ltac2:(PinC.pin_clear [@m; @m']).
    intros X Y W RNG ma g f s Q ms H. unfold implMA, Monad.mbind, ebind in *.
    apply implF_bind_assoc. eapply implF_bind_cong; [| exact H].
    intros [|[a s']] RNG' ms'; cbn [ITree.bind fst snd]; intros H'; exact H'.
  Qed.
  Lemma trun_copy : forall RNG s x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : amem),
    plen <> 0 -> frm0 fc -> PRE1 RNG s m ->
    implMA RNG (runA AAllocAsan cfg payload) s (POST s RNG00) (EST 0x80328 x1 t0 t1 t2 (Z_to_bv 64 PAY) a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 t3 t4 t5 t6 F fc m).
  Proof using rc AI rng_fs rng_fs_mono DRV_CI DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN L RNG00 rstk ra sp gp s0 s1 s2 s3
    s4 s5 s6 s7 s8 s9 s10 s11 m0 LB p A cap Lc content lo canary INLB HLBH FC LC CAP L0 L6 SP16 SPG BOT CEIL SPHI LO
    RSlo RShi RSceil HUL UM1 UF1 UM0 UF0 HLB CI_WF. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @DRV_CI;
    @DMALLOC; @DFREE; @DFREEN; @ASHENV; @FUZZ; @HSTRN; @L; @RNG00; @rstk; @ra; @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5;
    @s6; @s7; @s8; @s9; @s10; @s11; @m0; @LB; @p; @A; @cap; @Lc; @content; @lo; @canary; @INLB; @HLBH; @FC; @LC; @CAP;
    @L0; @L6; @SP16; @SPG; @BOT; @CEIL; @SPHI; @LO; @RSlo; @RShi; @RSceil; @HUL; @UM1; @UF1; @UM0; @UF0; @HLB; @CI_WF;
    @m; @m']).
    intros until m. intros PZ FRM (P & RG & BA & CT). pose proof BA as (FR & HI & ROD & RCS & RCB & MI & ST & SO & RK &
      GU & CB & AX2 & DP).
    pose proof facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY). pose proof geo as (G1 & G2 & G3 & G4 & G5).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & LE00).
    pose proof (bytes_at_bound _ _ _ _ CT) as CTB. rewrite zbytes_length in CTB.
    assert (PLEN' : Z.of_nat (length payload) = plen) by (unfold zlength in PLEN; exact PLEN).
    pose proof LC as LC'. pose proof L6 as L6'. unfold zlength in LC', L6'.
    pose proof (AI_block AI _ _ _ _ _ p A cap P INLB) as (_ & BR & RGA & RGAS & SHA & WRA & _ & (RLO & RHI & AR1 & AR2 &
      AR3 & AR4 & ARR & ARW)).
    pose proof BR as (BQ1 & BQ2 & BQ3 & BQ4). pose proof (ablk_lin _ _ BQ1) as (BK1 & BK2 & BK3 & BK4). unfold AIMG_HI
      in BK1.
    unfold runA, ProgramModel.Adapter.target_run. rewrite !PLEN.
    replace (plen =? 0) with false by (symmetry; apply Z.eqb_neq; exact PZ).
    change (1 + Z.land cfg 3) with calls.
    apply implMA_bind_assoc.
    unfold FRAME in FR. destruct FR as [j0 FR].
    unfold AINIT_FLAG. apply implMA_from_evtF. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (dmalloc_M AI DMALLOC L RNG) with (lo := lo); try reflexivity; rewrite ?(unsigned_lit (usp + -80)) by lia;
        first [ exact P | exact MI | exact ST | exact BOT | exact UM1 | exact UM0
              | exact RGtop | exact RK | match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _
                Hr); lia end | unfold AMALLOC_STACK; pose proof LO'; lia | unfold AREQMAX; lia | idtac ].
      all: rewrite ?unsigned_lit by lia; unfold AMALLOC_PC; lia. }
    cbv beta. intros r s1' RNG1 ms1 [SOE PO].
    destruct PO as (LE1 & u0 & u1 & u2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MI1 &
      ST1 & HPR & HSP & RR).
    rewrite ?(unsigned_lit (usp + -80)) in ST1, HPR, HSP by lia.
    fix_ret. cbn [aps_m aset_m fst snd] in RR.
    destruct r as [nb|]; [| destruct RR].
    destruct RR as (A' & junk' & -> & BR' & HEAP1 & NBLK & RGN & RGNS & _).
    pose proof BR' as (BN1 & BN2 & BN3 & BN4). pose proof (ablk_lin _ _ BN1) as (BL1 & BL2 & BL3 & BL4). unfold AIMG_HI
      in BL1.
    assert (RG1 : RNGS RNG1) by (eapply RNGS_mono; [exact LE1| exact RG]).
    pose proof RG1 as (RGstk1 & RGtop1 & RGimg1 & RGimsh1 & RGfs1 & RRS1 & RRF1 & RRB1 & LE01).
    pose proof (magree_of_dpost _ _ _ _ _ HPR HSP) as AG1.
    assert (BA1 : BASE 0 s1' m1).
    { eapply (BASE_after_dpost LB (usp + -80) m m1 HPR HSP); [lia| lia| clear -SP16 G4; Z.div_mod_to_equations; lia|
      intros bb Hb; exact Hb| exact BA| exact HEAP1| exact SOE| exact MI1| exact ST1]. }
    pose proof BA1 as (FR1 & _). unfold FRAME in FR1. destruct FR1 as [j1 FR1].
    assert (CT1 : bytes_at bsegs m1 A (zbytes content)).
    { eapply bytes_at_magree; [exact AG1| exact CT|]. intros a Ha. left. right; right; left. exists (HB p A cap). split;
      [exact INLB|]. cbn. rewrite zbytes_length in Ha. lia. }
    pose proof (AI_hb_ids AI _ _ _ _ _ HEAP1) as ND.
    assert (DISJ : A' + plen <= A \/ A + cap <= A').
    { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB nb A' plen) (HB p A cap) HEAP1 ltac:(left; reflexivity)
      ltac:(right; exact INLB)) as D.
      cbn [ab_addr ab_size] in D. apply D. intros E. injection E. intros _ _ Eid.
      unfold hb_ids in ND. cbn [flat_map ab_kind] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI.
        rewrite Eid.
      apply in_flat_map. exists (HB p A cap). split; [exact INLB| left; reflexivity]. }
    assert (PB : bytes_at bsegs m1 PAY (zbytes payload)).
    { rewrite <- (firstn_skipn (Z.to_nat (6 + Lc)) (zbytes content)) in CT1. apply bytes_at_app in CT1. destruct CT1 as
      [_ X].
      rewrite length_firstn, zbytes_length in X. unfold payload, zbytes. rewrite <- skipn_map. unfold zbytes in X.
      replace (A + Z.of_nat (Nat.min (Z.to_nat (6 + Lc)) (length content))) with PAY in X by (rewrite EPAY; lia). exact
        X. }
    apply implMA_retb. cbv beta iota.
    apply implMA_from_evtF.
    zstep. if_cases K1; zify_cond K1; [exfalso; rewrite ?unsigned_lit in K1 by lia; atop_facts; lia|]. clear K1.
    zstep. zstep. zstep.
    zstep. zstep.
    assert (EPP : PAY + plen = A + zlength content) by (unfold PAY, plen; lia).
    pose proof (AI_block AI _ _ _ _ _ p A cap HEAP1 ltac:(right; exact INLB)) as (_ & _ & RGA1 & _ & SHA1 & _ & _ &
      (RLOa & RHIa & Aa1 & Aa2 & Aa3 & Aa4 & ARRa & ARWa)).
    pose proof (AI_block AI _ _ _ _ _ nb A' plen HEAP1 ltac:(left; reflexivity)) as (_ & _ & _ & _ & SHN1 & _ & _ &
      (RLOb & RHIb & Ab1 & Ab2 & Ab3 & Ab4 & ARRb & ARWb)).
    pose proof (block_hull RNG1 m1 PAY plen RLOa RHIa ltac:(lia) Aa1 Aa2 ltac:(lia) ltac:(lia) ltac:(lia) ARRa ARWa) as
      (HRa & HWa & Ha1 & Ha2 & Ha3 & Ha4 & Ha5 & Ha6).
    pose proof (block_hull RNG1 m1 A' plen RLOb RHIb ltac:(lia) Ab1 Ab2 ltac:(lia) ltac:(lia) ltac:(lia) ARRb ARWb) as
      (HRb & HWb & Hb1 & Hb2 & Hb3 & Hb4 & Hb5 & Hb6).
    assert (UPa : unpoisoned m1 PAY (PAY + plen)).
    { eapply unpoisoned_sub; [apply (ablock_unpoisoned m1 A cap SHA1); first [clear -BQ4; Z.div_mod_to_equations; lia |
      lia] | lia | lia]. }
    assert (UPb : unpoisoned m1 A' (A' + plen)).
    { apply (ablock_unpoisoned m1 A' plen SHN1); first [clear -BN4; Z.div_mod_to_equations; lia | lia]. }
    pose proof (AI_rtcells AI _ _ _ _ _ HEAP1) as (_ & Rgot & Rric & Rmem & Rshb & _ & Rini & Rlay & _).
    pose proof (hull_props PAY plen ltac:(lia)) as (_ & _ & _ & _ & Pa5 & Pa6). pose proof (hull_props A' plen
      ltac:(lia)) as (_ & _ & _ & _ & Pb5 & Pb6).
    assert (EuP : bv_unsigned (Z_to_bv 64 PAY) = PAY) by (apply unsigned_lit; lia).
    assert (EuL : bv_unsigned (Z_to_bv 64 plen) = plen) by (apply unsigned_lit; lia).
    assert (EuA : bv_unsigned (Z_to_bv 64 A') = A') by (apply unsigned_lit; lia).
    name_sp sp (-80)%Z.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply evtF_cut; [eapply (memcpy_i_spec RNG1) with (RLO1 := hull_lo PAY) (RHI1 := hull_hi PAY plen) (RLO2 :=
        hull_lo A') (RHI2 := hull_hi A' plen) | ] end.
    all: lazymatch goal with
         | |- forall _, _ => idtac
         | |- _ => rewrite ?Hsp, ?EuP, ?EuL, ?EuA; rewrite ?unsigned_lit by lia
         end.
    all: lazymatch goal with
         | |- forall _, _ => idtac
         | |- mem_inv _ _ => exact MI1
         | |- stk _ _ _ _ => exact ST1
         | |- bytes_at _ _ _ _ => exact PB
         | |- rw_cells _ _ _ [CB _ _] => exact NBLK
         | |- rw_cells _ _ _ _ => assumption
         | |- length _ = _ => rewrite zbytes_length; lia
         | |- app_blk _ _ => first [ eapply ablk_app_blk; [exact BN1| lia] | eapply ablk_app_blk; [eapply ablk_sub;
           [exact BQ1| unfold PAY; lia| lia]| lia] | unfold app_blk, KLOW, KHIGH, KEND in *; lia ]
         | |- unpoisoned _ _ _ => assumption
         | |- wr_at _ _ _ _ => assumption
         | |- rng _ (shad _) _ => assumption
         | |- rng _ lo _ => eapply rng_sub'; [exact RGstk1| lia]
         | |- rng _ PAY _ => eapply rng_sub'; [exact RGA1| lia]
         | |- rng _ _ _ => assumption
         | |- _ /\ _ => unfold KEND in *; repeat match goal with |- _ /\ _ => split end; lia
         | |- _ => unfold KHIGH in *; lia
         end.
    cbv beta. intros ms2 PO.
    destruct PO as (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & -> & MUc & WMc & MI2 &
      ST2 & NB2 & _).
    rewrite ?Hsp in MUc. rewrite ?Hsp in ST2. unname_sp.
    rewrite !(unsigned_lit A') in MUc, NB2 by lia. rewrite !(unsigned_lit plen) in MUc, NB2 by lia.
    replace (bv_unsigned sp + -64 - 2240) with (bv_unsigned sp + -2304) in MUc by lia.
    clear PB CT1 NBLK ST1.
    transport_after_call bsegs m1 m2 MUc WMc.
    fix_ret.
    assert (P2 : AHEAP AI L RNG1 (aps_m s1') (HB nb A' plen :: LB) m2).
    { eapply (AI_frame AI); [exact HEAP1| exact MUc| exact WMc|].
      pose proof (AI_layout AI _ _ _ _ _ HEAP1) as (Y1 & Y2 & Y3 & Y4 & _). atop_facts.
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      - left. left. lia.
      - right; left. exists (HB nb A' plen). split; [left; reflexivity| cbn; lia]. }
    assert (IV2 : INV0 (Some (nb, A')) s1' m2).
    { split.
      - eapply (BASE_after_munch 0 s1' _ m1 m2 BA1 MUc WMc); [| | | | exact MI2| exact ST2].
        + unfold appW. constructor; [cbn; unfold KLOW, KHIGH; lia|]. constructor; [cbn; pose proof BN1 as BN1'; unfold
          ablk, AIMG_HI, KLS in BN1'; unfold KLOW, KHIGH, KEND; first [clear - BN1' BN2 BN3; lia| lia]| constructor].
        + intros a Ha. cbn. pose proof BN1 as BN1'; unfold ablk, AIMG_HI, KLS in BN1'. first [clear - Ha BN1' BN3 CEIL
          G3; atop_facts; lia| lia].
        + intros a Ha. cbn. lia.
        + intros b a Hb R. cbn.
          pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB nb A' plen) b HEAP1 ltac:(left; reflexivity) ltac:(right;
            exact Hb)) as D.
          cbn [ab_addr ab_size] in D. destruct (HLB b Hb) as (B1 & B2 & B3). atop_facts.
          assert (NE : HB nb A' plen <> b).
          { intros E. unfold hb_ids in ND. cbn [flat_map ab_kind] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI
            _]. apply NI.
            subst b. apply in_flat_map. exists (HB nb A' plen). split; [exact Hb| left; reflexivity]. }
          specialize (D NE). first [clear - D R B3 CEIL G3; lia| lia].
      - cbn [dptr]. apply (rw_cells_bytes_at bsegs) in NB2. cbn [cells_bytes cbytes app] in NB2. rewrite app_nil_r in
        NB2. exact NB2. }
    clear MUc WMc.
    zstep. zstep. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (calls_loop (Z.to_nat calls) (Some (nb, A')) 0 x19 RNG1); [lia| lia| cbn; lia|].
      unfold RUNST0. do 16 eexists. exists F, fc, m2. rewrite Z2Nat.id by lia.
      split; [cbn [dptr oreg]; unfold AINIT_FLAG; reflexivity|].
      split; [exact FRM|]. split; [exact P2| split; [exact RG1| exact IV2]]. }
    cbv beta. intros b st' RNG' ms'' R. apply (run_tail (Some (nb, A')) b RNG' st' ms'' R).
  Qed.
  Lemma trun_main : forall (tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (s : APS),
    AHEAP AI L RNG00 (aps_m s) LB m0 -> bytes_at bsegs m0 A (zbytes content) -> atrun_cells0 m0 -> harness_invA m0 ->
    stk bsegs m0 lo usp -> mem_inv bsegs m0 -> frm0 fc ->
    stdout_file m0 (aps_so s) -> ssp_cells m0 canary -> aps_ok L s ->
    rclean m0 rstk -> rodata_sh0 m0 -> rclean m0 RBstdout ->
    tp = tpv -> a0 = wz (A + 2) -> a1 = wz Lc -> a2 = wz PAY -> a3 = wz plen ->
    rng RNG00 lo (usp + 128 - lo) -> rng RNG00 lo (al_top L - lo) -> rng_aimg RNG00 -> rng_aimg_sh RNG00 -> rng_fs L RNG00 ->
    rrng RNG00 rstk -> rrng RNG00 RFMT -> rrng RNG00 RBstdout ->
    implMA RNG00 (runA AAllocAsan cfg payload) s (POST s RNG00)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ATARGET_RUN) fc None m0 (seg_rom bsegs)).
  Proof using rc AI rng_fs rng_fs_mono DRV_CI DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN ATEXIT L RNG00 rstk ra sp gp s0 s1
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m0 LB p A cap Lc content lo canary INLB HLBH FC LC CAP L0 L6 SP16 SPG BOT CEIL SPHI
    LO RSlo RShi RSceil HUL UM1 UF1 UM0 UF0 HLB CI_WF. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @DRV_CI;
    @DMALLOC; @DFREE; @DFREEN; @ASHENV; @FUZZ; @HSTRN; @ATEXIT; @L; @RNG00; @rstk; @ra; @sp; @gp; @s0; @s1; @s2; @s3;
    @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m0; @LB; @p; @A; @cap; @Lc; @content; @lo; @canary; @INLB; @HLBH; @FC;
    @LC; @CAP; @L0; @L6; @SP16; @SPG; @BOT; @CEIL; @SPHI; @LO; @RSlo; @RShi; @RSceil; @HUL; @UM1; @UF1; @UM0; @UF0;
    @HLB; @CI_WF; @AG; @m; @m']).
    intros until s. intros P0 CT TR0 HI0 ST0 MI0 FRM SO0 [GS0 GU0] RK RCS0 ROD0 RCB0 -> -> -> -> -> RGstk RGtop RGimg
      RGimsh RGfs RRS RRF RRB.
    pose proof facts as (PL0 & PLM & PLEN & CFG & CALLS & EPAY). pose proof geo as (G1 & G2 & G3 & G4 & G5).
    pose proof (bytes_at_bound _ _ _ _ CT) as CTB. rewrite zbytes_length in CTB.
    assert (PLEN' : Z.of_nat (length payload) = plen) by (unfold zlength in PLEN; exact PLEN).
    pose proof LC as LC'. pose proof L6 as L6'. unfold zlength in LC', L6'.
    destruct (HLB _ INLB) as (BA1 & BA2 & BA3). cbn [ab_addr ab_size] in BA1, BA2, BA3.
    destruct (drv_got_of_aheap AI _ _ _ _ _ P0) as (_ & _ & GFI0 & _).
    apply implMA_from_evtF.
    eapply trun_init; [exact ST0| exact MI0| exact TR0| exact GFI0| exact RGstk| exact RGimg|].
    intros m1 x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR ST1 MU WM MI1 IF1 CB1 AX1.
    unfold AATX, AATX_N in MU.
    pose proof (magree_of_munch bsegs _ _ _ MU WM) as AG.
    assert (OUT : forall a, (a < usp - 128 /\ ~ (AINIT_FLAG <= a < AINIT_FLAG + 1) /\ ~
      (Symbols.AsanUbsan.s_finished_atexit <= a < Symbols.AsanUbsan.s_finished_atexit +
      544)) \/ usp <= a ->
                            outside [(usp - 128, usp); (AINIT_FLAG, AINIT_FLAG + 1);
                              (Symbols.AsanUbsan.s_finished_atexit, Symbols.AsanUbsan.s_finished_atexit + 544)] a).
    { intros a Ha. unfold AINIT_FLAG in *. cbn. lia. }
    assert (AW : appW [(usp - 128, usp); (AINIT_FLAG, AINIT_FLAG + 1); (Symbols.AsanUbsan.s_finished_atexit,
      Symbols.AsanUbsan.s_finished_atexit + 544)]).
    { unfold appW, AINIT_FLAG. constructor; [cbn; unfold KLOW, KHIGH; lia|]. constructor; [cbn; unfold KLOW, KHIGH;
      lia|]. constructor; [cbn; unfold KLOW, KHIGH; lia| constructor]. }
    assert (P1 : AHEAP AI L RNG00 (aps_m s) LB m1).
    { eapply (AI_frame AI); [exact P0| exact MU| exact WM|].
      pose proof (AI_layout AI _ _ _ _ _ P0) as (Y1 & Y2 & Y3 & Y4 & _). atop_facts.
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left. left. lia.
      - left. right; left. exists (Symbols.AsanUbsan.s_target_run_initialized, 0x5d4170). split; [apply DRV_CI; unfold
        drv_img_ranges; cbn; clear; tauto|
        cbn [fst snd]; unfold AINIT_FLAG; lia].
      - left. right; left. exists (Symbols.AsanUbsan.s_finished_atexit, 0x5f4d00). split; [apply DRV_CI; unfold
        drv_img_ranges; cbn; clear; tauto|
        cbn [fst snd]; lia]. }
    assert (CT1 : bytes_at bsegs m1 A (zbytes content)).
    { eapply bytes_at_magree; [exact AG| exact CT|]. intros a Ha. apply OUT. left. rewrite zbytes_length in Ha. unfold
      AINIT_FLAG in *. lia. }
    assert (BA : BASE 0 s m1).
    { split; [exact FR|]. split.
      { eapply harness_invA_magree; [exact AG| | exact HI0]. intros a Ha. apply OUT. unfold AINIT_FLAG. lia. }
      split; [eapply rodata_sh0_frame; [exact ROD0| exact MU| exact WM| exact AW]|].
      split; [eapply rclean_transport; [exact RCS0| exact MU| exact WM| exact AW]|].
      split; [eapply rclean_transport; [exact RCB0| exact MU| exact WM| exact AW]|].
      split; [exact MI1|]. split; [exact ST1|].
      split. { eapply stdout_file_magree; [exact AG| | exact SO0]. intros a Ha. apply OUT. left. rewrite ?RSTDOUT_eq,
        ?RSTDOUT_BUF_eq in Ha. unfold AINIT_FLAG. lia. }
      split; [exact RK|].
      split. { eapply rw_cells_magree; [exact AG| exact GU0|]. intros a Ha. apply OUT. left. unfold ssp_guard,
        AINIT_FLAG in *. cbn in Ha. lia. }
      split; [exact CB1|]. split; [exact AX1|].
      intros a Ha Hc Hx. apply AG; [exact Ha|]. apply OUT. unfold atrun_ivs in Hx. cbn [rin_ivs] in Hx. unfold
        AINIT_FLAG, AATX, AATX_N in *.
      destruct Hc as [Hc|Hs].
      - destruct Hc as [X|[X|[(b & Hb & R)|(a' & X & ->)]]].
        + right. lia.
        + left. destruct X as (iv & Hiv & R). pose proof (AI_aci_img AI iv Hiv). unfold AIMG_HI in *. lia.
        + left. pose proof (HLB _ Hb) as (B1 & B2 & B3). atop_facts. lia.
        + left. rewrite shad_div. unfold ASHOFF.
          assert (R : 0 <= a' < 2^47).
          { destruct X as [X|[(iv & Hiv & R)|(c & FA & n & Hin & R)]]; [atop_facts; lia| |].
            - pose proof (AI_aci_img AI iv Hiv). pose proof (CI_WF iv Hiv). unfold AIMG_HI in *. lia.
            - destruct (HLB _ Hin) as (B1 & B2 & B3). cbn in B1, B2, B3. atop_facts. lia. }
          rewrite shad_div in Ha, Hx. unfold ASHOFF in Ha, Hx. Z.div_mod_to_equations. lia.
      - left. rewrite !shad_div in Hs. unfold ASHOFF in *. Z.div_mod_to_equations. lia. }
    assert (PRE : PRE1 RNG00 s m1).
    { split; [exact P1|]. split; [| split; [exact BA| exact CT1]].
      unfold RNGS, rrng in *. repeat match goal with |- _ /\ _ => split end; first [assumption | apply fp_le_refl]. }
    pose proof (AI_block AI _ _ _ _ _ p A cap P1 INLB) as (_ & _ & RGA & _).
    clear AG OUT MU WM CT SO0 P0 ST0 MI0 TR0 HI0 RCS0 ROD0 RCB0 GS0 GU0 GFI0 CB1 AX1.
    zstep. if_cases KL; zify_cond KL.
    -
      assert (EC : calls = 1) by (unfold calls, cfg; replace (0 <? Lc) with false by (symmetry; apply Z.ltb_ge; lia);
        reflexivity).
      zstep. zstep. if_cases KP; zify_cond KP.
      + apply evtF_done. rewrite <- EC.
        eapply trun_copy; [rewrite ?unsigned_lit in KP by lia; lia| exact FRM| exact PRE].
      + apply evtF_done. rewrite <- EC.
        eapply trun_empty; [rewrite ?unsigned_lit in KP by lia; lia| exact FRM| exact PRE].
    -
      destruct (nth_error content 2) as [c2|] eqn:EC2; [| exfalso; apply nth_error_None in EC2; lia].
      pose proof (proj1 (Forall_forall _ _) FC c2 (nth_error_In _ _ EC2)) as C2R. cbn beta in C2R.
      pose proof (u8ro_read bsegs m1 A (zbytes content) 2 (Z_to_bv 8 c2) (Z_to_bv 64 (A + 2)) CT1
                    ltac:(unfold zbytes; rewrite nth_error_map; try change (Z.to_nat 2) with 2%nat; rewrite EC2;
                      reflexivity) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
      zstep. clear RD.
      zstep. zstep.
      assert (EC : calls = Z.land c2 3 + 1).
      { unfold calls, cfg. replace (0 <? Lc) with true by (symmetry; apply Z.ltb_lt; lia). unfold znth.
        destruct (Z.ltb_spec 2 0); [lia|]. change (Z.to_nat 2) with 2%nat. rewrite (nth_error_nth _ _ _ EC2). lia. }
      replace (bv_unsigned (Z_to_bv 8 c2)) with c2
        by (rewrite Z_to_bv_unsigned; unfold bv_wrap; symmetry; apply Z.mod_small; unfold bv_modulus; cbn; lia).
      replace (Z.land c2 3 + 1) with calls by lia.
      zstep. if_cases KP; zify_cond KP.
      + apply evtF_done. eapply trun_empty; [rewrite ?unsigned_lit in KP by lia; lia| exact FRM| exact PRE].
      + apply evtF_done. eapply trun_copy; [rewrite ?unsigned_lit in KP by lia; lia| exact FRM| exact PRE].
  Qed.
End RUN.
Theorem atarget_run_proofA (AI : AMallocIface) (rng_fs : alayout -> footprint -> Prop) :
  (forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R') ->
  (forall iv, In iv drv_img_ranges -> In iv (aci AI)) ->
  (forall iv, In iv (aci AI) -> 0 <= fst iv) ->
  dmalloc_stmt AI -> dfree_stmt AI -> dfree_null_stmt AI -> ashenv_law AI ->
  fuzz_oneA_stmt AI rng_fs -> strnlen_a_stmt ->
  atarget_run_stmtA AI rng_fs.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @DRV_CI; @CI_WF; @DMALLOC; @DFREE; @DFREEN; @ASHENV; @FUZZ; @HSTRN; @ATEXIT;
  @L; @rstk; @ra; @sp; @gp; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @m; @LB; @p; @A; @cap; @Lc;
  @content; @lo; @canary; @INLB; @HLBH; @FC; @LC; @CAP; @L0; @L6; @BOT; @LO; @SPG; @SP16; @SPHI; @RSlo; @RShi; @RSceil;
  @HUL; @UM1; @UF1; @UM0; @UF0; @AI; @rng_fs; @m']).
  intros MONO DRV_CI CI_WF DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN.
  pose proof C8_2.AF_atexit_proof.atexit_guard_proofA as ATEXIT.
  intros L RNG rstk ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s LB p A cap Lc content lo canary.
  intros P0 INLB HLBH CT FC LC CAP L0 L6 TR0 HI0 ST0 BOT LO SPG SP16 SPHI MI0 FRM SO0 SSP RK RCS RSlo RShi RSceil ROD RCB -> -> -> -> -> HUL UM1 UF1 UM0 UF0
         RGstk RGtop RGimg RGimsh RGfs RRS RRF RRB.
  pose proof (AI_layout AI _ _ _ _ _ P0) as (Y1 & Y2 & Y3 & Y4 & _).
  eapply (trun_main AI rng_fs MONO DRV_CI DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN ATEXIT L RNG rstk ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
            m LB p A cap Lc content lo canary INLB HLBH FC LC CAP L0 L6 SP16 SPG BOT ltac:(lia) SPHI LO RSlo RShi RSceil HUL UM1 UF1 UM0 UF0
            (fun b Hb => AI_block_bounds AI _ _ _ _ _ b P0 Hb) CI_WF);
    first [ exact P0 | exact CT | exact TR0 | exact HI0 | exact ST0 | exact MI0 | exact FRM | exact SO0 | exact SSP | exact RK
          | exact RCS | exact ROD | exact RCB | exact RGstk | exact RGtop | exact RGimg | exact RGimsh | exact RGfs
          | exact RRS | exact RRF | exact RRB | reflexivity ].
Qed.
End CANSEC1.
End AD_target_run.
Module AD_diag.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import FmtFp Printf_model Printf_mlib Printf_pieces Printf_fmts F_fmt_fp_lib DrvAgree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit C8_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import MonadF.
Import C8_2.MonadF C8_2.MonadF2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Strnlen_iface.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Strnlen_iface
  BothStatementsAndOutput.F_printf_iface.
Import C8_2.F_fwritex_stderr C8_2.F_stdio_flush C8_2.F_vfprintf BothWalks.C8_9.F_vfprintf_stderr C8_2.Printf_bridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_iface.
Import C8_2.F_fwrite BothWalks.C8_9.I_printf_formats BothWalks.C8_9.I_printf_icpt C8_2.I_fwrite.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import ABase.
Import C8_1.ABase.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac is_zlit a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac lit_frames :=
  repeat match goal with
  | H : context [(bv_unsigned ?sp + ?a - ?b)%Z] |- _ =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a - b)%Z in replace (bv_unsigned sp + a - b)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp + ?a - ?b)%Z] =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a - b)%Z in replace (bv_unsigned sp + a - b)%Z with (bv_unsigned sp + v)%Z by lia
  | H : context [(bv_unsigned ?sp + ?a + ?b)%Z] |- _ =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a + b)%Z in replace (bv_unsigned sp + a + b)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp + ?a + ?b)%Z] =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a + b)%Z in replace (bv_unsigned sp + a + b)%Z with (bv_unsigned sp + v)%Z by lia
  | H : context [(bv_unsigned ?sp - ?a)%Z] |- _ =>
      is_zlit a; let v := eval vm_compute in (- a)%Z in replace (bv_unsigned sp - a)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp - ?a)%Z] =>
      is_zlit a; let v := eval vm_compute in (- a)%Z in replace (bv_unsigned sp - a)%Z with (bv_unsigned sp + v)%Z by lia
  end.
Ltac fix_ret := lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition AFPRINTF : Z := 0x426f0.
Definition AFWRITE : Z := 0x426d8.
Definition AFWRITE_DEPTH : Z := 2368.
Definition AFPRINTF_DEPTH : Z := 5664.
Section Fwrite.
  Context {St : Type}.
  Definition afwrite_diag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (canary : word) (m : amem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (bv_unsigned sp)
      /\ stderr_wfile0 m'
      /\ ssp_cells m' canary
      /\ st' = st.
  Definition afwrite_diag_stmt : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : St) (lo : Z) (canary : word) (A : Z) (s : list Z),
      stderr_wfile0 m ->
      bytes_at bsegs m A (zb s) -> Forall (fun c => 0 <= c < 256) s -> 0 < zlength s < 2^31 ->
      a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 (zlength s) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 RSTDERR ->
      0x10000 + 64 <= A -> A + zlength s + 64 <= 0x20cc0 ->
      stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AFWRITE_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv bsegs m ->
      ashenv m -> rodata_sh0 m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rrng RNG RFMT ->
      implAM RNG (stderr_fwrite s : M St unit) st
             (afwrite_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m st)
             (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 AFWRITE) fc None m (seg_rom bsegs)).
  Theorem afwrite_diag_proof : afwrite_diag_stmt.
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    unfold afwrite_diag_stmt. intros until s. intros SF BY HF LEN -> -> -> -> ALO AHI ST LO KH SPHI SSP MI ENV ROD RGstk RGimg RRF.
    unfold AFWRITE_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof ENV as (Hgot & Hric & Hshb & Hini & Hlay & Hrmem & Hrpf & Hrwcs & Hrread & Hrfw & _).
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. rewrite zb_length in AB. unfold zlength in *.
    unfold AFWRITE. ienterF.
    zs.
    eapply evtF_cut.
    { eapply (fwrite_i_pre RNG); first [exact MI | exact ST | lia | exact KH | exact Hini | exact Hrfw | exact RGimg | exact RGstk]. }
    cbv beta. intros ms1 MID.
    destruct MID as (u0 & u1 & u2 & x14 & x15 & x16 & x17 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1 & STM1 & FR1 & INI1).
    apply evtF_done.
    pose proof (magree_of_munch bsegs _ _ _ MU1 WM1) as AG1.
    assert (OUT1 : forall a, a < bv_unsigned sp - 2144 -> outside [(bv_unsigned sp - 2144, bv_unsigned sp)] a) by (intros a Ha; cbn; lia).
    assert (SF1 : stderr_wfile0 m1).
    { destruct SF as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
      eapply rw_cells_magree; [exact AG1 | exact Hc | intros a Ha; apply OUT1; cbn in Ha; lia]. }
    assert (BY1 : bytes_at bsegs m1 A (zb s)).
    { eapply bytes_at_magree; [exact AG1 | exact BY | intros a Ha; apply OUT1; rewrite zb_length in Ha; lia]. }
    assert (SSP1 : ssp_cells m1 canary).
    { destruct SSP as [G1 G2]. split; (eapply rw_cells_magree; [exact AG1 | eassumption | intros a Ha; apply OUT1; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]). }
    eapply implAM_post_evt.
    { eapply (fwrite_diag_proof (St:=St) RNG) with (lo := lo) (s := s); first
        [ exact towrite_proof | exact SF1 | exact BY1 | exact HF | reflexivity | exact ST1 | exact SSP1 | exact MI1 | exact RGimg | idtac ];
        rewrite ?unsigned_lit by lia; unfold zlength, FWRITE_DEPTH, GLOBALS_TOP;
        first [ exact BY1 | exact ST1 | reflexivity | lia | eapply rng_sub'; [exact RGstk | lia] | eapply rng_sub'; [exact RGimg | lia] ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & SF2 & SSP2 & ->).
    rewrite ?unsigned_lit in MU2, ST2 by lia. fix_ret.
    pose proof (magree_of_munch bsegs _ _ _ MU2 WM2) as AG2.
    assert (OUT2 : forall a, (bv_unsigned sp - 2128 <= a /\ a < 2^47) \/ (a < 0x5f7000 /\ ~ (RSTDERR <= a < RSTDERR + 232)) ->
                             outside [(lo, bv_unsigned sp - 2128); (RSTDERR, RSTDERR + 232)] a) by (intros a Ha; cbn; lia).
    assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp - 56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_magree; [exact AG2 | exact FR1 | intros a Ha; apply OUT2; cbn in Ha; lia]. }
    assert (STM2 : stk bsegs m2 (bv_unsigned sp - 2128) (bv_unsigned sp - 56)).
    { eapply stk_transport_disjoint; [exact STM1 | exact MU2 | exact WM2 | cbn; lia]. }
    assert (MU02 : munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m2).
    { apply (munch_trans _ m m1 m2).
      - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
      - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    pose proof (wmono_trans _ _ _ _ WM1 WM2) as WM02.
    assert (AW : appW [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]) by solve_appW.
    xport_env ENV MU02 WM02 as ENV2. pose proof (rodata_sh0_frame _ _ _ ROD MU02 WM02 AW) as ROD2.
    pose proof ENV2 as (Hgot2 & _ & Hshb2 & _ & Hlay2 & _).
    pose proof (rodata_sh0_rclean _ ROD2) as RCF2. destruct (rclean_shclean _ _ RCF2) as (UNP2 & _ & _ & APB2). cbn [r_lo r_hi r_rlo r_rhi RFMT] in UNP2, APB2.
    destruct ROD2 as [_ WRF2].
    eapply evtF_cut.
    { eapply (fwrite_i_post RNG) with (lo := lo) (res := 1) (size := Z.of_nat (length s)) (N := Z.of_nat (length s)) (RLO := 0x10000) (RHI := 0x20cc0);
        rewrite ?unsigned_lit by lia;
        first [ exact MI2 | exact ST2 | exact STM2 | exact FR2 | exact Hgot2 | exact Hshb2 | exact Hlay2 | exact WRF2 | exact RGimg | exact RGstk
              | reflexivity | idtac ].
      all: first [ lia | exact KH | unfold KEND; lia
                 | eapply app_blk_sub; [exact APB2 | lia | lia | lia]
                 | eapply unpoisoned_sub; [exact UNP2 | lia | lia]
                 | unfold rrng, RFMT in RRF; cbn [r_rlo r_rhi] in RRF; exact RRF ]. }
    cbv beta. intros ms3 PO3.
    destruct PO3 as (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 & ST3).
    rewrite ?unsigned_lit in MU3 by lia.
    pose proof (magree_of_munch bsegs _ _ _ MU3 WM3) as AG3.
    assert (OUT3 : forall a, (bv_unsigned sp - 2128 <= a \/ a < lo) -> outside [(bv_unsigned sp - 2208, bv_unsigned sp - 2128)] a) by (intros a Ha; cbn; lia).
    apply evtF_done. unfold afwrite_diag_post.
    do 15 eexists. exists m3. split; [reflexivity|].
    split. { apply (munch_trans _ m m2 m3); [exact MU02|]. eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM02 | exact WM3]|]. split; [exact MI3|]. split; [exact ST3|].
    split. { destruct SF2 as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
             eapply rw_cells_magree; [exact AG3 | exact Hc | intros a Ha; apply OUT3; cbn in Ha; lia]. }
    split; [| reflexivity].
    destruct SSP2 as [G1 G2]. split; (eapply rw_cells_magree; [exact AG3 | eassumption | intros a Ha; apply OUT3; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]).
  Qed.
End Fwrite.
Lemma forall_range_b : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c < 256) l.
Proof using . ltac2:(PinC.pin_clear []).
  intros l H. rewrite forallb_forall in H. apply Forall_forall. intros c Hc. specialize (H c Hc).
  apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
Section Fprintf.
  Context {St : Type}.
  Hypothesis HSTRN : strnlen_a_stmt.
  Definition afprintf_diag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : amem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom bsegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk bsegs m' lo (bv_unsigned sp)
      /\ stderr_wfile m'
      /\ ssp_cells m' canary
      /\ st' = st.
  Lemma afprintf_core : forall RNG (rstk : region)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x13 x14 x15 x16 x17 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m m1 : amem) (st : St) (A : Z) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
      (lo : Z) (canary : word) (j32 : list byte),
    let q := bv_unsigned sp - 112 in
    munch [(bv_unsigned sp - 2432, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo q ->
    rw_cells bsegs m1 q [CB 32 j32; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
    a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A ->
    stderr_wfile m1 -> ssp_cells m1 canary -> frm0 fc ->
    0x10000 + 64 <= A -> A + zlength fmt + 64 <= 0x20cc0 ->
    bytes_at bsegs m1 A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    args_ok RSTDERR (q - 352) 80 RNG m1 lo q (q - VF_FRAME) [a2; a3; a4; a5; a6; a7] args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    (lo <= bv_unsigned sp - AFPRINTF_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
    ashenv m1 -> rclean m1 rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> rodata_sh0 m1 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG -> rrng RNG rstk -> rrng RNG RFMT ->
    implAM RNG (stderr_fprintf ps) st (afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st)
           (MS (mkR (Z_to_bv 64 0x45ed4) (Z_to_bv 64 q) gp tp t0 t1 t2 a1 a0 a0 a1 (Z_to_bv 64 (bv_unsigned sp - 48)) x13 x14 x15 x16 x17
                    (Z_to_bv 64 (bv_unsigned sp - 48)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x8f448) fc None m1 (seg_rom bsegs)).
  Proof using St HSTRN. ltac2:(PinC.pin_clear [@St; @HSTRN]).
    intros until j32. cbv zeta.
    intros MU1 WM1 MI1 ST1 FR1 -> -> SF1 SSP1 FRM ALO AHI BYF HFF P1 AOK PP FPC LO KH SPHI ENV1 RCS1 RSlo RShi ROD1 RGstk RGimg RG0 RRS RRF.
    unfold AFPRINTF_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BYF) as AB. rewrite zb_length in AB. unfold zlength in *.
    unfold stderr_fprintf.
    apply (implAM_mono RNG _ st (fun _ st' ms' => afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st tt st' ms'));
      [| intros [] st' ms' H; exact H].
    apply (stderr_bridgeA RNG ps [] st (fun st' ms' => afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st tt st' ms')).
    pose proof (vfprintf_stderr_proof (St:=St) fwritex_stderr_proof stdio_write_flush_proof HSTRN) as VF.
    unfold vfprintf_stderr_stmt in VF. cbv zeta in VF.
    pose proof FR1 as FR1'.
    apply (proj1 (rw_cells_app bsegs _ _ [_;_;_;_;_] _)) in FR1'. destruct FR1' as [FRlo VAC]. cbn [cells_size csize Nat.add app] in VAC.
    replace (bv_unsigned sp - 112 + Z.of_nat 64)%Z with (bv_unsigned sp - 48)%Z in VAC by lia.
    pose proof (rw_cells_bytes_at' _ _ _ _ VAC) as VAA. cbn [cells_bytes cbytes] in VAA.
    change (le8 a2 ++ le8 a3 ++ le8 a4 ++ le8 a5 ++ le8 a6 ++ le8 a7 ++ []) with (u64s [a2; a3; a4; a5; a6; a7]) in VAA.
    eapply implAM_post_evt with
      (Q := fun _ bs ms' => vfprintf_stderr_post (Z_to_bv 64 0x45ed4) (Z_to_bv 64 (bv_unsigned sp - 112)) gp tp (Z_to_bv 64 A) (Z_to_bv 64 RSTDERR) (Z_to_bv 64 (bv_unsigned sp - 48))
                               s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m1 (snd bs) ms' /\ snd bs = st).
    { apply implAM_fold. eapply implF_mono.
      - eapply (implF_tforall bsegs (at_nodeA bsegs) fstepS RNG (fun rr => match rr with Ok qq => snd (snd qq) = st | Unr => True end));
          [apply outsk_flush_leaves|].
        apply implAM_unfold.
        eapply VF with (A := A) (VA := (bv_unsigned sp - 48)%Z) (fmt := fmt) (slots := [a2; a3; a4; a5; a6; a7]) (args := args)
                       (r := r) (lo := lo) (canary := canary) (rstk := rstk) (rfmt := RFMT);
          clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength; cbn [length].
        all: try reflexivity. all: try lia.
        all: try assumption.
        all: first [ exact VAA
                   | apply rodata_sh0_rclean; exact ROD1
                   | unfold inreg, RFMT; cbn; lia
                   | eapply rng_sub'; [exact RGstk | cbn; lia] ].
      - intros [|[[] [b st']]] RNG' ms'; cbn; intros [X EST]; [exact I | destruct X as [E P]; exact (conj E (conj P EST))]. }
    cbv beta. intros [] [buf st'] ms' [P EST]. cbn [snd] in P, EST. subst st'.
    unfold vfprintf_stderr_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & m3 & -> & MU3 & WM3 & MI3 & FRM' & FOK & ST3 & SF3 & SSP3).
    fix_ret.
    assert (FR3 : rw_cells bsegs m3 (bv_unsigned sp - 112) [CB 32 j32; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]).
    { eapply rw_cells_transport; [exact FR1 | exact MU3 | exact WM3 | cbn; lia]. }
    eapply evtF_cut.
    { eapply (fprintf_i_post RNG); rewrite ?unsigned_lit by lia; [exact MI3 | exact FR3 | reflexivity | eapply rng_sub'; [exact RGstk | lia]]. }
    cbv beta. intros ms' ->. rewrite !unsigned_lit by lia.
    replace (bv_unsigned sp - 112 + 112)%Z with (bv_unsigned sp) by lia. rewrite Z_to_bv_bv_unsigned.
    release_frame FR3 ST3 (bv_unsigned sp).
    apply evtF_done. unfold afprintf_diag_post. cbn [fst snd].
    do 17 eexists. exists m3. split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m3).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM3]|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [assumption|]. split; [exact SF3|]. split; [exact SSP3| reflexivity].
  Qed.
  Definition adiag_args (RNG : footprint) (d : diag_msg) (m : amem) (fmtp argw : word) (lo sp : Z) : Prop :=
    match d with
    | DUsage s | DCannotOpen s | DReadError s =>
        fmtp = Z_to_bv 64 (match d with DUsage _ => FMT_USAGE | DCannotOpen _ => FMT_CANTOPEN | _ => FMT_READERR end)
        /\ exists (slack : list byte) (r : region),
             bytes_at bsegs m (bv_unsigned argw) (zb s ++ Z_to_bv 8 0 :: slack)
             /\ Forall (fun c => 0 < c < 256) s
             /\ ((- (bv_unsigned argw + zlength s + 1)) mod 8 <= zlength slack)
             /\ (zlength s < INT_MAX - 256)
             /\ (bv_unsigned argw + zlength s + 1 + zlength slack <= lo \/ sp <= bv_unsigned argw)
             /\ (bv_unsigned argw + zlength s + 1 <= 2^47)
             /\ (GLOBALS_TOP <= bv_unsigned argw)
             /\ rclean m r /\ inreg r (bv_unsigned argw) (zlength s + 1 + zlength slack)
             /\ rng RNG (bv_unsigned argw) (zlength s + 1 + zlength slack) /\ rrng RNG r
    | DTooBig => fmtp = Z_to_bv 64 FMT_TOOBIG /\ bv_unsigned argw mod 2^32 = 67108864
    | _ => False
    end.
  Definition afprintf_diag_stmt : Prop :=
    forall RNG (rstk : region) (d : diag_msg)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : St) (lo : Z) (canary : word),
      stderr_wfile m ->
      a0 = Z_to_bv 64 RSTDERR -> adiag_args RNG d m a1 a2 lo (bv_unsigned sp) ->
      stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AFPRINTF_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
      ashenv m -> rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> rodata_sh0 m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG -> rrng RNG rstk -> rrng RNG RFMT ->
      implAM RNG (s_diag d) st
             (afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st)
             (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 AFPRINTF) fc None m (seg_rom bsegs)).
  Lemma afprintf_s : forall (A n : Z) (fmt : list Z) (PIECES : list Z -> list (list Z)) (nf : Z),
    fprintf_i_pre_s_stmt A n ->
    0x10000 + 64 <= A -> A + zlength fmt + 64 <= 0x20cc0 -> zlength fmt = n + 1 -> 0 <= n ->
    ro_bytes_b bsegs A (zb fmt) = true -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    (forall sarg, zlength sarg < INT_MAX - 256 -> printf_pieces fmt [PA_s sarg] = Some (PIECES sarg, nf + zlength sarg)) ->
    (forall sarg, fp_calls (length fmt) fmt [PA_s sarg] = []) ->
    forall RNG (rstk : region) (sarg : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : St) (lo : Z) (canary : word),
      stderr_wfile m ->
      (exists (slack : list byte) (r : region),
             bytes_at bsegs m (bv_unsigned a2) (zb sarg ++ Z_to_bv 8 0 :: slack)
             /\ Forall (fun c => 0 < c < 256) sarg
             /\ ((- (bv_unsigned a2 + zlength sarg + 1)) mod 8 <= zlength slack)
             /\ (zlength sarg < INT_MAX - 256)
             /\ (bv_unsigned a2 + zlength sarg + 1 + zlength slack <= lo \/ bv_unsigned sp <= bv_unsigned a2)
             /\ (bv_unsigned a2 + zlength sarg + 1 <= 2^47)
             /\ (GLOBALS_TOP <= bv_unsigned a2)
             /\ rclean m r /\ inreg r (bv_unsigned a2) (zlength sarg + 1 + zlength slack)
             /\ rng RNG (bv_unsigned a2) (zlength sarg + 1 + zlength slack) /\ rrng RNG r) ->
      stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AFPRINTF_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv bsegs m -> frm0 fc ->
      ashenv m -> rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> rodata_sh0 m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG -> rrng RNG rstk -> rrng RNG RFMT ->
      evtF bsegs RNG (fun ms' => implAM RNG (stderr_fprintf (PIECES sarg)) st
                                        (afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st) ms')
           (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 RSTDERR) (Z_to_bv 64 A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x45e14) fc None m (seg_rom bsegs)).
  Proof using St HSTRN. ltac2:(PinC.pin_clear [@St; @HSTRN]).
    intros A n fmt PIECES nf PRE ALO AHI NLEN N0 ROB HFF P1 PP FPC.
    intros RNG rstk sarg. intros until canary.
    intros SF DA ST LO KH SPHI SSP MI FRM ENV RCS RSlo RShi ROD RGstk RGimg RG0 RRS RRF.
    unfold AFPRINTF_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof ENV as (Hgot & Hric & Hshb & Hini & Hlay & Hrmem & Hrpf & Hrwcs & Hrread & Hrfw & Hrsl & Hrmc & Hckp & Hisl).
    assert (AW1 : appW [(bv_unsigned sp - 2432, bv_unsigned sp)]) by solve_appW.
    pose proof (zb_length fmt) as LZF. unfold zlength in *.
    destruct DA as (slack & r & BY & HF & SLK & LEN & DJ & T47 & GA & RC & IR & RGs & RRr).
    pose proof (rclean_shclean _ _ RC) as (UNPr & HULr & WRr & APBr). unfold hull64 in HULr. unfold inreg in IR.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. rewrite length_app, zb_length in AB. cbn [length] in AB.
    pose proof (zlength_nonneg' slack) as SL0. unfold GLOBALS_TOP in GA. unfold zlength in *.
    assert (FZ : shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0)) by (apply (rodata_sh0_fmt _ A n ROD); lia).
    assert (RSHF : rng RNG (shad (A - 64)) (shad (A + n + 64) - shad (A - 64))).
    { unfold rrng, RFMT in RRF. cbn [r_rlo r_rhi] in RRF. eapply rng_sub'; [exact RRF|]. rewrite !shad_div. unfold ASHOFF. lia. }
    assert (BY0 : bytes_at bsegs m (bv_unsigned a2) (zb sarg ++ [Z_to_bv 8 0])).
    { pose proof BY as BY'. rewrite <- (firstn_skipn (length (zb sarg) + 1) (zb sarg ++ Z_to_bv 8 0 :: slack)) in BY'.
      apply bytes_at_app in BY'. destruct BY' as [BY' _].
      rewrite firstn_app, firstn_all2, Nat.add_comm, Nat.add_sub in BY' by lia. cbn [firstn Nat.add] in BY'. exact BY'. }
    assert (NZ : Forall (fun b : byte => bv_unsigned b <> 0) (zb sarg)).
    { unfold zb. apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (c & <- & Hc).
      pose proof (proj1 (Forall_forall _ _) HF c Hc) as Hc'. cbv beta in Hc'.
      rewrite Z_to_bv_unsigned. unfold bv_wrap. rewrite Z.mod_small by (unfold bv_modulus; cbn; lia). lia. }
    eapply evtF_cut.
    { eapply (PRE RNG) with (lo := lo) (sstr := zb sarg) (RLO := r_rlo r) (RHI := r_rhi r);
        rewrite ?length_app, ?zb_length; cbn [length];
        first [ exact MI | exact ST | exact KH | exact FZ | exact BY0 | exact NZ | exact WRr | exact RGimg | exact RGstk | exact RSHF | exact RRr
              | reflexivity | idtac ].
      all: first [ assumption
                 | lia
                 | unfold INT_MAX in *; lia
                 | eapply app_blk_sub; [exact APBr | lia | lia | lia]
                 | eapply unpoisoned_sub; [exact UNPr | lia | lia]
                 | unfold KEND in *; lia
                 | eapply rng_sub'; [exact RGs | lia] ]. }
    cbv beta. intros ms1 MID.
    destruct MID as (u0 & u1 & u2 & x13 & x14 & x15 & x16 & x17 & u3 & u4 & u5 & u6 & m1 & j32 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & INI1).
    apply evtF_done.
    pose proof (magree_of_munch bsegs _ _ _ MU1 WM1) as AG1.
    assert (OUT1 : forall a, (a < lo \/ bv_unsigned sp <= a \/ a < 0x5f7000) -> outside [(bv_unsigned sp - 2432, bv_unsigned sp)] a) by (intros a Ha; cbn; lia).
    xport_env ENV MU1 WM1 as ENV1. xport_reg RCS MU1 WM1 as RCS1. xport_reg RC MU1 WM1 as RC1.
    pose proof (rodata_sh0_frame _ _ _ ROD MU1 WM1 AW1) as ROD1.
    eapply (afprintf_core RNG rstk) with (m := m) (m1 := m1) (A := A) (fmt := fmt) (args := [PA_s sarg]) (ps := PIECES sarg)
             (r := nf + Z.of_nat (length sarg)) (lo := lo) (canary := canary) (j32 := j32);
      first [ exact MU1 | exact WM1 | exact MI1 | exact ST1 | exact FR1 | reflexivity | exact FRM | exact ENV1 | exact RCS1 | exact ROD1 | exact HFF | exact P1
            | idtac ].
    all: try assumption.
    all: try (unfold zlength, AFPRINTF_DEPTH in *; lia).
    - destruct SF as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
      eapply rw_cells_magree; [exact AG1 | exact Hc | intros a Ha; apply OUT1; cbn in Ha; lia].
    - destruct SSP as [G1 G2]. split; (eapply rw_cells_magree; [exact AG1 | eassumption | intros a Ha; apply OUT1; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]).
    - apply fmt_bytes_at; [exact MI1 | exact ROB | lia | unfold zlength; lia].
    - cbn [args_ok arg_ok]. split; [|exact I]. exists slack. unfold zlength. rewrite ?unsigned_lit by lia. unfold VF_FRAME.
      repeat match goal with |- _ /\ _ => split end;
        first [ assumption | lia
              | eapply bytes_at_magree; [exact AG1 | exact BY | intros a Ha; apply OUT1; rewrite length_app, zb_length in Ha; cbn [length] in Ha; lia]
              | exists r; split; [exact RC1|]; split; [unfold inreg; lia| exact RRr] ].
    - unfold zlength in PP. apply PP. lia.
    - apply FPC.
  Qed.
  Theorem afprintf_diag_proof : afprintf_diag_stmt.
  Proof using St HSTRN. ltac2:(PinC.pin_clear [@St; @HSTRN]).
    intros RNG rstk d. intros until canary. intros SF -> DA ST LO KH SPHI SSP MI FRM ENV RCS RSlo RShi ROD RGstk RGimg RG0 RRS RRF.
    unfold AFPRINTF. ienterF. zs.
    destruct d as [argv0 | path | path | | | |]; cbn [adiag_args] in DA; try contradiction; unfold s_diag.
    -
      destruct DA as [-> DA].
      eapply (afprintf_s FMT_USAGE 16 FMT_usage pieces_usage 14 fprintf_i_pre_usage); try eassumption; try reflexivity;
        first [ unfold FMT_USAGE; lia | lia | replace (zlength FMT_usage) with 17 by reflexivity; unfold FMT_USAGE; lia
              | apply forall_range_b; vm_compute; reflexivity | intros; apply printf_pieces_usage; assumption ].
    -
      destruct DA as [-> DA].
      eapply (afprintf_s FMT_CANTOPEN 20 FMT_cannot_open pieces_cannot_open 18 fprintf_i_pre_cantopen); try eassumption; try reflexivity;
        first [ unfold FMT_CANTOPEN; lia | lia | replace (zlength FMT_cannot_open) with 21 by reflexivity; unfold FMT_CANTOPEN; lia
              | apply forall_range_b; vm_compute; reflexivity | intros; apply printf_pieces_cannot_open; assumption ].
    -
      destruct DA as [-> DA].
      eapply (afprintf_s FMT_READERR 22 FMT_read_error pieces_read_error 20 fprintf_i_pre_readerr); try eassumption; try reflexivity;
        first [ unfold FMT_READERR; lia | lia | replace (zlength FMT_read_error) with 23 by reflexivity; unfold FMT_READERR; lia
              | apply forall_range_b; vm_compute; reflexivity | intros; apply printf_pieces_read_error; assumption ].
    -
      destruct DA as [-> Hu].
      unfold AFPRINTF_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
      pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
      pose proof ENV as (Hgot & Hric & Hshb & Hini & Hlay & Hrmem & Hrpf & Hrwcs & Hrread & Hrfw & Hrsl & Hrmc & Hckp & Hisl).
      assert (AW1 : appW [(bv_unsigned sp - 2432, bv_unsigned sp)]) by solve_appW.
      assert (FZ : shadow_bytes m (shad (FMT_TOOBIG - 64)) (shad (FMT_TOOBIG + 32 + 64)) (fun _ => 0)) by (apply (rodata_sh0_fmt _ FMT_TOOBIG 32 ROD); unfold FMT_TOOBIG; lia).
      assert (RSHF : rng RNG (shad (FMT_TOOBIG - 64)) (shad (FMT_TOOBIG + 32 + 64) - shad (FMT_TOOBIG - 64))).
      { unfold rrng, RFMT in RRF. cbn [r_rlo r_rhi] in RRF. eapply rng_sub'; [exact RRF|]. rewrite !shad_div. unfold ASHOFF, FMT_TOOBIG. lia. }
      eapply evtF_cut.
      { eapply (fprintf_i_pre_toobig RNG) with (lo := lo);
          first [ exact MI | exact ST | exact KH | exact FZ | exact RGimg | exact RGstk | exact RSHF | reflexivity | assumption | lia ]. }
      cbv beta. intros ms1 MID.
      destruct MID as (u0 & u1 & u2 & x13 & x14 & x15 & x16 & x17 & u3 & u4 & u5 & u6 & m1 & j32 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & INI1).
      apply evtF_done.
      pose proof (magree_of_munch bsegs _ _ _ MU1 WM1) as AG1.
      assert (OUT1 : forall a, (a < lo \/ bv_unsigned sp <= a \/ a < 0x5f7000) -> outside [(bv_unsigned sp - 2432, bv_unsigned sp)] a) by (intros a Ha; cbn; lia).
      xport_env ENV MU1 WM1 as ENV1. xport_reg RCS MU1 WM1 as RCS1.
      pose proof (rodata_sh0_frame _ _ _ ROD MU1 WM1 AW1) as ROD1.
      eapply (afprintf_core RNG rstk) with (m := m) (m1 := m1) (A := FMT_TOOBIG) (fmt := FMT_too_big) (args := [PA_u 67108864]) (ps := pieces_too_big)
               (r := 38) (lo := lo) (canary := canary) (j32 := j32);
        first [ exact MU1 | exact WM1 | exact MI1 | exact ST1 | exact FR1 | reflexivity | exact FRM | exact ENV1 | exact RCS1 | exact ROD1
              | exact printf_pieces_too_big | idtac ].
      all: try assumption.
      all: try (replace (zlength FMT_too_big) with 33 by reflexivity; unfold FMT_TOOBIG, AFPRINTF_DEPTH in *; lia).
      + destruct SF as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
        eapply rw_cells_magree; [exact AG1 | exact Hc | intros a Ha; apply OUT1; cbn in Ha; lia].
      + destruct SSP as [G1 G2]. split; (eapply rw_cells_magree; [exact AG1 | eassumption | intros a Ha; apply OUT1; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]).
      + apply fmt_bytes_at; [exact MI1 | vm_compute; reflexivity | unfold FMT_TOOBIG; lia | replace (zlength FMT_too_big) with 33 by reflexivity; unfold FMT_TOOBIG; lia].
      + apply forall_range_b. vm_compute. reflexivity.
      + cbn [args_ok arg_ok]. split; [|exact I]. split; [lia | exact Hu].
  Qed.
End Fprintf.
End CANSEC1.
End AD_diag.
Module AD_main_A.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Stdio_iface MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Strnlen_iface.
Import BothWalks.C8_9.I_printf_formats.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface C8_3.AD_kit C8_3.AD_ctx C8_10.AD_diag.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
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
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation wz := (Z_to_bv 64).
Notation gpv := (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p520).
Notation tpv := (Z_to_bv 64 ATP).
Section CANSEC1.
Context {rc : runConstT}.
Section A.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Notation argc := (Z.of_nat (length argv)).
  Notation arg0 := (map bv_unsigned (nth 0 argv [])).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  Lemma nth_argv_Z : forall i, nth i (argv_Z argv) [] = map bv_unsigned (nth i argv []).
  Proof using argv. ltac2:(PinC.pin_clear [@argv]). intros i. unfold argv_Z. change (@nil Z) with (map bv_unsigned (@nil
    byte)) at 1. apply map_nth. Qed.
  Notation ABASE' j8 := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 j8 RSTK canary).
  Notation AMFRAME' j8 := (AMFRAME usp S0 S1 S2 S3 S4 S5 S6 S7 j8).
  Notation LO := (ALO usp).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Definition RNGS (RNG : footprint) : Prop :=
    rng RNG LO (usp + 24 - LO) /\ rng RNG LO (al_top L - LO) /\ rng_aimg RNG /\ rng_aimg_sh RNG /\ rng_fs L RNG
    /\ rrng RNG RSTK /\ rrng RNG RFMT /\ rrng RNG RBstdout /\ rng0 RNG
    /\ rng RNG P0 (zlength arg0 + 1 + zlength slack0) /\ rrng RNG RA0
    /\ (2 <= argc -> rng RNG P1 (zlength arg1 + 1 + zlength slack1) /\ rrng RNG RA1).
  Lemma RNGS_mono : forall R R', fp_le R R' -> RNGS R -> RNGS R'.
  Proof using rng_fs rng_fs_mono usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1. ltac2:(PinC.pin_clear [@rng_fs;
    @rng_fs_mono; @usp; @RSTK; @L; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1]).
    intros R R' LE (G0 & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11). unfold RNGS, rrng, rng0 in *.
    repeat match goal with |- _ /\ _ => split end; try (eapply rng_fp_le; [exact LE|]; assumption).
    - eapply rng_fs_mono; eauto.
    - intros b Hb. eapply rng_fp_le; [exact LE|]. apply G8. exact Hb.
    - intros H. destruct (G11 H) as [X Y]. split; (eapply rng_fp_le; [exact LE|]); assumption.
  Qed.
  Definition AARGV (mm : amem) : Prop :=
    bytes_at bsegs mm (usp + 8) (u64s [wz P0]) /\ astring usp mm P0 arg0 slack0 RA0
    /\ (2 <= argc -> bytes_at bsegs mm (usp + 16) (u64s [wz P1]) /\ astring usp mm P1 arg1 slack1 RA1).
  Lemma geoA : ATOP <= LO /\ LO + 6144512 = usp /\ KHIGH <= LO /\ usp + 24 <= 2^47 /\ usp mod 16 = 0.
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI; @BOT]). clear BOT.
    unfold ALO, KHIGH in *. repeat split; lia. Qed.
  Lemma argc_facts : 1 <= argc <= 1024.
  Proof using argv VARGV. ltac2:(PinC.pin_clear [@argv; @VARGV]). destruct VARGV as (A & _). exact A. Qed.
  Lemma arg_facts : forall i, Forall (fun c => 0 < c < 256) (map bv_unsigned (nth i argv [])) /\ zlength (map bv_unsigned (nth i argv [])) <= 131071.
  Proof using rc usp argv VARGV. ltac2:(PinC.pin_clear [@rc; @usp; @argv; @VARGV]).
    intros i. destruct VARGV as (_ & _ & LEN & NONUL & _).
    destruct (Nat.lt_ge_cases i (length argv)) as [LT|GE].
    - pose proof (proj1 (Forall_forall _ _) LEN _ (nth_In argv [] LT)) as L1. pose proof (proj1 (Forall_forall _ _) NONUL _ (nth_In argv [] LT)) as N1.
      cbv beta in L1, N1. split.
      + apply Forall_forall. intros c Hc. apply in_map_iff in Hc. destruct Hc as (b & <- & Hb).
        pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 8) with 256 in R.
        assert (bv_unsigned b <> 0); [| lia]. intros E. apply N1. replace (Z_to_bv 8 0) with b; [exact Hb|].
        apply bv_eq. rewrite E. vm_compute. reflexivity.
      + unfold zlength in *. rewrite length_map. lia.
    - rewrite nth_overflow by lia. cbn. split; [constructor| unfold zlength; cbn; lia].
  Qed.
  Lemma AARGV_after_dpost : forall LB m m', aheap_pres CI LB (usp + -128) m m' -> astk_shadow_pres (usp + -128) m m' -> AARGV m -> AARGV m'.
  Proof using rc AI usp USP16 USPLO USPHI argv P0 P1 slack0 slack1 RA0 RA1. ltac2:(PinC.pin_clear [@rc; @AI; @usp;
    @USP16; @USPLO; @USPHI; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @BOT]).
    clear BOT. intros LB m m' HP HS (B0 & A0 & A1). pose proof geoA as (G1 & G2 & G3 & G4 & G5).
    pose proof (magree_of_dpost _ _ _ _ _ HP HS) as AG.
    split; [| split].
    - eapply bytes_at_magree; [exact AG| exact B0|]. intros a Ha. cbn [u64s app] in Ha. rewrite app_nil_r, length_le8 in Ha. left. left. lia.
    - eapply astring_after_dpost; eauto.
    - intros H2. destruct (A1 H2) as [B1 A1']. split; [| eapply astring_after_dpost; eauto].
      eapply bytes_at_magree; [exact AG| exact B1|]. intros a Ha. cbn [u64s app] in Ha. rewrite app_nil_r, length_le8 in Ha. left. left. lia.
  Qed.
  Lemma AARGV_munch : forall hi W m m', ALO usp <= hi <= usp + 8 -> Forall (WOKb usp hi) W -> munch W m m' -> wmono bsegs m m' -> AARGV m -> AARGV m'.
  Proof using rc usp USP16 USPLO USPHI argv P0 P1 slack0 slack1 RA0 RA1. ltac2:(PinC.pin_clear [@rc; @usp; @USP16;
    @USPLO; @USPHI; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @BOT]).
    clear BOT. intros hi W m m' Hhi HW MU WM (B0 & A0 & A1). pose proof geoA as (G1 & G2 & G3 & G4 & G5).
    pose proof (magree_of_munch bsegs _ _ _ MU WM) as AG.
    split; [| split].
    - eapply bytes_at_magree; [exact AG| exact B0|]. intros a Ha. cbn [u64s app] in Ha. rewrite app_nil_r, length_le8 in Ha. cbv beta.
      eapply (WOKb_outside usp USP16 USPLO USPHI); [| exact HW| left; lia]; lia.
    - eapply (astring_munch usp USP16 USPLO USPHI hi); [split; lia| exact HW| exact MU| exact WM| exact A0].
    - intros H2. destruct (A1 H2) as [B1 A1']. split; [| eapply (astring_munch usp USP16 USPLO USPHI hi); [split; lia| exact HW| exact MU| exact WM| exact A1']].
      eapply bytes_at_magree; [exact AG| exact B1|]. intros a Ha. cbn [u64s app] in Ha. rewrite app_nil_r, length_le8 in Ha. cbv beta.
      eapply (WOKb_outside usp USP16 USPLO USPHI); [| exact HW| left; lia]; lia.
  Qed.
  Definition AENTRY (RNG : footprint) (st : APS) (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mm : amem),
      ms = MS (mkR (wz ASTAGE2_RET) (wz (usp + -48)) gpv tpv t0 t1 t2 S0 S1 (wz argc) (wz (usp + 8)) a2 a3 a4 a5 a6 a7
                   S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
              bvmap_empty (wz AMAIN_PC) (Z_to_bv 32 0) None mm (seg_rom bsegs)
      /\ stk bsegs mm LO usp /\ mem_inv bsegs mm
      /\ ASTAT TID mm /\ stderr_wfile0 mm /\ rw_cells bsegs mm ssp_guard [C8 canary]
      /\ atrun_cells0 mm /\ harness_invA mm /\ rodata_sh0 mm /\ rclean mm RSTK /\ rclean mm RBstdout
      /\ rclean mm RSTG
      /\ (exists errv, rw_cells bsegs mm (errno_addr (Z_to_bv 64 ATP)) [C4 errv])
      /\ stdout_file mm stdout_init /\ aps_so st = stdout_init /\ aps_ok L st
      /\ AHEAP AI L RNG (aps_m st) [] mm
      /\ AARGV mm /\ RNGS RNG
      /\ bytes_at bsegs mm (usp + -8) (le8 (wz 0))
      /\ ASTG mm.
  Lemma amain_prologue : forall RNG (Q : machine_state -> Prop) (ra s0 s1 a0 a1 a2 s2 s3 t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem),
    stk bsegs m LO (usp + -48) -> mem_inv bsegs m -> rng RNG LO (usp + 24 - LO) ->
    (forall (j8 : list byte) m', rw_cells bsegs m' (usp + -128) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
        stk bsegs m' LO (usp + -128) ->
        munch [(usp - 128, usp - 48)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
        evtF bsegs RNG Q (MS (mkR ra (wz (usp + -128)) gpv tpv t0 t1 t2 (wz 2) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (wz 0x80028) fc None m' (seg_rom bsegs))) ->
    evtF bsegs RNG Q (MS (mkR ra (wz (usp + -48)) gpv tpv t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz AMAIN_PC) fc None m (seg_rom bsegs)).
  Proof using rc usp USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @USP16; @USPLO; @USPHI]).
    intros until m. intros ST MI RG K. pose proof geoA as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof (munch_refl [(usp - 128, usp - 48)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    unfold AMAIN_PC. zstep. carve_frame 80%nat ST.
    do 10 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => eapply (K _ mx) end; [exact FR| exact ST| exact MU| exact WM| assumption].
  Qed.
  Definition AP1 (RNG : footprint) (st : APS) (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc : bv 32) (mm : amem) (j8 : list byte),
      ms = MS (mkR (wz ASTAGE2_RET) (wz (usp + -128)) gpv tpv t0 t1 t2 (wz 2) S1 (wz 2) (wz (usp + 8)) a2 a3 a4 a5 a6 a7
                   S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
              bvmap_empty (wz 0x8002c) fc None mm (seg_rom bsegs)
      /\ ABASE' j8 stdout_init mm /\ aps_so st = stdout_init /\ aps_ok L st /\ AHEAP AI L RNG (aps_m st) [] mm
      /\ AARGV mm /\ RNGS RNG /\ bytes_at bsegs mm (usp + -8) (le8 (wz 0)) /\ frm0 fc /\ ASTG mm.
  Lemma amain_to_test : forall RNG st (ms : machine_state) (Q : machine_state -> Prop),
    AENTRY RNG st ms ->
    (forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mm : amem) (j8 : list byte),
        ABASE' j8 stdout_init mm -> aps_so st = stdout_init -> aps_ok L st -> AHEAP AI L RNG (aps_m st) [] mm -> AARGV mm -> RNGS RNG ->
        bytes_at bsegs mm (usp + -8) (le8 (wz 0)) -> ASTG mm ->
        evtF bsegs RNG Q (MS (mkR (wz ASTAGE2_RET) (wz (usp + -128)) gpv tpv t0 t1 t2 (wz 2) S1 (wz argc) (wz (usp + 8)) a2 a3 a4 a5 a6 a7
                               S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                          bvmap_empty (wz 0x80028) (Z_to_bv 32 0) None mm (seg_rom bsegs))) ->
    evtF bsegs RNG Q ms.
  Proof using rc AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L USP16 USPLO USPHI argv P0 P1
    slack0 slack1 RA0 RA1. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7;
    @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @USP16; @USPLO; @USPHI; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1]).
    intros RNG st ms Q AM K.
    destruct AM as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m
                    & -> & ST & MI & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & ERR & SOF & SOI & RK & AH & ARG & RG & U8 & SJ).
    pose proof geoA as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *. pose proof RG as (RGstk & _).
    destruct (stk_split _ _ LO (usp + -48) usp ST ltac:(lia)) as [ST1 ST2].
    eapply amain_prologue; [exact ST1| exact MI| exact RGstk|].
    intros j8 m1 FR ST3 MU WM MI1.
    assert (HW : Forall (WOKb usp (usp + -48)) [(usp - 128, usp - 48)]) by (constructor; [left; cbn; lia| constructor]).
    apply (K t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m1 j8).
    - pose proof (magree_of_munch bsegs _ _ _ MU WM) as AG.
      eapply (ABASE_of_parts usp TID S0 S1 S2 S3 S4 S5 S6 S7 j8 RSTK USP16 USPLO USPHI canary (usp + -48) _ m m1);
        first [exact HW| exact MU| exact WM| eassumption| idtac].
      all: lazymatch goal with
           | |- _ /\ _ => split; lia
           | |- AMFRAME _ _ _ _ _ _ _ _ _ _ _ => unfold AMFRAME; exact FR
           | |- stderr_wfile0 _ =>
               destruct SE as (flags & mode & e & wend & tail & Hc & HR); exists flags, mode, e, wend, tail; split; [| exact HR];
               eapply rw_cells_magree; [exact AG| exact Hc|]; intros a Ha; cbn in Ha |- *; lia
           | |- exists errv, _ =>
               destruct ERR as [errv ERR]; exists errv; eapply rw_cells_magree; [exact AG| exact ERR|]; intros a Ha;
               rewrite ?errno_addr_ATP in Ha; cbn in Ha |- *; lia
           end.
    - exact SOI.
    - exact RK.
    - eapply (AI_frame AI); [exact AH| exact MU| exact WM|]. constructor; [| constructor]. left. left. cbn [fst snd].
      pose proof (AI_layout AI _ _ _ _ _ AH) as (Y1 & Y2 & Y3 & Y4 & _). unfold ALO in *. lia.
    - eapply (AARGV_munch (usp + -48)); [split; lia| exact HW| exact MU| exact WM| exact ARG].
    - exact RG.
    - eapply bytes_at_magree; [eapply magree_of_munch; [exact MU| exact WM]| exact U8|]. intros a Ha. rewrite length_le8 in Ha. cbn. lia.
    - destruct SJ as [sj SJ]. exists sj. eapply rw_cells_magree; [eapply magree_of_munch; [exact MU| exact WM]| exact SJ|].
      intros a Ha. pose proof ASTAGE_LEN_Z as STGZ. cbn in Ha |- *. unfold ASTAGE in Ha. lia.
  Qed.
  Lemma amain_to_P1 : forall RNG st (ms : machine_state) (Q : machine_state -> Prop),
    argc = 2 -> AENTRY RNG st ms ->
    (forall ms', AP1 RNG st ms' -> evtF bsegs RNG Q ms') ->
    evtF bsegs RNG Q ms.
  Proof using rc AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L USP16 USPLO USPHI argv P0 P1
    slack0 slack1 RA0 RA1. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7;
    @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @USP16; @USPLO; @USPHI; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1]).
    intros RNG st ms Q E2 AM K.
    eapply amain_to_test; [exact AM|]. intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 mm j8 BA SOI RK AH ARG RG U8 SJ.
    rewrite E2. pose proof BA as (ST & MI & _).
    zstep. if_cases K0; zify_cond K0; try (exfalso; lia). clear K0.
    apply K. unfold AP1. do 13 eexists. exists (Z_to_bv 32 0), mm, j8. split; [reflexivity|].
    split; [exact BA|]. split; [exact SOI|]. split; [exact RK|]. split; [exact AH|]. split; [exact ARG|]. split; [exact RG|]. split; [exact U8|].
    split; [vm_compute; reflexivity| exact SJ].
  Qed.
  Lemma after_diag : forall j8 so m m' W,
    ABASE' j8 so m -> Forall (WOK usp) W -> munch W m m' -> wmono bsegs m m' ->
    AMFRAME' j8 m' /\ ASTAT TID m' /\ stdout_file m' so /\ atx_cells1 m'.
  Proof using rc usp TID S0 S1 S2 S3 S4 S5 S6 S7 RSTK canary USP16 USPLO USPHI. ltac2:(PinC.pin_clear [@rc; @usp; @TID;
    @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @RSTK; @canary; @USP16; @USPLO; @USPHI; @WOKo]).
    intros j8 so m m' W (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & ERR & SOF) HW MU WM.
    pose proof geoA as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof (magree_of_munch bsegs _ _ _ MU WM) as AG.
    split. { unfold AMFRAME in *. eapply rw_cells_magree; [exact AG| exact FR|]. intros a Ha. apply WOKo; [exact HW|]. cbn in Ha. lia. }
    split. { eapply ASTAT_agree; [exact AG| | exact AS]. intros a Ha. apply WOKo; [exact HW|]. right.
             unfold astat_addr, astat_app, astat_sh in Ha. rewrite ?shad_div in Ha. unfold ASHOFF in Ha. lia. }
    split. { eapply stdout_file_magree; [exact AG| | exact SOF]. intros a Ha. apply WOKo; [exact HW|]. right; left. cbn in Ha. lia. }
    destruct TR as (_ & _ & TX & _). eapply atx_cells1_agree; [exact AG| | exact (atx_cells1w_1 _ TX)]. intros a Ha. apply WOKo; [exact HW|]. right.
    unfold atx_addrA, AATX, AATX_N in Ha. lia.
  Qed.
  Lemma amain_usage : forall RNG st ms, AENTRY RNG st ms -> argc <> 2 ->
    implMA RNG (main_model (ioA AAllocAsan) amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runA AAllocAsan)
                           (alloc_countA AAllocAsan) (argv_Z argv)) st
           (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.
  Proof using rc AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi USP16 USPLO USPHI
    DRV_CI HT BOT ASHENV HSTRN argv P0 P1 slack0 slack1 RA0 RA1 VARGV. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @usp;
    @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi; @USP16;
    @USPLO; @USPHI; @DRV_CI; @HT; @BOT; @ASHENV; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @VARGV]).
    intros RNG st ms AM HARGC.
    unfold main_model. unfold argv_Z at 1. rewrite length_map.
    replace (argc =? 2) with false by (symmetry; apply Z.eqb_neq; exact HARGC). cbn [negb].
    apply implMA_from_evtF.
    eapply amain_to_test; [exact AM|]. intros t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 mm j8 BA SOI RK AH ARG RG U8 _.
    pose proof geoA as (G1 & G2 & G3 & G4 & G5). pose proof argc_facts as AC. unfold KHIGH in *.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & ERR & SOF).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & RGa0 & RRa0 & _).
    destruct ARG as (B0 & A0 & _). pose proof (astring_facts usp _ _ _ _ _ A0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8
      & F9).
    destruct (arg_facts 0) as [HF0 LEN0].
    destruct (drv_got_of_aheap AI _ _ _ _ _ AH) as (GSE & PSE & _ & GSSP).
    zstep. if_cases K0; zify_cond K0. 2: { exfalso. rewrite ?unsigned_lit in K0 by lia. lia. } clear K0.
    unfold AGOT_STDERRP, ASTDERRP in GSE, PSE.
    zstep. zstep. zstep.
    pose proof (u64ro_read bsegs mm (usp + 8) [wz P0] 0 (wz P0) (wz (usp + 8)) B0 eq_refl ltac:(lia) ltac:(unfold wa;
      f_equal; lia)) as RD.
    zstep. clear RD. zstep. zstep. zstep.
    apply evtF_done.
    eapply implMA_bind.
    { unfold ioA, io_S, io_diag. rewrite (nth_argv_Z 0). apply implMA_of_implAM.
      eapply (afprintf_diag_proof HSTRN RNG RSTK (DUsage arg0)) with (lo := LO); rewrite ?unsigned_lit by lia;
        first [ apply stderr_wfile0_wfile; exact SE | reflexivity | exact ST | exact MI | exact RCS | exact ROD | exact
          RGimg | exact RG0 | exact RRS | exact RRF
              | split; [exact GSSP| exact GU] | exact (ASHENV _ _ _ _ _ AH) | idtac ].
      all: try (unfold AFPRINTF_DEPTH; lia).
      - cbn [adiag_args]. split; [reflexivity|]. exists slack0, RA0. destruct A0 as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 &
        Y8).
        rewrite ?unsigned_lit by lia. unfold GLOBALS_TOP, FmtFp.INT_MAX.
        repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
      - unfold KHIGH. lia.
      - eapply rng_sub'; [exact RGstk| lia]. }
    cbv beta. intros [] st' RNG' ms' [-> PO].
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m2 & -> & MU2
      & WM2 & MI2 & FRM2 & FEQ & ST2 & SEW & SSP2 & ->).
    rewrite ?unsigned_lit in MU2, ST2 by lia. fix_ret.
    apply implMA_ret.
    assert (HW2 : Forall (WOK usp) [(LO, usp + -128); (RSTDERR, RSTDERR + 232)]) by (constructor; [left; cbn; lia|
      constructor; [right; right; left; cbn; split; reflexivity| constructor]]).
    destruct (after_diag _ _ _ _ _ BA HW2 MU2 WM2) as (FR2 & AS2 & SOF2 & AX2).
    zstep.
    eapply (amain_return AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 j8 USP16 USPLO USPHI canary);
      first [exact FR2 | exact ST2 | exact AS2 | exact (atx_exit_of_cells1 _ AX2) | exact MI2 | exact HT | exact RGimg |
        exact RGimsh | exact RG0 | idtac].
    - eapply (AI_frame AI); [exact AH| exact MU2| exact WM2|].
      pose proof (AI_layout AI _ _ _ _ _ AH) as (Y1 & Y2 & Y3 & Y4 & _).
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      + left. left. lia.
      + left. right; left. exists (RSTDERR, RSTDERR + 232)%Z. split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear;
        tauto| cbn; lia].
    - rewrite SOI. exact SOF2.
    - apply stderr_wfile_file. exact SEW.
    - exact (proj2 SSP2).
    - eapply rng_sub'; [exact RGstk| lia].
  Qed.
End A.
End CANSEC1.
End AD_main_A.
From Stdlib Require Strings.String.
Module AD_main_B1.
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit C8_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Stdio_iface MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Strnlen_iface.
Import BothWalks.C8_9.I_printf_formats C8_2.I_read C8_2.I_memcpy.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface C8_3.AD_kit C8_3.AD_ctx C8_10.AD_diag C8_10.AD_main_A.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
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
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation wz := (Z_to_bv 64).
Notation gpv := (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p520).
Notation tpv := (Z_to_bv 64 ATP).
Section CANSEC1.
Context {rc : runConstT}.
Definition AS_SHORT : Z := 0x1f773.  Definition s_short : list Z := (str "cli: input shorter than header"%string ++ [10])%list.
Definition AS_OVER : Z := 0x157ec.   Definition s_over : list Z := (str "cli: config_len overruns input"%string ++ [10])%list.
Lemma s_short_ro : ro_bytes_b bsegs AS_SHORT (zb s_short) = true. Proof using . ltac2:(PinC.pin_clear []). vm_compute.
  reflexivity. Qed.
Lemma s_over_ro : ro_bytes_b bsegs AS_OVER (zb s_over) = true. Proof using . ltac2:(PinC.pin_clear []). vm_compute.
  reflexivity. Qed.
Lemma str_range : forall s, Forall (fun c => 0 <= c < 256) (str s).
Proof using . ltac2:(PinC.pin_clear []).
  intros s. unfold str. induction (list_ascii_of_string s) as [|a l IH]; cbn; constructor; [| exact IH].
  pose proof (Ascii.N_ascii_bounded a). lia.
Qed.
Lemma implMA_loop_S : forall {X R} RNG fuel (body : X -> @Monad.M APS (X + R)) x s (Q : R -> APS -> footprint -> machine_state -> Prop) ms,
  implMA RNG (body x) s (fun r s' RNG' ms' => match r with
                                        | inl x' => implMA RNG' (mloop fuel body x') s' Q ms'
                                        | inr v => evtF bsegs RNG' (Q v s' RNG') ms'
                                        end) ms ->
  implMA RNG (mloop (S fuel) body x) s Q ms.
Proof using . ltac2:(PinC.pin_clear []).
  intros X R RNG fuel body x s Q ms H. cbn [mloop]. eapply implMA_bind; [exact H|].
  cbv beta. intros [x'|v] s' RNG' ms' H'; [exact H'| apply implMA_ret; exact H'].
Qed.
Lemma implMA_mret_bind : forall {A B} RNG (a : A) (f : A -> @Monad.M APS B) s Q ms,
  implMA RNG (f a) s Q ms -> implMA RNG (mbind (mret a) f) s Q ms.
Proof using . ltac2:(PinC.pin_clear []). intros A B RNG a f s Q ms H. exact H. Qed.
Section B.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Variable J8 : list byte.
  Notation ABASE' := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK canary).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AARGV' := (AARGV usp argv P0 P1 slack0 slack1 RA0 RA1).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  Hypothesis UM_e48 : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_p54] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_pa8] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_pcc] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_p1fc] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; Symbols.AsanUbsan.s_target_run_p64] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; Symbols.AsanUbsan.s_target_run_pf8] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).
  Notation GST pc x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).
  Notation ioS := (ioA AAllocAsan).
  Definition BUF (mm : amem) (s : APS) (RNG : footprint) (bufp : AsanCtrl.aptr) (A cap : Z) (DATA junk : list byte) : Prop :=
    AHEAP AI L RNG (aps_m s) [HB bufp A cap] mm /\ aps_so s = stdout_init /\ aps_ok L s /\ A = aptr_addr_M s bufp
    /\ rw_cells bsegs mm A [CB (length DATA) DATA; CB (Z.to_nat (cap - Z.of_nat (length DATA))) junk]
    /\ (65536 <= cap <= MAX_INPUT /\ exists k, 0 <= k /\ cap = 2 ^ k) /\ Z.of_nat (length DATA) <= cap /\ ablock_range A cap
    /\ rng RNG A cap /\ rng RNG (shad A) (shlen (cap + 7)).
  Definition STAGE (mm : amem) (sj : list byte) : Prop := rw_cells bsegs mm ASTAGE [CB ASTAGE_LEN sj].
  Notation RST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 len fd cap x23 t3 t4 t5 t6 F fc mm :=
    (GST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 ASTAGE) x23 t3 t4 t5 t6 F fc mm).
  Definition RDINV (fd : Z) (st : rd_st) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (mm : amem)
           (A : Z) (DATA junk : list byte) (sj : list byte) (pc : Z),
      ms = RST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (zlength (rd_content st)) fd (rd_cap st) (Z_to_bv 64 A) t3 t4 t5 t6 F fc mm
      /\ ((pc = 0x80084 /\ x9 = Z_to_bv 64 A) \/ (pc = 0x80064 /\ rd_content st = []))
      /\ rd_content st = map bv_unsigned DATA
      /\ BUF mm s RNG (rd_buf st) A (rd_cap st) DATA junk /\ STAGE mm sj
      /\ ABASE' stdout_init mm /\ AARGV' mm /\ RNGS' RNG /\ frm0 fc.
  Definition RDBRK (fd : Z) (bufp : AsanCtrl.aptr) (content : list Z) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x23 : word) (F : bvmap 5 word) (fc : bv 32) (mm : amem)
           (A cap : Z) (DATA junk : list byte),
      ms = RST 0x800f0 x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 (zlength content) fd cap x23 t3 t4 t5 t6 F fc mm
      /\ content = map bv_unsigned DATA
      /\ BUF mm s RNG bufp A cap DATA junk
      /\ ABASE' stdout_init mm /\ AARGV' mm /\ RNGS' RNG /\ frm0 fc.
  Definition POSTBODY (fd : Z) (r : rd_st + rd_result) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
    match r with
    | inl st' => RDINV fd st' s RNG ms
    | inr RdExit => aat_exit 2 s RNG ms
    | inr (RdDone b c) => RDBRK fd b c s RNG ms
    end.
  Definition rd_read_part (fd : Z) (path : list Z) (st1 : rd_st (ptr:=AsanCtrl.aptr)) : @Monad.M APS (rd_st + rd_result (ptr:=AsanCtrl.aptr)) :=
    let len := zlength (rd_content st1) in
    let want0 := rd_cap st1 - len in
    let cnt := if 65536 <? want0 then 65536 else want0 in
    a <- msys (NRead fd ASTAGE cnt) (dec_read ASTAGE cnt) ;;
    match a with
    | RdErr _ => io_diag ioS (DReadError path) ;;; mret (inr RdExit)
    | RdData bs =>
        if (length bs =? 0)%nat then mret (inr (RdDone (rd_buf st1) (rd_content st1)))
        else mret (inl (mkRd (rd_buf st1) (rd_cap st1) (rd_content st1 ++ u8s_of_bytes bs)))
    end.
  Definition rd_grow_part (st : rd_st) : @Monad.M APS (option rd_st) :=
    if zlength (rd_content st) =? rd_cap st then
      if MAX_INPUT <=? rd_cap st then io_diag ioS DTooBig ;;; mret None
      else
        nb <- amalloc_M (rd_cap st * 2) ;;
        match nb with
        | None => io_diag ioS DOom ;;; mret None
        | Some nb' => afree_M (rd_buf st) ;;; mret (Some (mkRd nb' (rd_cap st * 2) (rd_content st)))
        end
    else mret (Some st).
  Lemma read_loop_body_eq : forall fd path st,
    read_loop_body ioS amalloc_M afree_M ASTAGE fd path st
    = (g <- rd_grow_part st ;; match g with None => mret (inr RdExit) | Some st1 =>
         let want0 := rd_cap st1 - zlength (rd_content st) in
         let cnt := if 65536 <? want0 then 65536 else want0 in
         a <- msys (NRead fd ASTAGE cnt) (dec_read ASTAGE cnt) ;;
         match a with
         | RdErr _ => io_diag ioS (DReadError path) ;;; mret (inr RdExit)
         | RdData bs =>
             if (length bs =? 0)%nat then mret (inr (RdDone (rd_buf st1) (rd_content st1)))
             else mret (inl (mkRd (rd_buf st1) (rd_cap st1) (rd_content st1 ++ u8s_of_bytes bs)))
         end end).
  Proof using . ltac2:(PinC.pin_clear []). intros. reflexivity. Qed.
  Lemma afprintf_exit : forall (d : diag_msg) {R} (K : @Monad.M APS R) (Q : R -> APS -> footprint -> machine_state -> Prop) (s : APS) (LB : list ablock) RNG
      x1 t0 t1 t2 x9 (a1v a2v : word) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : amem),
    adiag_args RNG d mm a1v a2v LO (usp + -128) ->
    ABASE' stdout_init mm -> AHEAP AI L RNG (aps_m s) LB mm -> aps_so s = stdout_init -> frm0 fc -> RNGS' RNG ->
    (forall ms', aat_exit 2 s RNG ms' -> implMA RNG K s Q ms') ->
    implMA RNG (s_diag d ;;; K) s Q
      (GST 0x8025c x1 t0 t1 t2 x9 (Z_to_bv 64 RSTDERR) a1v a2v x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
  Proof using rc AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi USP16 USPLO USPHI
    DRV_CI HT BOT ASHENV HSTRN argv P0 P1 slack0 slack1 RA0 RA1 J8. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @usp;
    @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi; @USP16;
    @USPLO; @USPHI; @DRV_CI; @HT; @BOT; @ASHENV; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @J8; @geoA']).
    intros until mm. intros DA BA AH SO FRM RG HK.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & ERR & SOF).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    destruct (drv_got_of_aheap AI _ _ _ _ _ AH) as (_ & _ & _ & GSSP).
    apply implMA_from_evtF. zstep. apply evtF_done.
    eapply implMA_bind.
    { apply implMA_of_implAM.
      eapply (afprintf_diag_proof HSTRN RNG RSTK d) with (lo := LO); rewrite ?unsigned_lit by lia;
        first [ apply stderr_wfile0_wfile; exact SE | reflexivity | exact DA | exact ST | exact MI | exact RCS | exact
          ROD | exact RGimg | exact RG0 | exact RRS | exact RRF
              | split; [exact GSSP| exact GU] | exact (ASHENV _ _ _ _ _ AH) | exact FRM | idtac ].
      all: first [ eapply rng_sub'; [exact RGstk| lia] | unfold AFPRINTF_DEPTH; lia | unfold KHIGH; lia ]. }
    cbv beta. intros [] st' RNG' ms' [-> PO].
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m2 & -> & MU2
      & WM2 & MI2 & FRM2 & FEQ & ST2 & SEW & SSP2 & ->).
    rewrite ?unsigned_lit in MU2, ST2 by lia. fix_ret.
    assert (HW2 : Forall (WOK usp) [(LO, usp + -128); (RSTDERR, RSTDERR + 232)]) by (constructor; [left; cbn; lia|
      constructor; [right; right; left; cbn; split; reflexivity| constructor]]).
    destruct (after_diag usp TID S0 S1 S2 S3 S4 S5 S6 S7 RSTK canary USP16 USPLO USPHI _ _ _ _ _ BA HW2 MU2 WM2) as (FR2
      & AS2 & SOF2 & AX2).
    apply implMA_from_evtF.
    zstep.
    eapply evtF_mono; [| intros ms'' H; exact (HK ms'' H)].
    eapply (aexit2_tail AI usp TID USP16 USPLO USPHI canary);
      first [exact ST2 | exact AS2 | exact (atx_exit_of_cells1 _ AX2) | exact MI2 | exact HT | exact RGimg | exact
        RGimsh | exact RG0 | idtac].
    - eapply (AI_frame AI); [exact AH| exact MU2| exact WM2|].
      pose proof (AI_layout AI _ _ _ _ _ AH) as (Y1 & Y2 & Y3 & Y4 & _).
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      + left. left. lia.
      + left. right; left. exists (RSTDERR, RSTDERR + 232)%Z. split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear;
        tauto| cbn; lia].
    - rewrite SO. exact SOF2.
    - apply stderr_wfile_file. exact SEW.
    - exact (proj2 SSP2).
    - eapply rng_sub'; [exact RGstk| lia].
  Qed.
End B.
End CANSEC1.
End AD_main_B1.
Module AD_main_B2.
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit C8_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Stdio_iface MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Strnlen_iface.
Import BothWalks.C8_9.I_printf_formats C8_2.I_read C8_2.I_memcpy.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface C8_3.AD_kit C8_3.AD_ctx C8_10.AD_diag C8_10.AD_main_A C8_10.AD_main_B1.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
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
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation wz := (Z_to_bv 64).
Notation gpv := (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p520).
Notation tpv := (Z_to_bv 64 ATP).
Section CANSEC1.
Context {rc : runConstT}.
Lemma rw_cells_CB0 : forall m A, 0 <= A <= 2^64 -> rw_cells bsegs m A [CB 0%nat []].
Proof using . ltac2:(PinC.pin_clear []).
  intros m A H. split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes app]. apply bytes_at_nil. exact H.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
Lemma rw_cells_CB_join : forall m A n1 n2 (b1 b2 : list byte),
  rw_cells bsegs m A [CB n1 b1] -> rw_cells bsegs m (A + Z.of_nat n1) [CB n2 b2] ->
  rw_cells bsegs m A [CB (n1 + n2)%nat (b1 ++ b2)].
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n1 n2 b1 b2 H1 H2.
  assert (H : rw_cells bsegs m A ([CB n1 b1] ++ [CB n2 b2])).
  { apply (proj2 (rw_cells_app _ _ _ _ _)). split; [exact H1|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. exact H2. }
  destruct H as [[Hwf HB] HW]. cbn in Hwf. destruct Hwf as (L1 & L2 & _).
  split; [split|].
  - cbn. rewrite length_app. split; [lia| exact I].
  - cbn [cells_bytes cbytes app] in HB |- *. rewrite !app_nil_r in HB |- *. exact HB.
  - replace (Z.of_nat (cells_size [CB (n1 + n2)%nat (b1 ++ b2)])) with (Z.of_nat (cells_size ([CB n1 b1] ++ [CB n2 b2]))) by (cbn; lia). exact HW.
Qed.
Lemma implMA_msys : forall {A} RNG n (dec : resp -> option A) (s : APS) (Q' : A -> footprint -> machine_state -> Prop) ms,
  implA bsegs RNG (enode n dec) (epostF Q') ms ->
  implMA RNG (msys n dec) s (fun a s' RNG' ms' => s' = s /\ Q' a RNG' ms') ms.
Proof using . ltac2:(PinC.pin_clear []).
  intros A RNG n dec s Q' ms H. apply implA_implS in H. unfold implMA, msys, enode in *. cbn [implF] in H |- *.
  eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp RNG' HF. specialize (Hk rsp RNG' HF). destruct (dec rsp) as [a|]; cbn [implF epostF] in Hk |- *.
  - eapply evtF_mono; [exact Hk|]. cbv beta. intros ms' HQ. split; [reflexivity| exact HQ].
  - exact Hk.
Qed.
Section B2.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Notation argc := (Z.of_nat (length argv)).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  Variable J8 : list byte.
  Notation ABASE' := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK canary).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AARGV' := (AARGV usp argv P0 P1 slack0 slack1 RA0 RA1).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  Hypothesis UM_e48 : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_p54] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_pa8] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_pcc] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_p1fc] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; Symbols.AsanUbsan.s_target_run_p64] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; Symbols.AsanUbsan.s_target_run_pf8] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).
  Notation GST pc x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).
  Notation BUF' := (BUF AI L).
  Notation POSTBODY' := (POSTBODY AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  Hypothesis ARGC2 : argc = 2.
  Lemma rd_read_core : forall (fd : Z) (st1 : rd_st) (s : APS) RNG x1 t0 t1 t2 a1 a3 a4 a5 a6 a7 (x23 : word) t3 t4 t5 t6
      (F : bvmap 5 word) (fc : bv 32) (mm : amem) (A CNT : Z) (DATA junk sj : list byte),
    3 <= fd < 2^32 ->
    rd_content st1 = map bv_unsigned DATA -> BUF' mm s RNG (rd_buf st1) A (rd_cap st1) DATA junk -> STAGE mm sj -> Z.of_nat (length DATA) < rd_cap st1 ->
    CNT = (if 65536 <? rd_cap st1 - Z.of_nat (length DATA) then 65536 else rd_cap st1 - Z.of_nat (length DATA)) ->
    ABASE' stdout_init mm -> AARGV' mm -> RNGS' RNG -> frm0 fc ->
    implMA RNG (rd_read_part fd arg1 st1) s (POSTBODY' fd)
      (GST 0x800d8 x1 t0 t1 t2 (Z_to_bv 64 A) (Z_to_bv 64 65536) a1 (Z_to_bv 64 CNT) a3 a4 a5 a6 a7 (Z_to_bv 64 P1) (Z_to_bv 64 (Z.of_nat (length DATA))) (Z_to_bv 64 fd) (Z_to_bv 64 (rd_cap st1)) (Z_to_bv 64 ASTAGE) x23 t3 t4 t5 t6 F fc mm).
  Proof using rc AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi USP16 USPLO USPHI
    DRV_CI HT BOT ASHENV HSTRN argv P0 P1 slack0 slack1 RA0 RA1 J8 ARGC2. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs;
    @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi;
    @USP16; @USPLO; @USPHI; @DRV_CI; @HT; @BOT; @ASHENV; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @J8;
    @ARGC2; @geoA']).
    intros until sj. intros FD HC BU SJ LT ECNT0 BA ARG RG FRM.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *. atop_facts.
    destruct BU as (P0h & SO0 & RK & HA & BLK & [CAPR CAPK] & LENR & BR & RGA & RGAS). pose proof BR as (BR1 & BR2 & BR3
      & BR4).
    pose proof (ablk_lin _ _ BR1) as (BL1 & BL2 & BL3 & BL4). unfold AIMG_HI in BL1.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & RGa0 & RRa0 & RG1).
    assert (LENZ : zlength (rd_content st1) = Z.of_nat (length DATA)) by (rewrite HC; unfold zlength; rewrite
      length_map; reflexivity).
    unfold MAX_INPUT in CAPR.
    assert (CNTR : 1 <= CNT <= 65536 /\ CNT <= rd_cap st1 - Z.of_nat (length DATA)).
    { rewrite ECNT0. destruct (Z.ltb_spec0 65536 (rd_cap st1 - Z.of_nat (length DATA))); lia. }
    pose proof ASTAGE_LEN_Z as STGZ.
    pose proof (ASHENV _ _ _ _ _ P0h) as ENV. pose proof ENV as (Hgot & Hric & Hshb & Hini & Hlay & Hrmem & Hrpf & Hrwcs
      & Hrread & _).
    pose proof RSG as [(SUNP & SHUL & SWR & SAPP) _]. unfold RSTG in SUNP, SHUL, SWR, SAPP. cbn [r_lo r_hi r_rlo r_rhi]
      in SUNP, SHUL, SWR, SAPP.
    unfold rd_read_part. cbv zeta. rewrite LENZ, <- ECNT0.
    unfold AMFRAME in FR. rewrite errno_addr_ATP in ERR. unfold STAGE, ASTAGE in SJ.
    apply implMA_from_evtF.
    zstep. zstep. zstep.
    zstep.
    apply (rw_cells_split_CB bsegs _ _ [] _ _ [] [Z.to_nat CNT; (ASTAGE_LEN - Z.to_nat CNT)%nat]) in SJ; [| cbn; lia].
    cbn [mk_CB_cells app] in SJ.
    apply (proj1 (rw_cells_app _ _ _ [_] _)) in SJ. destruct SJ as [SJ1 SJ2]. cbn [cells_size csize Nat.add] in SJ2.
    apply evtF_done.
    set (LEN := Z.of_nat (length DATA)) in *.
    assert (ELEN : LEN = Z.of_nat (length DATA)) by reflexivity. clearbody LEN. assert (LEN0 : 0 <= LEN) by lia.
    eapply implMA_bind.
    { set (w1 := Z_to_bv 64 ASTAGE). unfold ASTAGE in w1.
      replace ASTAGE with (bv_unsigned w1) by (subst w1; unfold ASTAGE; rewrite unsigned_lit; lia).
      eapply implMA_msys.
      eapply (read_i_spec RNG) with (lo := LO) (junk := firstn (Z.to_nat CNT) sj) (errv := errv) (RLO2 := 0x5c4140)
        (RHI2 := 0x5d4180); subst w1;
        rewrite ?(unsigned_lit (usp + -128)) by lia; rewrite ?(unsigned_lit Symbols.AsanUbsan.s_read_stage) by lia;
          rewrite ?errno_addr_ATP;
          unfold ATP; rewrite ?unsigned_lit by lia;
        try reflexivity;
        first [ exact MI | exact ST | exact Hgot | exact Hshb | exact Hini | exact Hlay | exact Hrread | exact SJ1 |
          exact ERR | exact SWR | exact RGimg
              | idtac ].
      all: first [ eapply unpoisoned_sub; [exact SUNP| lia| lia]
                 | replace (shad 0x5c4140) with 0x800b0828 by reflexivity; replace (shad 0x5d4180) with 0x800b2830 by
                   reflexivity;
                   first [ exact SWR | eapply rng_sub'; [exact RGimsh| lia] ]
                 | eapply rng_sub'; [exact RGstk| lia]
                 | eapply rng_sub'; [exact RGimg| lia]
                 | lia
                 | unfold KHIGH; lia
                 | unfold app_blk, KLOW, KHIGH, KEND; lia
                 | unfold KEND; repeat match goal with |- _ /\ _ => split end; lia ]. }
    cbv beta. intros a s' RNG' ms' [-> [-> PO]].
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MUc & WMc & MI2 &
      ST2 & RES).
    unfold ATP in MUc, RES. rewrite ?unsigned_lit in MUc by lia. rewrite ?unsigned_lit in ST2 by lia. rewrite
      ?unsigned_lit in RES by lia.
    change (6113936 + -164) with 6113772 in MUc, RES.
    clear ERR GU SJ1. transport_after_call bsegs mm m2 MUc WMc.
    fix_ret.
    rename ST2 into ST2'.
    assert (WOKW : Forall (WOK usp) [(usp + -128 - 2208, usp + -128); (Symbols.AsanUbsan.s_read_stage,
      Symbols.AsanUbsan.s_read_stage + Z.of_nat (Z.to_nat CNT));
      (6113772, 6113772 + 4)]).
    { unfold WOK, WOKb, ALO, ASTAGE, ablk, AIMG_HI, KLS. repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
      lia. }
    assert (P2 : AHEAP AI L RNG (aps_m s) [HB (rd_buf st1) A (rd_cap st1)] m2).
    { eapply (AI_frame AI); [exact P0h| exact MUc| exact WMc|].
      pose proof (AI_layout AI _ _ _ _ _ P0h) as (Y1 & Y2 & Y3 & Y4 & _). unfold ALO in *.
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd].
      - left. left. lia.
      - left. right; left. exists (0x5c4140, 0x5d4180). split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear; tauto|
        cbn; lia].
      - left. right; left. exists (0x5d49e8, 0x5d49f0). split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear; tauto|
        cbn; lia]. }
    assert (ERR2 : exists errv', rw_cells bsegs m2 (errno_addr (Z_to_bv 64 ATP)) [C4 errv']).
    { rewrite errno_addr_ATP. destruct a as [e|bs]; destruct RES as (_ & X & _); eexists; exact X. }
    assert (BA2 : ABASE' stdout_init m2).
    { eapply (ABASE_munch usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary); [exact BA| exact WOKW|
      exact MUc| exact WMc| exact MI2| exact ST2'| | exact ERR2].
      destruct SE as (flags & mode & ee & wend & tail & Hc & HRR). exists flags, mode, ee, wend, tail. split; [| exact
        HRR].
      eapply rw_cells_magree; [eapply magree_of_munch; [exact MUc| exact WMc]| exact Hc|]. intros a' Ha'. cbn in Ha' |-
        *. lia. }
    assert (ARG2 : AARGV' m2) by (eapply (AARGV_munch usp USP16 USPLO USPHI argv P0 P1 slack0 slack1 RA0 RA1 (usp +
      -128)); [lia| exact WOKW| exact MUc| exact WMc| exact ARG]).
    remember (firstn (ASTAGE_LEN - Z.to_nat CNT) (skipn (Z.to_nat CNT) sj)) as JR eqn:EJR. clear EJR.
    pose proof (rng_fp_le _ _ _ _ (fp_le_refl RNG) RGA) as RGA2.
    clear MUc WMc WOKW.
    destruct a as [e|bs]; cbn [read_ret] in *.
    -
      destruct RES as (SJ1' & ERRe & He).
      pose proof BA2 as (ST3 & MI3 & _). pose proof (drv_got_of_aheap AI _ _ _ _ _ P2) as (GSE & PSE & _). unfold
        AGOT_STDERRP, ASTDERRP in GSE, PSE.
      destruct ARG2 as (_ & _ & A1f). destruct (A1f ltac:(lia)) as [B1 A1]. pose proof (astring_facts usp _ _ _ _ _ A1)
        as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
      apply implMA_from_evtF.
      replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity).
      zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear; intros K0; rewrite ?unsigned_lit in K0 by lia;
        lia). clear K0.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
      cbn [io_diag ioA io_S].
      eapply afprintf_exit with (LB := [HB (rd_buf st1) A (rd_cap st1)]) (d := DReadError arg1);
        lazymatch goal with
        | |- adiag_args _ _ _ _ _ _ _ => idtac
        | |- forall ms'', aat_exit _ _ _ ms'' -> _ => intros ms'' AE; apply implMA_ret; apply evtF_done; exact AE
        | |- _ => eassumption
        end.
      cbn [adiag_args]. split; [reflexivity|]. exists slack1, RA1. destruct A1 as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 &
        Y8).
      rewrite ?unsigned_lit by lia. unfold GLOBALS_TOP, FmtFp.INT_MAX. destruct (RG1 ltac:(lia)) as [RGa1 RRa1].
      repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
    - destruct RES as (SJ1' & ERRe & Hbs).
      pose proof (bytes_at_bound _ _ _ _ (proj2 (proj1 SJ1'))) as BB. cbn [cells_bytes cbytes app] in BB. rewrite
        !length_app, length_skipn in BB.
      apply implMA_from_evtF.
      zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0 Hbs CAPR LEN0 CNTR LENR; clear; intros; rewrite
        ?unsigned_lit in K0 by lia; lia). clear K0.
      zstep. zstep. if_cases K1; zify_cond K1.
      +
        pose proof BA2 as (ST3 & MI3 & FR3 & AS3 & SE3 & GU3 & TR3 & HI3 & ROD3 & RCS3 & RCB3 & RSG3 & [errv3 ERR3] &
          SOF3).
        rewrite errno_addr_ATP in ERR3.
        pose proof RSG3 as [(SUNP3 & _ & SWR3 & _) _]. unfold RSTG in SUNP3, SWR3. cbn [r_lo r_hi r_rlo r_rhi] in SUNP3,
          SWR3.
        pose proof (ASHENV _ _ _ _ _ P2) as ENV2. pose proof ENV2 as (Hgot2 & Hric2 & Hshb2 & Hini2 & Hlay2 & Hrmem2 &
          _).
        pose proof (AI_block AI _ _ _ _ _ (rd_buf st1) A (rd_cap st1) P2 ltac:(left; reflexivity)) as (_ & _ & _ & _ &
          SHA2 & WRA2 & _ & (RLO' & RHI' & Ar1' & Ar2' & Ar3' & Ar4' & ARR' & ARW')).
        apply (proj1 (rw_cells_app _ _ _ [CB (length bs) bs] _)) in SJ1'. destruct SJ1' as [SJa SJb]. cbn [cells_size
          csize Nat.add] in SJb.
        pose proof (rw_cells_bytes_at _ _ _ _ SJa) as SRCB. cbn [cells_bytes cbytes app] in SRCB. rewrite app_nil_r in
          SRCB.
        pose proof BLK as BLK2. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLK2. destruct BLK2 as
          [BLK1 BLK2].
        cbn [cells_size csize Nat.add] in BLK2. replace (length DATA + 0)%nat with (length DATA) in BLK2 by lia.
        apply (rw_cells_split_CB bsegs _ _ [] _ _ [] [length bs; (Z.to_nat (rd_cap st1 - LEN) - length bs)%nat]) in
          BLK2; [| cbn; lia].
        cbn [mk_CB_cells app] in BLK2.
        apply (proj1 (rw_cells_app _ _ _ [_] _)) in BLK2. destruct BLK2 as [BLK2 BLK3]. cbn [cells_size csize Nat.add]
          in BLK3.
        pose proof (block_hull RNG m2 (A + LEN) (Z.of_nat (length bs)) RLO' RHI' ltac:(lia) Ar1' Ar2' ltac:(lia)
          ltac:(lia) ltac:(lia) ARR' ARW') as (HR & HW & Hh1 & Hh2 & Hh3 & Hh4 & Hh5 & Hh6).
        pose proof (hull_props (A + LEN) (Z.of_nat (length bs)) ltac:(lia)) as (_ & _ & _ & _ & Hp5 & Hp6).
        assert (UPD : unpoisoned m2 (A + LEN) (A + LEN + Z.of_nat (length bs))).
        { eapply unpoisoned_sub; [apply (ablock_unpoisoned m2 A (rd_cap st1) SHA2); first [clear -BR4;
          Z.div_mod_to_equations; lia | lia] | lia | lia]. }
        assert (UPS : unpoisoned m2 Symbols.AsanUbsan.s_read_stage (Symbols.AsanUbsan.s_read_stage + Z.of_nat (length
          bs))) by (eapply unpoisoned_sub; [exact SUNP3|
          lia| lia]).
        unfold ASTAGE.
        zstep. zstep. zstep. zstep.
        zstep.
        eapply evtF_cut.
        { eapply (memcpy_i_spec RNG) with (lo := LO) (src := bs) (junk := firstn (length bs) junk)
                                           (RLO1 := 0x5c4140) (RHI1 := 0x5d4180) (RLO2 := hull_lo (A + LEN)) (RHI2 :=
                                             hull_hi (A + LEN) (Z.of_nat (length bs)));
            rewrite ?unsigned_lit by lia;
            lazymatch goal with
            | |- mem_inv _ _ => exact MI3
            | |- stk _ _ _ _ => exact ST3
            | |- bytes_at _ _ _ _ => exact SRCB
            | |- rw_cells _ _ _ [CB _ _] => replace (Z.to_nat (Z.of_nat (length bs))) with (length bs) by lia; replace
              (A + LEN) with (A + Z.of_nat (length DATA)) by lia; exact BLK2
            | |- rw_cells _ _ _ _ => assumption
            | |- length _ = _ => lia
            | |- app_blk _ _ => first [ eapply ablk_app_blk; [eapply ablk_sub; [exact BR1| lia| lia]| lia] | unfold
              app_blk, KLOW, KHIGH, KEND in *; lia ]
            | |- unpoisoned _ _ _ => assumption
            | |- wr_at _ _ (shad 0x5c4140) _ => exact SWR3
            | |- wr_at _ _ _ _ => assumption
            | |- rng_aimg _ => exact RGimg
            | |- rng _ (shad 0x5c4140) _ => replace (shad 0x5c4140) with 0x800b0828 by reflexivity; replace (shad
              0x5d4180) with 0x800b2830 by reflexivity;
                                            eapply rng_sub'; [exact RGimsh| lia]
            | |- rng _ (shad _) _ => assumption
            | |- rng _ LO _ => eapply rng_sub'; [exact RGstk| lia]
            | |- rng _ Symbols.AsanUbsan.s_read_stage _ => eapply rng_sub'; [exact RGimg| lia]
            | |- rng _ (A + LEN) _ => eapply rng_sub'; [exact RGA2| lia]
            | |- _ /\ _ => unfold KEND in *; repeat match goal with |- _ /\ _ => split end; lia
            | |- _ => unfold KHIGH in *; lia
            end. }
        cbv beta. intros ms'' PO.
        destruct PO as (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m3 & -> & MUd & WMd & MI4
          & ST4 & NB & _).
        rewrite !(unsigned_lit (A + LEN)) in MUd, NB by lia. rewrite !(unsigned_lit (Z.of_nat (length bs))) in MUd, NB
          by lia.
        rewrite ?(unsigned_lit (usp + -128)) in MUd, ST4 by lia.
        clear ST3 ST2' BLK2 GU3 BLK. transport_after_call bsegs m2 m3 MUd WMd.
        fix_ret.
        assert (WOKD : Forall (WOK usp) [(usp + -128 - 2240, usp + -128); (A + LEN, A + LEN + Z.of_nat (length bs))]).
        { unfold WOK, WOKb, ALO. constructor; [cbn [fst snd]; lia| constructor; [| constructor]].
          cbn [fst snd]. right; right; right; left. eapply ablk_sub; [exact BR1| lia| lia]. }
        assert (P3 : AHEAP AI L RNG (aps_m s) [HB (rd_buf st1) A (rd_cap st1)] m3).
        { eapply (AI_frame AI); [exact P2| exact MUd| exact WMd|].
          pose proof (AI_layout AI _ _ _ _ _ P2) as (Y1 & Y2 & Y3 & Y4 & _). unfold ALO in *.
          constructor; [| constructor; [| constructor]]; cbn [fst snd].
          - left. left. lia.
          - right; left. exists (HB (rd_buf st1) A (rd_cap st1)). split; [left; reflexivity| cbn; lia]. }
        assert (BA3 : ABASE' stdout_init m3).
        { eapply (ABASE_munch usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary); [exact BA2| exact WOKD|
          exact MUd| exact WMd| exact MI4| exact ST4| |].
          - destruct SE3 as (flags & mode & ee & wend & tail & Hc & HRR). exists flags, mode, ee, wend, tail. split; [|
            exact HRR].
            eapply rw_cells_magree; [eapply magree_of_munch; [exact MUd| exact WMd]| exact Hc|]. intros a' Ha'. cbn in
              Ha' |- *. lia.
          - exists errv3. rewrite errno_addr_ATP.
            first [ exact ERR3 | eapply rw_cells_magree; [eapply magree_of_munch; [exact MUd| exact WMd]| exact ERR3|];
              intros a' Ha'; cbn in Ha' |- *; lia ]. }
        assert (ARG3 : AARGV' m3) by (eapply (AARGV_munch usp USP16 USPLO USPHI argv P0 P1 slack0 slack1 RA0 RA1 (usp +
          -128)); [lia| exact WOKD| exact MUd| exact WMd| exact ARG2]).
        clear MUd WMd WOKD.
        zstep. zstep.
        apply evtF_done.
        replace (length bs =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; intros E; rewrite E in K1; apply K1;
          reflexivity).
        apply implMA_ret. apply evtF_done. cbn [POSTBODY]. unfold RDINV. cbn [rd_content rd_cap rd_buf].
        assert (LEN' : zlength (rd_content st1 ++ u8s_of_bytes bs) = LEN + Z.of_nat (length bs)).
        { unfold zlength, u8s_of_bytes. rewrite length_app, length_map. unfold zlength in LENZ. lia. }
        rewrite LEN'.
        pose proof (rw_cells_CB_join _ _ _ _ _ _ BLK1 ltac:(replace (A + Z.of_nat (length DATA)) with (A + LEN) by lia;
          replace (length bs) with (Z.to_nat (Z.of_nat (length bs))) by lia; exact NB)) as BLK1'.
        replace (Z.to_nat (Z.of_nat (length bs))) with (length bs) in BLK1' by lia.
        assert (BLK' : rw_cells bsegs m3 A [CB (length (DATA ++ bs)) (DATA ++ bs); CB (Z.to_nat (rd_cap st1 - Z.of_nat
          (length (DATA ++ bs)))) (firstn (Z.to_nat (rd_cap st1 - LEN) - length bs) (skipn (length bs) junk))]).
        { apply (proj2 (rw_cells_app _ _ _ [CB (length (DATA ++ bs)) (DATA ++ bs)] _)). rewrite length_app. split;
          [exact BLK1'|]. cbn [cells_size csize Nat.add].
          replace (A + Z.of_nat (length DATA + length bs + 0)) with (A + Z.of_nat (length DATA) + Z.of_nat (length bs +
            0)) by lia.
          replace (Z.to_nat (rd_cap st1 - Z.of_nat (length DATA + length bs))) with (Z.to_nat (rd_cap st1 - LEN) -
            length bs)%nat by lia. exact BLK3. }
        pose proof (rw_cells_CB_join _ _ _ _ _ _ SJb ltac:(replace (Symbols.AsanUbsan.s_read_stage + Z.of_nat (length bs
          + 0) + Z.of_nat
          (Z.to_nat CNT - length bs)) with (Symbols.AsanUbsan.s_read_stage + Z.of_nat (Z.to_nat CNT + 0)) by lia; exact
            SJ2)) as SJc.
        pose proof (rw_cells_CB_join _ _ _ _ _ _ SJa ltac:(replace (Symbols.AsanUbsan.s_read_stage + Z.of_nat (length
          bs)) with (Symbols.AsanUbsan.s_read_stage +
          Z.of_nat (length bs + 0)) by lia; exact SJc)) as SJ'.
        do 17 eexists. exists F, fc, m3, A, (DATA ++ bs), (firstn (Z.to_nat (rd_cap st1 - LEN) - length bs) (skipn
          (length bs) junk)).
        exists (bs ++ (skipn (length bs) (firstn (Z.to_nat CNT) sj) ++ JR)), 0x80084.
        split; [replace (Z.of_nat (length bs) + LEN) with (LEN + Z.of_nat (length bs)) by lia; reflexivity|].
        split; [left; split; reflexivity|].
        split; [rewrite HC; unfold u8s_of_bytes; rewrite map_app; reflexivity|].
        split; [| split; [| split; [exact BA3| split; [exact ARG3| split; [exact RG| exact FRM]]]]].
        { split; [exact P3|]. split; [exact SO0|]. split; [exact RK|]. split; [exact HA|]. split; [exact BLK'|]. unfold
          MAX_INPUT. split; [split; [lia| exact CAPK]|].
          split; [rewrite length_app; lia|]. split; [exact BR|]. split; [exact RGA2| exact RGAS]. }
        { unfold STAGE, ASTAGE. replace ASTAGE_LEN with (length bs + (Z.to_nat CNT - length bs + (ASTAGE_LEN - Z.to_nat
          CNT)))%nat by lia. exact SJ'. }
      +
        assert (Ebs : bs = []) by (destruct bs; [reflexivity| cbn [length] in K1; exfalso; rewrite ?unsigned_lit in K1
          by lia; lia]). subst bs.
        cbn [length Nat.eqb]. apply evtF_done.
        apply implMA_ret. apply evtF_done.
        cbn [POSTBODY]. unfold RDBRK.
        do 17 eexists. exists F, fc, m2, A, (rd_cap st1), DATA, junk.
        split; [rewrite LENZ; cbn [Z.of_nat]; reflexivity|].
        split; [exact HC|]. split; [| split; [exact BA2| split; [exact ARG2| split; [exact RG| exact FRM]]]].
        split; [exact P2|]. split; [exact SO0|]. split; [exact RK|]. split; [exact HA|]. split; [rewrite <- ELEN; exact
          BLK|]. unfold MAX_INPUT. split; [split; [lia| exact CAPK]|].
        split; [lia|]. split; [exact BR|]. split; [exact RGA2| exact RGAS].
  Qed.
  Lemma rd_read : forall (fd : Z) (st1 : rd_st) (s : APS) RNG x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (x23 : word) t3 t4 t5 t6
      (F : bvmap 5 word) (fc : bv 32) (mm : amem) (A : Z) (DATA junk sj : list byte),
    3 <= fd < 2^32 ->
    rd_content st1 = map bv_unsigned DATA -> BUF' mm s RNG (rd_buf st1) A (rd_cap st1) DATA junk -> STAGE mm sj -> Z.of_nat (length DATA) < rd_cap st1 ->
    ABASE' stdout_init mm -> AARGV' mm -> RNGS' RNG -> frm0 fc ->
    implMA RNG (rd_read_part fd arg1 st1) s (POSTBODY' fd)
      (GST Symbols.AsanUbsan.s_main_pcc x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1) (Z_to_bv 64
        (zlength (rd_content st1))) (Z_to_bv 64 fd) (Z_to_bv 64 (rd_cap st1)) (Z_to_bv 64 ASTAGE) x23 t3 t4 t5 t6 F fc
        mm).
  Proof using rc AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi USP16 USPLO USPHI
    DRV_CI HT BOT ASHENV HSTRN argv P0 P1 slack0 slack1 RA0 RA1 J8 ARGC2. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs;
    @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi;
    @USP16; @USPLO; @USPHI; @DRV_CI; @HT; @BOT; @ASHENV; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @J8;
    @ARGC2]).
    intros until sj. intros FD HC BU SJ LT BA ARG RG FRM.
    pose proof BU as (_ & _ & _ & _ & _ & [CAPR CAPK] & LENR & _). unfold MAX_INPUT in CAPR.
    pose proof BA as (_ & MI & _).
    assert (LENZ : zlength (rd_content st1) = Z.of_nat (length DATA)) by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
    rewrite LENZ.
    apply implMA_from_evtF.
    zstep. zstep. zstep. if_cases KW; zify_cond KW.
    -
      apply evtF_done.
      replace (Z_to_bv 64 (rd_cap st1 + - Z.of_nat (length DATA))) with (Z_to_bv 64 (rd_cap st1 - Z.of_nat (length DATA))) by (f_equal; lia).
      eapply (rd_read_core fd st1 s); try eassumption.
      replace (65536 <? rd_cap st1 - Z.of_nat (length DATA)) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    -
      zstep. apply evtF_done.
      eapply (rd_read_core fd st1 s); try eassumption.
      destruct (Z.ltb_spec0 65536 (rd_cap st1 - Z.of_nat (length DATA))); [reflexivity| lia].
  Qed.
End B2.
End CANSEC1.
End AD_main_B2.
Module AD_main_B3.
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit C8_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Stdio_iface MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Strnlen_iface.
Import BothWalks.C8_9.I_printf_formats C8_2.I_read C8_2.I_memcpy.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface C8_3.AD_kit C8_3.AD_ctx C8_10.AD_diag C8_10.AD_main_A C8_10.AD_main_B1
  C8_10.AD_main_B2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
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
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation wz := (Z_to_bv 64).
Notation gpv := (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p520).
Notation tpv := (Z_to_bv 64 ATP).
Section CANSEC1.
Context {rc : runConstT}.
Lemma shiftr26_zero_iff : forall a, 0 <= a -> (Z.shiftr a 26 = 0 <-> a < 67108864).
Proof using . ltac2:(PinC.pin_clear [@L]).
  intros a Ha. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 26) with 67108864.
  split; intros H; [| apply Z.div_small; lia].
  destruct (Z.lt_ge_cases a 67108864) as [L|G]; [exact L|]. exfalso.
  pose proof (Z.div_le_mono 67108864 a 67108864 ltac:(lia) G) as M. rewrite Z.div_same in M by lia. lia.
Qed.
Lemma is_primary_big : forall n, 65536 <= n -> AsanCtrl.is_primary n = false.
Proof using . ltac2:(PinC.pin_clear []).
  intros n Hn. unfold AsanCtrl.is_primary, AsanCtrl.needed0, AsanCtrl.rounded_size, AsanCtrl.rz_size, AsanCtrl.rz_log, AsanCtrl.rup, AsanCtrl.K_MAX_SIZE.
  repeat (replace (n <=? _) with false by (symmetry; apply Z.leb_gt; lia)).
  change (Z.shiftl 16 7) with 2048. apply Z.leb_gt.
  rewrite Z.max_l by lia. Z.div_mod_to_equations. lia.
Qed.
Lemma implMA_bind_assoc : forall {X Y W} RNG (ma : @Monad.M APS X) (g : X -> @Monad.M APS Y) (f : Y -> @Monad.M APS W) s Q ms,
  implMA RNG (Monad.mbind ma (fun a => Monad.mbind (g a) f)) s Q ms -> implMA RNG (Monad.mbind (Monad.mbind ma g) f) s Q ms.
Proof using . ltac2:(PinC.pin_clear []).
  intros X Y W RNG ma g f s Q ms H. unfold implMA, Monad.mbind, ebind in *.
  apply implF_bind_assoc. eapply implF_bind_cong; [| exact H].
  intros [|[a s']] RNG' ms'; cbn [ITree.bind fst snd]; intros H'; exact H'.
Qed.
Section B3.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Notation argc := (Z.of_nat (length argv)).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  Variable J8 : list byte.
  Notation ABASE' := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK canary).
  Notation AMFRAME' := (AMFRAME usp S0 S1 S2 S3 S4 S5 S6 S7 J8).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AARGV' := (AARGV usp argv P0 P1 slack0 slack1 RA0 RA1).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  Hypothesis UM_e48 : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_p54] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_pa8] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_pcc] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_p1fc] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; Symbols.AsanUbsan.s_target_run_p64] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; Symbols.AsanUbsan.s_target_run_pf8] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).
  Notation GST pc x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).
  Notation ioS := (ioA AAllocAsan).
  Notation BUF' := (BUF AI L).
  Notation RDINV' := (RDINV AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  Notation RDBRK' := (RDBRK AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  Notation POSTBODY' := (POSTBODY AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  Hypothesis ARGC2 : argc = 2.
  Lemma dpost_block_cells : forall LB m m' p A n cs,
    aheap_pres CI LB (usp + -128) m m' -> astk_shadow_pres (usp + -128) m m' -> In (HB p A n) LB ->
    rw_cells bsegs m A cs -> Z.of_nat (cells_size cs) <= n -> rw_cells bsegs m' A cs.
  Proof using rc AI usp USPLO argv. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @USPLO; @argv]).
    intros LB m m' p A n cs HP HS HIN RW SZ. eapply rw_cells_magree; [eapply magree_of_dpost; [exact HP| exact HS]| exact RW|].
    intros a Ha. left. right; right; left. exists (HB p A n). split; [exact HIN| cbn; lia].
  Qed.
  Lemma dpost_stage : forall LB m m' sj,
    aheap_pres CI LB (usp + -128) m m' -> astk_shadow_pres (usp + -128) m m' -> STAGE m sj -> STAGE m' sj.
  Proof using rc AI usp DRV_CI. ltac2:(PinC.pin_clear [@rc; @AI; @usp; @DRV_CI]).
    intros LB m m' sj HP HS SJ. unfold STAGE in SJ. unfold STAGE.
    eapply rw_cells_magree; [eapply magree_of_dpost; [exact HP| exact HS]| exact SJ|].
    intros a Ha. left. right; left. exists (0x5c4140, 0x5d4180). split; [apply DRV_CI; unfold drv_img_ranges; cbn; repeat (first [left; reflexivity | right])|].
    cbn in Ha. unfold ASTAGE in Ha. cbn [fst snd]. clear - Ha. pose proof ASTAGE_LEN_Z as STGZ. Stdlib.micromega.Lia.lia.
  Qed.
  Definition after_test (fd : Z) (st : rd_st) : @Monad.M APS (rd_st + rd_result) :=
    g <- (if MAX_INPUT <=? rd_cap st then io_diag ioS DTooBig ;;; mret None
          else nb <- amalloc_M (rd_cap st * 2) ;;
               match nb with
               | None => io_diag ioS DOom ;;; mret None
               | Some nb' => afree_M (rd_buf st) ;;; mret (Some (mkRd nb' (rd_cap st * 2) (rd_content st)))
               end) ;;
    match g with None => mret (inr RdExit) | Some st1 =>
         let want0 := rd_cap st1 - zlength (rd_content st) in
         let cnt := if 65536 <? want0 then 65536 else want0 in
         a <- msys (NRead fd ASTAGE cnt) (dec_read ASTAGE cnt) ;;
         match a with
         | RdErr _ => io_diag ioS (DReadError arg1) ;;; mret (inr RdExit)
         | RdData bs =>
             if (length bs =? 0)%nat then mret (inr (RdDone (rd_buf st1) (rd_content st1)))
             else mret (inl (mkRd (rd_buf st1) (rd_cap st1) (rd_content st1 ++ u8s_of_bytes bs)))
         end end.
  Lemma rd_nogrow : forall (fd : Z) (st : rd_st) (s : APS) RNG x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      (F : bvmap 5 word) (fc : bv 32) (mm : amem) (A : Z) (DATA junk sj : list byte),
    3 <= fd < 2^32 ->
    rd_content st = map bv_unsigned DATA -> BUF' mm s RNG (rd_buf st) A (rd_cap st) DATA junk -> STAGE mm sj -> Z.of_nat (length DATA) < rd_cap st ->
    ABASE' stdout_init mm -> AARGV' mm -> RNGS' RNG -> frm0 fc ->
    implMA RNG (rd_read_part fd arg1 st) s (POSTBODY' fd)
      (GST 0x80088 x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1) (Z_to_bv 64 (zlength (rd_content st))) (Z_to_bv 64 fd) (Z_to_bv 64 (rd_cap st)) (Z_to_bv 64 ASTAGE) (Z_to_bv 64 A) t3 t4 t5 t6 F fc mm).
  Proof using rc AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi USP16 USPLO USPHI
    DRV_CI HT BOT ASHENV HSTRN argv P0 P1 slack0 slack1 RA0 RA1 J8 ARGC2. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs;
    @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi;
    @USP16; @USPLO; @USPHI; @DRV_CI; @HT; @BOT; @ASHENV; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @J8;
    @ARGC2]).
    intros until sj. intros FD HC BU SJ LT BA ARG RG FRM.
    pose proof BA as (_ & MI & _).
    apply implMA_from_evtF. zstep. zstep. apply evtF_done.
    eapply rd_read; first [exact ARGC2 | exact FD | exact HC | exact BU | exact SJ | exact BA | exact ARG | exact RG |
      exact FRM | eassumption | lia].
  Qed.
  Lemma rd_grow : forall (fd : Z) (st : rd_st) (s : APS) RNG x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      (F : bvmap 5 word) (fc : bv 32) (mm : amem) (A : Z) (DATA junk sj : list byte),
    3 <= fd < 2^32 ->
    rd_content st = map bv_unsigned DATA -> BUF' mm s RNG (rd_buf st) A (rd_cap st) DATA junk -> STAGE mm sj -> Z.of_nat (length DATA) = rd_cap st ->
    ABASE' stdout_init mm -> AARGV' mm -> RNGS' RNG -> frm0 fc ->
    implMA RNG (after_test fd st) s (POSTBODY' fd)
      (GST 0x80090 x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1) (Z_to_bv 64 (zlength (rd_content st))) (Z_to_bv 64 fd) (Z_to_bv 64 (rd_cap st)) (Z_to_bv 64 ASTAGE) (Z_to_bv 64 A) t3 t4 t5 t6 F fc mm).
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi
    RSTK_rlo USP16 USPLO USPHI DRV_CI HT BOT DMALLOC DFREE ASHENV HSTRN argv P0 P1 slack0 slack1 RA0 RA1 J8 UM_e9c
    UF_ec0 UM0 UF0 ARGC2. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4;
    @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi; @RSTK_rlo; @USP16; @USPLO; @USPHI;
    @DRV_CI; @HT; @BOT; @DMALLOC; @DFREE; @ASHENV; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @J8; @UM_e9c;
    @UF_ec0; @UM0; @UF0; @ARGC2; @geoA']).
    intros until sj. intros FD HC BU SJ K00 BA ARG RG FRM.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *. atop_facts.
    assert (LENZ : zlength (rd_content st) = Z.of_nat (length DATA)) by (rewrite HC; unfold zlength; rewrite length_map;
      reflexivity).
    pose proof BU as (P0h & SO0 & RK & HA & BLK & [CAPR [k [K0' CAPK]]] & LENR & BR & RGA & RGAS). unfold MAX_INPUT in
      CAPR.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF). unfold AMFRAME
      in FR. rewrite errno_addr_ATP in ERR.
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & RGa0 & RRa0 & RG1).
    pose proof BR as (BR1 & BR2 & BR3 & BR4). pose proof (ablk_lin _ _ BR1) as (BL1 & BL2 & BL3 & BL4). unfold AIMG_HI
      in BL1.
    pose proof ASTAGE_LEN_Z as STGZ. pose proof SJ as SJ0. unfold STAGE, ASTAGE in SJ.
    rewrite LENZ. unfold after_test.
    apply implMA_from_evtF.
    zstep. zstep. if_cases K0; zify_cond K0.
    {
      assert (GE : 67108864 <= rd_cap st).
      { destruct (Z.lt_ge_cases (rd_cap st) 67108864) as [L'|G]; [| exact G]. exfalso. apply K0.
        apply (proj2 (shiftr26_zero_iff (Z.of_nat (length DATA)) ltac:(lia))). lia. }
      replace (MAX_INPUT <=? rd_cap st) with true by (symmetry; apply Z.leb_le; unfold MAX_INPUT; lia).
      destruct (drv_got_of_aheap AI _ _ _ _ _ P0h) as (GSE & PSE & _). unfold AGOT_STDERRP, ASTDERRP in GSE, PSE.
      zstep. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
      apply implMA_bind_assoc. cbn [io_diag ioA io_S].
      eapply afprintf_exit with (LB := [HB (rd_buf st) A (rd_cap st)]) (d := DTooBig);
        lazymatch goal with
        | |- adiag_args _ _ _ _ _ _ _ => cbn [adiag_args]; split; [reflexivity|]; rewrite unsigned_lit by lia;
          reflexivity
        | |- forall ms'', aat_exit _ _ _ ms'' -> _ => intros ms'' AE; apply implMA_mret_bind; cbv beta iota; apply
          implMA_ret; apply evtF_done; exact AE
        | |- _ => eassumption
        end. }
    assert (LTM : rd_cap st < 67108864).
    { rewrite <- K00. apply (proj1 (shiftr26_zero_iff (Z.of_nat (length DATA)) ltac:(lia))). exact K0. }
    replace (MAX_INPUT <=? rd_cap st) with false by (symmetry; apply Z.leb_gt; unfold MAX_INPUT; lia).
    zstep. zstep. zstep. apply evtF_done.
    apply implMA_bind_assoc.
    replace (Z.shiftl (Z.of_nat (length DATA)) 1) with (rd_cap st * 2) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    eapply implMA_bind.
    { eapply (dmalloc_M AI DMALLOC L RNG) with (lo := LO); try reflexivity; rewrite ?(unsigned_lit (usp + -128)) by lia;
        first [ exact P0h | exact MI | exact ST | exact BOT | exact UM_e9c | exact UM0 | exact RGtop | exact RK | match
          goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _ Hr); lia end | unfold AMALLOC_STACK;
          lia | unfold AREQMAX; lia | idtac ].
      all: rewrite ?unsigned_lit by lia; unfold AMALLOC_PC; lia. }
    cbv beta. intros r s1 RNG1 ms1 [SOE PO].
    destruct PO as (LE1 & u0 & u1 & u2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MI1 &
      ST1 & HPR & HSP & RR).
    rewrite ?(unsigned_lit (usp + -128)) in ST1, HPR, HSP by lia.
    fix_ret. cbn [aps_m aset_m fst snd] in RR.
    assert (RG1' : RNGS' RNG1) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE1| exact RG]).
    pose proof RG1' as (RGstk1 & RGtop1 & RGimg1 & RGimsh1 & RGfs1 & RRS1 & RRF1 & RRB1 & RG01 & _).
    assert (ARG1m : AARGV' m1) by (eapply (AARGV_after_dpost AI usp USP16 USPLO USPHI); [exact HPR| exact HSP| exact
      ARG]).
    assert (FR1 : AMFRAME' m1).
    { unfold AMFRAME. eapply rw_cells_magree; [eapply magree_of_dpost; [exact HPR| exact HSP]| exact FR|]. intros a Ha.
      left. left. cbn in Ha. lia. }
    assert (BLK1 : rw_cells bsegs m1 A [CB (length DATA) DATA; CB (Z.to_nat (rd_cap st - Z.of_nat (length DATA)))
      junk]).
    { eapply dpost_block_cells; [exact HPR| exact HSP| left; reflexivity| exact BLK| cbn; lia]. }
    assert (SJ1 : STAGE m1 sj) by (eapply dpost_stage; [exact HPR| exact HSP| exact SJ0]).
    clear SJ. pose proof SJ1 as SJ1u. unfold STAGE, ASTAGE in SJ1u.
    destruct r as [nb|].
    2:{
        destruct RR. }
    destruct RR as (A' & junk' & -> & BR' & HEAP1 & NBLK & RGN & RGNS & HEXP).
    specialize (HEXP (is_primary_big (rd_cap st * 2) ltac:(lia))).
    assert (BA1 : ABASE' stdout_init m1).
    { eapply (ABASE_after_dpost AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK RSTK_rlo USP16 USPLO USPHI DRV_CI canary);
        [exact HPR| exact HSP| exact HEAP1| exact MI1| exact ST1| exact BA]. }
    pose proof BR' as (BQ1 & BQ2 & BQ3 & BQ4). pose proof (ablk_lin _ _ BQ1) as (BM1 & BM2 & BM3 & BM4). unfold AIMG_HI
      in BM1.
    pose proof (AI_hb_ids AI _ _ _ _ _ HEAP1) as ND.
    assert (DISJ : A' + rd_cap st * 2 <= A \/ A + rd_cap st <= A').
    { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB nb A' (rd_cap st * 2)) (HB (rd_buf st) A (rd_cap st)) HEAP1
      ltac:(left; reflexivity) ltac:(right; left; reflexivity)) as D.
      cbn [ab_addr ab_size] in D. apply D. intros E. injection E. intros _ _ Eid.
      unfold hb_ids in ND. cbn [flat_map ab_kind] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI.
        rewrite Eid. left. reflexivity. }
    apply implMA_bind_assoc.
    pose proof BA1 as (ST1' & _ & _ & AS1 & SE1 & GU1 & TR1 & HI1 & ROD1 & RCS1 & RCB1 & RSG1 & [errv1 ERR1] & SOF1).
      rewrite errno_addr_ATP in ERR1.
    apply implMA_from_evtF. zstep. if_cases K1; zify_cond K1; try (exfalso; rewrite ?unsigned_lit in K1 by lia; lia).
      clear K1.
    zstep. zstep. if_cases K2; zify_cond K2; try (exfalso; lia). clear K2.
    zstep. zstep. zstep. zstep.
    zstep.
    apply (rw_cells_split_CB _ _ _ [] _ _ [] [length DATA; Z.to_nat (rd_cap st * 2) - length DATA]%nat) in NBLK; [| cbn;
      lia]. cbn [mk_CB_cells app] in NBLK.
    apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) (firstn (length DATA) junk')] _)) in NBLK. destruct NBLK as [NB1
      NB2]. cbn [cells_size csize Nat.add] in NB2.
    pose proof BLK1 as SRC. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in SRC. destruct SRC as [SRC
      _].
    pose proof (rw_cells_bytes_at _ _ _ _ SRC) as SRCB. cbn [cells_bytes cbytes app] in SRCB. rewrite app_nil_r in SRCB.
      clear SRC.
    pose proof (AI_block AI _ _ _ _ _ (rd_buf st) A (rd_cap st) HEAP1 ltac:(right; left; reflexivity)) as (_ & _ & RGA1
      & _ & SHA1 & _ & _ & (RLOa & RHIa & Aa1 & Aa2 & Aa3 & Aa4 & ARRa & ARWa)).
    pose proof (AI_block AI _ _ _ _ _ nb A' (rd_cap st * 2) HEAP1 ltac:(left; reflexivity)) as (_ & _ & _ & _ & SHN1 & _
      & _ & (RLOb & RHIb & Ab1 & Ab2 & Ab3 & Ab4 & ARRb & ARWb)).
    pose proof (block_hull RNG1 m1 A (Z.of_nat (length DATA)) RLOa RHIa ltac:(lia) Aa1 Aa2 ltac:(lia) ltac:(lia)
      ltac:(lia) ARRa ARWa) as (HRa & HWa & Ha1 & Ha2 & Ha3 & Ha4 & Ha5 & Ha6).
    pose proof (block_hull RNG1 m1 A' (Z.of_nat (length DATA)) RLOb RHIb ltac:(lia) Ab1 Ab2 ltac:(lia) ltac:(lia)
      ltac:(lia) ARRb ARWb) as (HRb & HWb & Hb1 & Hb2 & Hb3 & Hb4 & Hb5 & Hb6).
    pose proof (hull_props A (Z.of_nat (length DATA)) ltac:(lia)) as (_ & _ & _ & _ & Pa5 & Pa6). pose proof (hull_props
      A' (Z.of_nat (length DATA)) ltac:(lia)) as (_ & _ & _ & _ & Pb5 & Pb6).
    assert (UPa : unpoisoned m1 A (A + Z.of_nat (length DATA))).
    { eapply unpoisoned_sub; [apply (ablock_unpoisoned m1 A (rd_cap st) SHA1); first [clear -BR4;
      Z.div_mod_to_equations; lia | lia] | lia | lia]. }
    assert (UPb : unpoisoned m1 A' (A' + Z.of_nat (length DATA))).
    { eapply unpoisoned_sub; [apply (ablock_unpoisoned m1 A' (rd_cap st * 2) SHN1); first [clear -BQ4;
      Z.div_mod_to_equations; lia | lia] | lia | lia]. }
    pose proof (ASHENV _ _ _ _ _ HEAP1) as ENV1. pose proof ENV1 as (Rgot & Rric & Rshb & Rini & Rlay & Rmem & _).
    assert (EuA : bv_unsigned (Z_to_bv 64 A) = A) by (apply unsigned_lit; lia).
    assert (EuN : bv_unsigned (Z_to_bv 64 A') = A') by (apply unsigned_lit; lia).
    assert (EuL : bv_unsigned (Z_to_bv 64 (Z.of_nat (length DATA))) = Z.of_nat (length DATA)) by (apply unsigned_lit;
      lia).
    eapply evtF_cut.
    { eapply (memcpy_i_spec RNG1) with (lo := LO) (src := DATA) (junk := firstn (length DATA) junk')
                                        (RLO1 := hull_lo A) (RHI1 := hull_hi A (Z.of_nat (length DATA))) (RLO2 :=
                                          hull_lo A') (RHI2 := hull_hi A' (Z.of_nat (length DATA)));
        rewrite ?EuA, ?EuN, ?EuL; rewrite ?unsigned_lit by lia;
        lazymatch goal with
        | |- mem_inv _ _ => exact MI1
        | |- stk _ _ _ _ => exact ST1
        | |- bytes_at _ _ _ _ => exact SRCB
        | |- rw_cells _ _ _ [CB _ _] => replace (Z.to_nat (Z.of_nat (length DATA))) with (length DATA) by lia; exact NB1
        | |- rw_cells _ _ _ _ => assumption
        | |- length _ = _ => lia
        | |- app_blk A _ => eapply ablk_app_blk; [eapply ablk_sub; [exact BR1| lia| lia]| lia]
        | |- app_blk A' _ => eapply ablk_app_blk; [eapply ablk_sub; [exact BQ1| lia| lia]| lia]
        | |- app_blk _ _ => unfold app_blk, KLOW, KHIGH, KEND in *; lia
        | |- unpoisoned _ _ _ => assumption
        | |- wr_at _ _ _ _ => assumption
        | |- rng_aimg _ => exact RGimg1
        | |- rng _ (shad _) _ => assumption
        | |- rng _ LO _ => eapply rng_sub'; [exact RGstk1| lia]
        | |- rng _ A _ => eapply rng_sub'; [exact RGA1| lia]
        | |- rng _ A' _ => eapply rng_sub'; [exact RGN| lia]
        | |- _ /\ _ => unfold KEND in *; repeat match goal with |- _ /\ _ => split end; lia
        | |- _ => unfold KHIGH in *; lia
        end. }
    cbv beta. intros ms2 PO.
    destruct PO as (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & -> & MUc & WMc & MI2 &
      ST2 & NB1' & _).
    rewrite !(unsigned_lit A') in MUc, NB1' by lia. rewrite !(unsigned_lit (Z.of_nat (length DATA))) in MUc, NB1' by
      lia. rewrite ?(unsigned_lit (usp + -128)) in MUc, ST2 by lia.
    clear BLK1 SRCB ARWa ARWb HWa HWb ST1 ST1' GU1 NB1.
    transport_after_call bsegs m1 m2 MUc WMc.
    fix_ret.
    assert (WOKW : Forall (WOK usp) [(usp + -128 - 2240, usp + -128); (A', A' + Z.of_nat (length DATA))]).
    { unfold WOK, WOKb, ALO. constructor; [cbn [fst snd]; lia| constructor; [| constructor]].
      cbn [fst snd]. right; right; right; left. eapply ablk_sub; [exact BQ1| lia| lia]. }
    assert (P2 : AHEAP AI L RNG1 (aps_m s1) [HB nb A' (rd_cap st * 2); HB (rd_buf st) A (rd_cap st)] m2).
    { eapply (AI_frame AI); [exact HEAP1| exact MUc| exact WMc|].
      pose proof (AI_layout AI _ _ _ _ _ HEAP1) as (Y1 & Y2 & Y3 & Y4 & _). unfold ALO in *.
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      - left. left. lia.
      - right; left. exists (HB nb A' (rd_cap st * 2)). split; [left; reflexivity| cbn; lia]. }
    assert (BA2 : ABASE' stdout_init m2).
    { eapply (ABASE_munch usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary); [exact BA1| exact WOKW|
      exact MUc| exact WMc| exact MI2| exact ST2| |].
      - destruct SE1 as (flags & mode & ee & wend & tail & Hc & HRR). exists flags, mode, ee, wend, tail. split; [|
        exact HRR].
        eapply rw_cells_magree; [eapply magree_of_munch; [exact MUc| exact WMc]| exact Hc|]. intros a' Ha'. cbn in Ha'
          |- *. lia.
      - exists errv1. rewrite errno_addr_ATP.
        first [ exact ERR1 | eapply rw_cells_magree; [eapply magree_of_munch; [exact MUc| exact WMc]| exact ERR1|];
          intros a' Ha'; cbn in Ha' |- *; lia ]. }
    assert (ARG2m : AARGV' m2) by (eapply (AARGV_munch usp USP16 USPLO USPHI argv P0 P1 slack0 slack1 RA0 RA1 (usp +
      -128)); [lia| exact WOKW| exact MUc| exact WMc| exact ARG1m]).
    clear MUc WMc WOKW.
    pose proof BA2 as (ST2' & _ & FR2 & AS2 & SE2 & GU2 & TR2 & HI2 & ROD2 & RCS2 & RCB2 & RSG2 & [errv2 ERR2] & SOF2).
      unfold AMFRAME in FR2. rewrite errno_addr_ATP in ERR2.
    zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (dfree_M AI DFREE L RNG1) with (lo := LO) (p := rd_buf st) (A := A) (n := rd_cap st); try reflexivity;
      rewrite ?(unsigned_lit (usp + -128)) by lia;
        first [ exact P2 | right; left; reflexivity | exact MI2 | exact ST2 | exact BOT | exact UF_ec0 | exact UF0 |
          exact RGtop1 | match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _ Hr); lia end |
          eapply aps_ok_rest; [exact SOE| exact RK] | unfold AFREE_STACK; lia | idtac ].
      all: rewrite ?unsigned_lit by lia; unfold AFREE_PC; lia. }
    cbv beta. intros [] s2 RNG2 ms3 [SOE3 PO].
    destruct PO as (LE2 & w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 &
      ST3 & HPR3 & HSP3 & HEAP3).
    rewrite ?(unsigned_lit (usp + -128)) in ST3, HPR3, HSP3 by lia.
    fix_ret. cbn [aps_m aset_m fst snd] in HEAP3.
    rewrite (lb_remove_secondA (rd_buf st) A (rd_cap st) (HB nb A' (rd_cap st * 2)) [] ND) in HPR3, HEAP3.
    assert (RG2' : RNGS' RNG2) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE2| exact RG1']).
    assert (BA3 : ABASE' stdout_init m3).
    { eapply (ABASE_after_dpost AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK RSTK_rlo USP16 USPLO USPHI DRV_CI canary);
        [exact HPR3| exact HSP3| exact HEAP3| exact MI3| exact ST3| exact BA2]. }
    assert (ARG3 : AARGV' m3) by (eapply (AARGV_after_dpost AI usp USP16 USPLO USPHI); [exact HPR3| exact HSP3| exact
      ARG2m]).
    assert (NB3 : rw_cells bsegs m3 A' [CB (length DATA) DATA; CB (Z.to_nat (rd_cap st * 2 - Z.of_nat (length DATA)))
      (firstn (Z.to_nat (rd_cap st * 2) - length DATA)%nat (skipn (length DATA) junk'))]).
    { eapply dpost_block_cells; [exact HPR3| exact HSP3| left; reflexivity| | cbn; lia].
      apply (proj2 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)). split; [rewrite Nat2Z.id in NB1'; exact NB1'|].
      cbn [cells_size csize Nat.add]. replace (Z.to_nat (rd_cap st * 2 - Z.of_nat (length DATA))) with (Z.to_nat (rd_cap
        st * 2) - length DATA)%nat by (first [clear; lia | lia]). exact NB2. }
    assert (SJ3 : STAGE m3 sj).
    { eapply dpost_stage; [exact HPR3| exact HSP3|]. unfold STAGE, ASTAGE. exact SJ1u. }
    pose proof (AI_block AI _ _ _ _ _ nb A' (rd_cap st * 2) HEAP3 ltac:(left; reflexivity)) as (_ & _ & RGN3 & RGNS3 & _
      & _ & (ch3 & CH3 & SZ3 & UB3) & _).
    assert (HA3 : A' = aptr_addr_M s2 nb).
    { unfold aptr_addr_M, AsanCtrl.aptr_addr. rewrite CH3. apply UB3. apply is_primary_big. lia. }
    clear HPR3 NB1' NB2.
    apply implMA_mret_bind. cbv beta iota.
    rewrite <- LENZ.
    eapply (rd_read AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L) with (st1 := mkRd nb (rd_cap
      st * 2) (rd_content st)) (s := s2);
      cbn [rd_buf rd_cap rd_content]; first [exact FD | exact HC | exact SJ3 | exact BA3 | exact ARG3 | exact RG2' |
        exact FRM | eassumption | lia | idtac].
    split; [exact HEAP3|]. split; [rewrite (aps_so_of_rest _ _ SOE3), (aps_so_of_rest _ _ SOE); exact SO0|].
    split; [eapply aps_ok_rest; [exact SOE3|]; eapply aps_ok_rest; [exact SOE| exact RK]|]. split; [exact HA3|]. split;
      [exact NB3|].
    assert (CAP2 : rd_cap st * 2 <= 67108864).
    { rewrite CAPK in LTM |- *. change 67108864 with (2 ^ 26) in LTM |- *. apply Z.pow_lt_mono_r_iff in LTM; [| lia|
      lia].
      replace (2 ^ k * 2) with (2 ^ (k + 1)) by (rewrite Z.pow_add_r by lia; lia). apply Z.pow_le_mono_r; lia. }
    unfold MAX_INPUT. split; [split; [lia| exists (k + 1); split; [lia| rewrite CAPK, Z.pow_add_r by lia; lia]]|].
      split; [lia|].
    split; [exact BR'|]. split; [exact RGN3| exact RGNS3].
  Qed.
  Lemma rd_body : forall (fd : Z) (st : rd_st) (s : APS) RNG ms,
    3 <= fd < 2^32 -> RDINV' fd st s RNG ms ->
    implMA RNG (read_loop_body ioS amalloc_M afree_M ASTAGE fd arg1 st) s (POSTBODY' fd) ms.
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi
    RSTK_rlo USP16 USPLO USPHI DRV_CI HT BOT DMALLOC DFREE ASHENV HSTRN argv P0 P1 slack0 slack1 RA0 RA1 J8 UM_e9c
    UF_ec0 UM0 UF0 ARGC2. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4;
    @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi; @RSTK_rlo; @USP16; @USPLO; @USPHI;
    @DRV_CI; @HT; @BOT; @DMALLOC; @DFREE; @ASHENV; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @J8; @UM_e9c;
    @UF_ec0; @UM0; @UF0; @ARGC2; @geoA']).
    intros fd st s RNG ms FD RI.
    destruct RI as (x1 & t0 & t1 & t2 & x9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & mm & A & DATA & junk & sj & pc
                    & -> & PCX & HC & BU & SJ & BA & ARG & RG & FRM).
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    assert (LENZ : zlength (rd_content st) = Z.of_nat (length DATA)) by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
    pose proof BU as (P0h & SO0 & RK & HA & BLK & [CAPR [k [K0' CAPK]]] & LENR & BR & RGA & RGAS). unfold MAX_INPUT in CAPR.
    pose proof BA as (ST & MI & _).
    rewrite read_loop_body_eq. unfold rd_grow_part. rewrite LENZ.
    apply implMA_from_evtF.
    destruct PCX as [[-> ->]|[-> HNIL]].
    -
      zstep. if_cases K00; zify_cond K00.
      +
        replace (Z.of_nat (length DATA) =? rd_cap st) with true by (symmetry; apply Z.eqb_eq; lia).
        apply evtF_done.
        rewrite <- LENZ. eapply (rd_grow fd st s RNG); rewrite ?LENZ; first [exact FD | exact HC | exact BU | exact SJ | exact BA | exact ARG | exact RG | exact FRM | lia].
      +
        replace (Z.of_nat (length DATA) =? rd_cap st) with false by (symmetry; apply Z.eqb_neq; lia).
        apply evtF_done.
        apply implMA_mret_bind. cbv iota beta.
        rewrite <- LENZ. eapply (rd_nogrow fd st s RNG); first [exact FD | exact HC | exact BU | exact SJ | exact BA | exact ARG | exact RG | exact FRM | lia].
    -
      assert (D0 : DATA = []) by (destruct DATA; [reflexivity| rewrite HNIL in HC; discriminate]). subst DATA. cbn [length Z.of_nat] in *. change (Z.of_nat 0) with 0 in *.
      zstep. if_cases K00; zify_cond K00; [| exfalso; rewrite ?unsigned_lit in K00 by lia; lia].
      replace (0 =? rd_cap st) with false by (symmetry; apply Z.eqb_neq; lia).
      apply evtF_done.
      apply implMA_mret_bind. cbv iota beta.
      rewrite <- LENZ. eapply (rd_nogrow fd st s RNG); first [exact FD | exact HC | exact BU | exact SJ | exact BA | exact ARG | exact RG | exact FRM | cbn [length Z.of_nat]; lia].
  Qed.
  Definition POSTLOOP (fd : Z) (r : rd_result) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
    match r with
    | RdExit => aat_exit 2 s RNG ms
    | RdDone b c => RDBRK' fd b c s RNG ms
    end.
  Lemma rd_loop : forall (fuel : nat) (fd : Z) (st : rd_st) (s : APS) RNG ms,
    3 <= fd < 2^32 -> RDINV' fd st s RNG ms ->
    implMA RNG (mloop fuel (read_loop_body ioS amalloc_M afree_M ASTAGE fd arg1) st) s (POSTLOOP fd) ms.
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi
    RSTK_rlo USP16 USPLO USPHI DRV_CI HT BOT DMALLOC DFREE ASHENV HSTRN argv P0 P1 slack0 slack1 RA0 RA1 J8 UM_e9c
    UF_ec0 UM0 UF0 ARGC2. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4;
    @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi; @RSTK_rlo; @USP16; @USPLO; @USPHI;
    @DRV_CI; @HT; @BOT; @DMALLOC; @DFREE; @ASHENV; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @J8; @UM_e9c;
    @UF_ec0; @UM0; @UF0; @ARGC2]).
    induction fuel as [|fuel IH]; intros fd st s RNG ms FD RI.
    - cbn [mloop]. apply implMA_unr.
    - apply implMA_loop_S. eapply implMA_mono; [apply rd_body; [exact FD| exact RI]|].
      cbv beta. intros [st'|[|b c]] s' RNG' ms' PO; cbn [POSTBODY POSTLOOP] in PO |- *.
      + apply IH; [exact FD| exact PO].
      + apply evtF_done. exact PO.
      + apply evtF_done. exact PO.
  Qed.
End B3.
End CANSEC1.
End AD_main_B3.
Module AD_main_B4.
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image SysStep ITree Nodes
  Decode Arr FP MonadX Bytes InitMem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP MonadX Bytes InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit C8_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Stdio_iface MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Strnlen_iface.
Import BothWalks.C8_9.I_printf_formats C8_2.I_read C8_2.I_memcpy.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface C8_3.AD_kit C8_3.AD_ctx C8_10.AD_diag C8_10.AD_main_A C8_10.AD_main_B1
  C8_10.AD_main_B2 C8_10.AD_main_B3.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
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
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation wz := (Z_to_bv 64).
Notation gpv := (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p520).
Notation tpv := (Z_to_bv 64 ATP).
Section CANSEC1.
Context {rc : runConstT}.
Section B4.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Notation argc := (Z.of_nat (length argv)).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  Variable J8 : list byte.
  Notation ABASE' := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK canary).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AARGV' := (AARGV usp argv P0 P1 slack0 slack1 RA0 RA1).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  Hypothesis UM_e48 : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_p54] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_pa8] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_pcc] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_p1fc] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; Symbols.AsanUbsan.s_target_run_p64] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; Symbols.AsanUbsan.s_target_run_pf8] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).
  Notation GST pc x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).
  Notation ioS := (ioA AAllocAsan).
  Notation BUF' := (BUF AI L).
  Notation POSTLOOP' := (POSTLOOP AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  Notation RST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 len fd cap x23 t3 t4 t5 t6 F fc mm :=
    (GST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 ASTAGE) x23 t3 t4 t5 t6 F fc mm).
  Hypothesis ARGC2 : argc = 2.
  Definition RDONE (bufp : AsanCtrl.aptr) (content : list Z) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x23 : word) (F : bvmap 5 word) (fc : bv 32) (mm : amem)
           (A cap fd : Z) (DATA junk : list byte),
      ms = RST 0x800f8 x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 (zlength content) fd cap x23 t3 t4 t5 t6 F fc mm
      /\ content = map bv_unsigned DATA
      /\ BUF' mm s RNG bufp A cap DATA junk
      /\ ABASE' stdout_init mm /\ AARGV' mm /\ RNGS' RNG /\ frm0 fc.
  Definition POSTB (r : rd_result) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
    match r with
    | RdExit => aat_exit 2 s RNG ms
    | RdDone b c => RDONE b c s RNG ms
    end.
  Lemma amain_read_all : forall RNG st (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc : bv 32) (mm : amem),
    ABASE' stdout_init mm -> aps_so st = stdout_init -> aps_ok L st -> AHEAP AI L RNG (aps_m st) [] mm -> AARGV' mm -> RNGS' RNG ->
    bytes_at bsegs mm (usp + -8) (le8 (wz 0)) -> frm0 fc -> ASTG mm ->
    implMA RNG (read_all ioS amalloc_M afree_M ASTAGE arg1) st POSTB
      (MS (mkR (wz ASTAGE2_RET) (wz (usp + -128)) gpv tpv t0 t1 t2 (wz 2) S1 (wz 2) (wz (usp + 8)) a2 a3 a4 a5 a6 a7
               S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          bvmap_empty (wz 0x8002c) fc None mm (seg_rom bsegs)).
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi
    RSTK_rlo USP16 USPLO USPHI DRV_CI HT BOT DMALLOC DFREE ASHENV HSTRN argv P0 P1 slack0 slack1 RA0 RA1 VARGV J8 UM_e48
    UM_e9c UF_ec0 UM0 UF0 ARGC2. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3;
    @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi; @RSTK_rlo; @USP16; @USPLO; @USPHI;
    @DRV_CI; @HT; @BOT; @DMALLOC; @DFREE; @ASHENV; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @VARGV; @J8;
    @UM_e48; @UM_e9c; @UF_ec0; @UM0; @UF0; @ARGC2; @geoA']).
    intros until mm. intros BA SOI RK AH ARG RG U8 FRM [sj SJ].
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *. atop_facts.
    pose proof ASTAGE_LEN_Z as STGZ. unfold ASTAGE in SJ.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF). unfold AMFRAME
      in FR. rewrite errno_addr_ATP in ERR.
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & RGa0 & RRa0 & RG1). destruct (RG1
      ltac:(lia)) as [RGa1 RRa1].
    pose proof ARG as (B0 & A0 & A1f). destruct (A1f ltac:(lia)) as [B1 A1]. pose proof (astring_facts usp _ _ _ _ _ A1)
      as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    destruct A1 as (BY1 & HF1 & SL1 & LEN1 & LO1 & RC1 & IR1 & RLO1).
    destruct (drv_got_of_aheap AI _ _ _ _ _ AH) as (_ & _ & _ & GSSP).
    pose proof VARGV as (_ & _ & _ & NONUL & NOSL). pose proof (proj1 (Forall_forall _ _) NONUL _ (nth_In (n:=1%nat)
      argv [] ltac:(lia))) as A1NN. cbv beta in A1NN.
    assert (A1NOSL : path_has_slash (nth 1 argv []) = false).
    { destruct argv as [|a0' [|a1' l']]; cbn in ARGC2; try lia. cbn [tl] in NOSL. inversion NOSL as [|? ? [X _]]. exact
      X. }
    assert (STR1' : bytes_at bsegs mm P1 (nth 1 argv [] ++ [Z_to_bv 8 0])).
    { pose proof BY1 as X. unfold zb in X. change (fun z : Z => Z_to_bv 8 z) with (Z_to_bv 8) in X. rewrite
      (zbytes_map_unsigned' (nth 1 argv [])) in X || idtac.
      change (?p ++ Z_to_bv 8 0 :: slack1) with (p ++ ([Z_to_bv 8 0] ++ slack1)) in X. rewrite app_assoc in X. apply
        bytes_at_app in X. destruct X as [X _]. exact X. }
    unfold read_all. apply implMA_from_evtF.
    pose proof (u64ro_read bsegs mm (usp + 16) [wz P1] 0 (wz P1) (wz (usp + 16)) B1 eq_refl ltac:(lia) ltac:(unfold wa;
      f_equal; lia)) as RD.
    zstep. clear RD. zstep. zstep. zstep.
    remember READ_FUEL as rf eqn:Erf. clear Erf.
    apply evtF_done.
    replace (map (Z_to_bv 8) arg1) with (nth 1 argv []) by (symmetry; apply zbytes_map_unsigned').
    eapply implMA_bind.
    { eapply implMA_msys.
      eapply (open_spec RNG) with (lo := LO) (errv := errv) (canary := canary);
        rewrite ?(unsigned_lit (usp + -128)) by lia; rewrite ?(unsigned_lit P1) by lia; rewrite ?errno_addr_ATP; unfold
          ATP; rewrite ?unsigned_lit by lia;
        first [ exact ST | exact STR1' | exact ERR | exact GSSP | exact GU | exact MI | reflexivity | exact A1NN | exact
          A1NOSL | exact RGimg | idtac ].
      (* open_spec's TS premise (linux-process-semantics' NOpen TASK_SIZE conjunct): argv[1] ends inside its region, which
         ends at or below 2^47 (astring_facts F2 / F6 / F7) *)
      all: unfold got_ssp, ssp_guard, zlength in *; rewrite ?length_map in RGa1, F2;
           first [ eapply rng_sub'; [exact RGstk| lia] | eapply rng_sub'; [exact RGimg| lia] | eapply rng_sub'; [exact
             RGa1| lia] | lia ]. }
    cbv beta. intros r s' RNG' ms' [-> [-> PO]].
    destruct PO as (u0 & u1 & u2 & b1' & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MUc & WMc & MI1 &
      ST1 & ERR1 & _ & _ & _ & FDR).
    unfold ATP in MUc, ERR1. rewrite ?unsigned_lit in MUc by lia. rewrite ?(unsigned_lit (usp + -128)) in ST1 by lia.
      change (6113936 + -164) with 6113772 in MUc, ERR1.
    transport_after_call bsegs mm m1 MUc WMc.
    fix_ret.
    assert (WOKW : Forall (WOK usp) [(usp + -128 - 112, usp + -128); (6113772, 6113772 + 4)]).
    { unfold WOK, WOKb, ALO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    assert (AH1 : AHEAP AI L RNG (aps_m st) [] m1).
    { eapply (AI_frame AI); [exact AH| exact MUc| exact WMc|]. pose proof (AI_layout AI _ _ _ _ _ AH) as (Y1 & Y2 & Y3 &
      Y4 & _). unfold ALO in *.
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      - left. left. lia.
      - left. right; left. exists (0x5d49e8, 0x5d49f0). split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear; tauto|
        cbn; lia]. }
    assert (BA1 : ABASE' stdout_init m1).
    { eapply (ABASE_munch usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary); [exact BA| exact WOKW|
      exact MUc| exact WMc| exact MI1| exact ST1| |].
      - destruct SE as (flags & mode & ee & wend & tail & Hc & HRR). exists flags, mode, ee, wend, tail. split; [| exact
        HRR].
        first [ exact Hc | eapply rw_cells_magree; [eapply magree_of_munch; [exact MUc| exact WMc]| exact Hc|]; intros
          a' Ha'; cbn in Ha' |- *; lia ].
      - eexists. rewrite errno_addr_ATP. exact ERR1. }
    assert (ARG1m : AARGV' m1).
    { eapply (AARGV_munch usp USP16 USPLO USPHI argv P0 P1 slack0 slack1 RA0 RA1 (usp + -128)); [lia| exact WOKW| exact
      MUc| exact WMc| exact ARG]. }
    clear MUc WMc WOKW.
    pose proof BA1 as (ST1' & _ & FR1 & AS1 & SE1 & GU1 & TR1 & HI1 & ROD1 & RCS1 & RCB1 & RSG1 & _ & SOF1). unfold
      AMFRAME in FR1.
    apply implMA_from_evtF.
    destruct r as [e|fd]; cbn [open_ret open_errno] in *.
    -
      pose proof (drv_got_of_aheap AI _ _ _ _ _ AH1) as (GSE & PSE & _). unfold AGOT_STDERRP, ASTDERRP in GSE, PSE.
      replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity).
      zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear; intros K0; rewrite ?unsigned_lit in K0 by lia;
        lia). clear K0.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
      cbn [io_diag ioA io_S].
      eapply afprintf_exit with (LB := []) (d := DCannotOpen arg1);
        lazymatch goal with
        | |- adiag_args _ _ _ _ _ _ _ => idtac
        | |- forall ms'', aat_exit _ _ _ ms'' -> _ => intros ms'' AE; apply implMA_ret; apply evtF_done; exact AE
        | |- _ => eassumption
        end.
      destruct ARG1m as (_ & _ & A1f'). destruct (A1f' ltac:(lia)) as [_ A1']. destruct A1' as (Y1 & Y2 & Y3 & Y4 & Y5 &
        Y6 & Y7 & Y8).
      cbn [adiag_args]. split; [reflexivity|]. exists slack1, RA1.
      rewrite ?unsigned_lit by lia. unfold GLOBALS_TOP, FmtFp.INT_MAX.
      repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
    -
      zstep. if_cases K0; zify_cond K0; try (exfalso; rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
      zstep. zstep. zstep. zstep. apply evtF_done.
      eapply implMA_bind.
      { eapply (dmalloc_M AI DMALLOC L RNG) with (lo := LO); try reflexivity; rewrite ?(unsigned_lit (usp + -128)) by
        lia;
          first [ exact AH1 | exact MI1 | exact ST1' | exact BOT | exact UM_e48 | exact UM0 | exact RGtop | exact RK |
            match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _ Hr); lia end | unfold
            AMALLOC_STACK; lia | unfold AREQMAX; lia | idtac ].
        all: rewrite ?unsigned_lit by lia; unfold AMALLOC_PC; lia. }
      cbv beta. intros r s1 RNG1 ms1 [SOE PO].
      destruct PO as (LE1 & v0 & v1 & v2 & ra0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & -> & MI2 &
        ST2 & HPR & HSP & RR).
      rewrite ?(unsigned_lit (usp + -128)) in ST2, HPR, HSP by lia.
      fix_ret. cbn [aps_m aset_m fst snd] in RR.
      destruct r as [buf|]; [| destruct RR].
      destruct RR as (A & junk & -> & BR & HEAP2 & BLK & RGN & RGNS & HEXP).
      specialize (HEXP (is_primary_big 65536 ltac:(lia))).
      assert (RG1' : RNGS' RNG1) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE1| exact RG]).
      assert (BA2 : ABASE' stdout_init m2).
      { eapply (ABASE_after_dpost AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK RSTK_rlo USP16 USPLO USPHI DRV_CI canary);
          [exact HPR| exact HSP| exact HEAP2| exact MI2| exact ST2| exact BA1]. }
      assert (ARG2 : AARGV' m2) by (eapply (AARGV_after_dpost AI usp USP16 USPLO USPHI); [exact HPR| exact HSP| exact
        ARG1m]).
      assert (SJ2 : STAGE m2 sj).
      { eapply (dpost_stage AI usp DRV_CI); [exact HPR| exact HSP|]. unfold STAGE, ASTAGE. exact SJ. }
      pose proof BR as (BR1 & BR2 & BR3 & BR4). pose proof (ablk_lin _ _ BR1) as (BL1 & BL2 & BL3 & BL4). unfold AIMG_HI
        in BL1.
      apply implMA_from_evtF.
      zstep. if_cases K1; zify_cond K1; try (exfalso; rewrite ?unsigned_lit in K1 by lia; lia). clear K1.
      zstep. zstep. zstep. zstep. apply evtF_done.
      eapply (implMA_bind RNG1 _ _ s1 (POSTLOOP' fd)).
      { eapply rd_loop; lazymatch goal with |- RDINV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        idtac | |- _ => first [eassumption | lia] end.
        unfold RDINV. cbn [rd_content rd_cap rd_buf zlength length Z.of_nat].
        do 17 eexists. exists bvmap_empty, fc, m2, A, [], junk, sj, 0x80064.
        split; [reflexivity|]. split; [right; split; reflexivity|]. split; [reflexivity|].
        split; [| split; [exact SJ2| split; [exact BA2| split; [exact ARG2| split; [exact RG1'| exact FRM]]]]].
        split; [exact HEAP2|]. split; [rewrite (aps_so_of_rest _ _ SOE); exact SOI|]. split; [eapply aps_ok_rest; [exact
          SOE| exact RK]|]. split; [exact HEXP|]. cbn [length Z.of_nat Z.sub].
        split; [replace (Z.to_nat (65536 - 0)) with (Z.to_nat 65536) by reflexivity; apply (proj2 (rw_cells_app _ _ _
          [CB 0%nat []] _)); split; [| cbn [cells_size csize Nat.add]; rewrite Z.add_0_r; exact BLK] |].
        - apply rw_cells_CB0. lia.
        - unfold MAX_INPUT. split; [split; [lia| exists 16; split; [lia| reflexivity]]|]. split; [lia|]. split; [exact
          BR|]. split; [exact RGN| exact RGNS]. }
      cbv beta. intros res s2 RNG2 ms2 PO.
      destruct res as [|b c]; cbn [POSTLOOP] in PO.
      { apply implMA_ret. apply evtF_done. exact PO. }
      clear dependent m2.
      destruct PO as (x1 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & x23 & Fv2 & fc2 &
        m3 & A3 & cap3 & DATA3 & junk3
                      & -> & HC3 & BU3 & BA3 & ARG3 & RG3 & FRM3).
      pose proof BA3 as (ST3 & MI3 & FR3 & AS3 & SE3 & GU3 & TR3 & HI3 & ROD3 & RCS3 & RCB3 & RSG3 & [errv3 ERR3] &
        SOF3). unfold AMFRAME in FR3. rewrite errno_addr_ATP in ERR3.
      pose proof RG3 as (RGstk3 & RGtop3 & RGimg3 & _).
      pose proof BU3 as (P3 & SO3 & RK3 & HA3 & BLK3 & CAP3 & LEN3 & BRR3 & RGA3 & RGAS3).
      pose proof BRR3 as (BQ1 & BQ2 & BQ3 & BQ4). pose proof (ablk_lin _ _ BQ1) as (BM1 & BM2 & BM3 & BM4). unfold
        AIMG_HI in BM1.
      apply implMA_from_evtF. zstep. zstep. apply evtF_done.
      eapply implMA_bind.
      { eapply implMA_msys.
        eapply (close_spec RNG2) with (lo := LO) (errv := errv3); try reflexivity; rewrite ?errno_addr_ATP; unfold ATP;
          rewrite ?unsigned_lit by lia;
          first [ exact ST3 | exact ERR3 | exact MI3 | eapply rng_sub'; [exact RGstk3| lia] | eapply rng_sub'; [exact
            RGimg3| lia] | lia ]. }
      cbv beta. intros r3 s3 RNG3' ms3 [-> [-> PO]].
      destruct PO as (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m4 & -> & MUc & WMc & MI4 &
        ST4 & ERR4).
      unfold ATP in MUc, ERR4. rewrite ?unsigned_lit in MUc by lia. rewrite ?(unsigned_lit (usp + -128)) in ST4 by lia.
        change (6113936 + -164) with 6113772 in MUc, ERR4.
      transport_after_call bsegs m3 m4 MUc WMc.
      fix_ret.
      assert (WOKW : Forall (WOK usp) [(usp + -128 - 32, usp + -128); (6113772, 6113772 + 4)]).
      { unfold WOK, WOKb, ALO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
      assert (P4 : AHEAP AI L RNG2 (aps_m s2) [HB b A3 cap3] m4).
      { eapply (AI_frame AI); [exact P3| exact MUc| exact WMc|]. pose proof (AI_layout AI _ _ _ _ _ P3) as (Y1 & Y2 & Y3
        & Y4 & _). unfold ALO in *.
        constructor; [| constructor; [| constructor]]; cbn [fst snd].
        - left. left. lia.
        - left. right; left. exists (0x5d49e8, 0x5d49f0). split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear;
          tauto| cbn; lia]. }
      assert (BA4 : ABASE' stdout_init m4).
      { eapply (ABASE_munch usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary); [exact BA3| exact WOKW|
        exact MUc| exact WMc| exact MI4| exact ST4| |].
        - destruct SE3 as (flags & mode & ee & wend & tail & Hc & HRR). exists flags, mode, ee, wend, tail. split; [|
          exact HRR].
          first [ exact Hc | eapply rw_cells_magree; [eapply magree_of_munch; [exact MUc| exact WMc]| exact Hc|]; intros
            a' Ha'; cbn in Ha' |- *; lia ].
        - eexists. rewrite errno_addr_ATP. exact ERR4. }
      assert (ARG4 : AARGV' m4) by (eapply (AARGV_munch usp USP16 USPLO USPHI argv P0 P1 slack0 slack1 RA0 RA1 (usp +
        -128)); [lia| exact WOKW| exact MUc| exact WMc| exact ARG3]).
      assert (BLK4 : rw_cells bsegs m4 A3 [CB (length DATA3) DATA3; CB (Z.to_nat (cap3 - Z.of_nat (length DATA3)))
        junk3]).
      { first [ exact BLK3 | eapply rw_cells_magree; [eapply magree_of_munch; [exact MUc| exact WMc]| exact BLK3|];
        intros a' Ha'; cbn in Ha' |- *; lia ]. }
      apply implMA_ret. apply evtF_done. cbn [POSTB]. unfold RDONE.
      do 17 eexists. exists Fv2, fc2, m4, A3, cap3, fd, DATA3. exists junk3.
      split; [reflexivity|]. split; [exact HC3|]. split; [| split; [exact BA4| split; [exact ARG4| split; [exact RG3|
        exact FRM3]]]].
      split; [exact P4|]. split; [exact SO3|]. split; [exact RK3|]. split; [exact HA3|]. split; [exact BLK4|]. split;
        [exact CAP3|]. split; [exact LEN3|]. split; [exact BRR3|]. split; [exact RGA3| exact RGAS3].
  Qed.
End B4.
End CANSEC1.
End AD_main_B4.
Module AD_main_C.
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit C8_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Stdio_iface MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Strnlen_iface.
Import BothWalks.C8_9.I_printf_formats C8_2.I_read C8_2.I_memcpy.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface C8_3.AD_kit C8_3.AD_ctx C8_10.AD_diag C8_10.AD_main_A C8_10.AD_main_B1
  C8_10.AD_main_B2 C8_10.AD_main_B3 C8_10.AD_main_B4.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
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
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation wz := (Z_to_bv 64).
Notation gpv := (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p520).
Notation tpv := (Z_to_bv 64 ATP).
Section CANSEC1.
Context {rc : runConstT}.
Lemma byte_range : forall b : byte, 0 <= bv_unsigned b < 256.
Proof using . ltac2:(PinC.pin_clear []). intros b. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R.
  cbn in R. lia. Qed.
Definition sx8 (c : Z) : Z := if c <? 128 then c else c - 256.
Lemma signed_byte : forall b : byte, bv_signed b = sx8 (bv_unsigned b).
Proof using . ltac2:(PinC.pin_clear []).
  intros b. pose proof (byte_range b) as R. unfold bv_signed, sx8. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn -[bv_unsigned Z.modulo Z.add Z.sub Z.ltb Z.mul]. change (2 ^ 8 / 2) with 128. change (2 ^ 8) with 256.
  destruct (Z.ltb_spec (bv_unsigned b) 128).
  - rewrite Z.mod_small; lia.
  - replace (bv_unsigned b + 128) with ((bv_unsigned b - 128) + 1 * 256) by lia. rewrite Z_mod_plus_full. rewrite Z.mod_small; lia.
Qed.
Lemma list6 : forall (l : list byte), (6 <= length l)%nat -> exists d0 d1 d2 d3 d4 d5 r, l = d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: r.
Proof using . ltac2:(PinC.pin_clear []).
  intros l H. destruct l as [|d0 [|d1 [|d2 [|d3 [|d4 [|d5 r]]]]]]; cbn in H; try lia. do 7 eexists. reflexivity.
Qed.
Lemma skipn4 : forall (l : list byte) n, (n + 4 <= length l)%nat -> exists q0 q1 q2 q3 r, skipn n l = q0 :: q1 :: q2 :: q3 :: r.
Proof using . ltac2:(PinC.pin_clear [@L]).
  intros l n H. pose proof (length_skipn n l) as L.
  destruct (skipn n l) as [|q0 [|q1 [|q2 [|q3 r]]]]; cbn in L; try lia. do 5 eexists. reflexivity.
Qed.
Lemma land15_mod : forall x, Z.land x 32767 = x mod 32768.
Proof using . ltac2:(PinC.pin_clear []). intros. change 32767 with (Z.ones 15). rewrite Z.land_ones by lia. reflexivity.
  Qed.
Lemma land_shiftl_small : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.land (Z.shiftl b k) a = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros a b k Hk Ha. rewrite Z.shiftl_mul_pow2 by lia.
  replace a with (Z.land a (Z.ones k)) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite (Z.land_comm a), Z.land_assoc, Z.land_ones by lia. rewrite Z_mod_mult. apply Z.land_0_l.
Qed.
Lemma lor_shiftl_add : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.lor (Z.shiftl b k) a = a + b * 2^k.
Proof using . ltac2:(PinC.pin_clear []).
  intros a b k Hk Ha. rewrite <- Z.lxor_lor by (apply land_shiftl_small; lia).
  rewrite <- Z.add_nocarry_lxor by (apply land_shiftl_small; lia). rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.
Lemma lor_mul_add : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.lor (b * 2^k) a = a + b * 2^k.
Proof using . ltac2:(PinC.pin_clear []). intros a b k Hk Ha. rewrite <- Z.shiftl_mul_pow2 by lia. rewrite lor_shiftl_add
  by lia. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.
Lemma le16_cons : forall d0 d1 (r : list byte), le16 (map bv_unsigned (d0 :: d1 :: r)) = bv_unsigned d0 + bv_unsigned d1 * 256.
Proof using . ltac2:(PinC.pin_clear []). intros. reflexivity. Qed.
Lemma le32_cons : forall q0 q1 q2 q3 (r : list byte),
  le32 (map bv_unsigned (q0 :: q1 :: q2 :: q3 :: r)) = bv_unsigned q0 + bv_unsigned q1 * 256 + bv_unsigned q2 * 65536 + bv_unsigned q3 * 16777216.
Proof using . ltac2:(PinC.pin_clear []). intros. reflexivity. Qed.
Lemma znth2_cons : forall d0 d1 d2 (r : list byte), znth (map bv_unsigned (d0 :: d1 :: d2 :: r)) 2 = bv_unsigned d2.
Proof using . ltac2:(PinC.pin_clear []). intros. reflexivity. Qed.
Lemma testbit15 : forall c0 c1, 0 <= c0 < 256 -> 0 <= c1 < 256 -> Z.testbit (c0 + c1 * 256) 15 = (128 <=? c1).
Proof using . ltac2:(PinC.pin_clear []).
  intros c0 c1 H0 H1. rewrite Z.testbit_eqb by lia. change (2 ^ 15) with 32768.
  replace ((c0 + c1 * 256) / 32768) with (c1 / 128) by (Z.div_mod_to_equations; nia).
  destruct (Z.leb_spec 128 c1).
  - replace (c1 / 128) with 1 by (Z.div_mod_to_equations; nia). reflexivity.
  - replace (c1 / 128) with 0 by (Z.div_mod_to_equations; nia). reflexivity.
Qed.
Lemma cfg15_Z : forall u0 u1, 0 <= u0 < 256 -> 0 <= u1 < 256 ->
  Z.lor (Z.shiftr (Z.land (Z.shiftl ((sx8 u1) mod 2^64) 57) 18446744073709551615) 49) u0 = Z.land (u0 + u1 * 256) 32767.
Proof using . ltac2:(PinC.pin_clear []).
  intros u0 u1 H0 H1.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  rewrite land15_mod.
  assert (E : (sx8 u1 mod 2 ^ 64 * 2 ^ 57) mod 2 ^ 64 / 2 ^ 49 = (u1 mod 128) * 2^8).
  { unfold sx8. destruct (Z.ltb_spec u1 128).
    - rewrite (Z.mod_small u1) by lia. rewrite (Z.mod_small u1) by lia.
      rewrite Z.mod_small by (split; [lia|]; change (2^64) with (2^7 * 2^57); apply Z.mul_lt_mono_pos_r; lia).
      change (2^57) with (2^49 * 2^8). rewrite Z.mul_assoc, (Z.mul_comm u1), <- Z.mul_assoc. rewrite Z.mul_comm.
      rewrite Z.div_mul by lia. lia.
    - replace ((u1 - 256) mod 2^64) with (2^64 - 256 + u1) by (Z.div_mod_to_equations; nia).
      replace ((2 ^ 64 - 256 + u1) * 2 ^ 57) with ((u1 - 128) * 2^57 + (2^57 - 1) * 2^64) by lia.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
      replace (u1 mod 128) with (u1 - 128) by (Z.div_mod_to_equations; lia).
      change (2^57) with (2^8 * 2^49). rewrite Z.mul_assoc. rewrite Z.div_mul by lia. reflexivity. }
  rewrite E. rewrite lor_mul_add by lia. Z.div_mod_to_equations. lia.
Qed.
Section C.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Notation argc := (Z.of_nat (length argv)).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  Variable J8 : list byte.
  Notation ABASE' := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK canary).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AARGV' := (AARGV usp argv P0 P1 slack0 slack1 RA0 RA1).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  Hypothesis UM_e48 : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_p54] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_pa8] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_pcc] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_p1fc] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; Symbols.AsanUbsan.s_target_run_p64] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; Symbols.AsanUbsan.s_target_run_pf8] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).
  Notation ioS := (ioA AAllocAsan).
  Notation BUF' := (BUF AI L).
  Notation RDONE' := (RDONE AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  Hypothesis ARGC2 : argc = 2.
  Definition RQEXIT (code : Z) (s : APS) (RNG : footprint) (ms : machine_state) : Prop := aat_exit code s RNG ms.
  Definition main_tail (buf : AsanCtrl.aptr) (cw cfg : Z) (payload : list Z) : @Monad.M APS Z :=
    status <- runA AAllocAsan cfg payload ;;
    status' <- (if Z.testbit cw 15 then
                  n <- alloc_countA AAllocAsan ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
                else mret status) ;;
    afree_M buf ;;;
    mret status'.
  Definition main_rest (buf : AsanCtrl.aptr) (content : list Z) : @Monad.M APS Z :=
    let len := zlength content in
    if len <? HDR_MIN then io_diag ioS DShortHdr ;;; afree_M buf ;;; mret 2
    else
      let cfg_word := le16 content in
      let config_len := Z.land cfg_word 0x7fff in
      if len <? HDR_MIN + config_len then io_diag ioS DCfgOverrun ;;; afree_M buf ;;; mret 2
      else
        let bitmap := le32 (skipn (Z.to_nat (2 + config_len)) content) in
        let payload := skipn (Z.to_nat (6 + config_len)) content in
        let cfg := if 0 <? config_len then znth content 2 else 0 in
        alloc_initA AAllocAsan bitmap ;;; main_tail buf cfg_word cfg payload.
  Lemma main_model_eq :
    main_model ioS amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runA AAllocAsan) (alloc_countA AAllocAsan) (argv_Z argv)
    = (ra <- read_all ioS amalloc_M afree_M ASTAGE arg1 ;;
       match ra with RdExit => mret 2 | RdDone buf content => main_rest buf content end).
  Proof using argv ARGC2. ltac2:(PinC.pin_clear [@argv; @ARGC2]). unfold main_model, argv_Z. rewrite length_map. rewrite
    ARGC2. cbn [Z.eqb Pos.eqb negb]. fold (argv_Z argv). rewrite (nth_argv_Z argv 1). reflexivity. Qed.
  Definition HDR (A cap : Z) (DATA : list byte) (cw Lc cfg sc : Z) : Prop :=
    6 + Lc <= Z.of_nat (length DATA) /\ Z.of_nat (length DATA) <= cap /\ cap <= MAX_INPUT /\ ablock_range A cap
    /\ 0 <= cw < 65536 /\ Lc = Z.land cw 32767 /\ 0 <= Lc < 32768 /\ Lc <= cw /\ cw = le16 (map bv_unsigned DATA)
    /\ cfg = (if 0 <? Lc then znth (map bv_unsigned DATA) 2 else 0) /\ 0 <= cfg < 256
    /\ -128 <= sc < 128 /\ (Z.testbit cw 15 = (sc <? 0)).
  Notation GST8 pc x1 t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).
  Definition RUN0 (bufp : AsanCtrl.aptr) (A cap : Z) (DATA : list byte) (cw Lc cfg sc : Z) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x23 : word) (F : bvmap 5 word) (fc : bv 32) (mm : amem) (junk : list byte),
      ms = GST8 0x8015c x1 t0 t1 t2 (Z_to_bv 64 (A + 2)) (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 Lc) (Z_to_bv 64 (A + 6 + Lc)) (Z_to_bv 64 (Z.of_nat (length DATA) - 6 - Lc)) (Z_to_bv 64 sc) (Z_to_bv 64 ASTAGE) x23 t3 t4 t5 t6 F fc mm
      /\ HDR A cap DATA cw Lc cfg sc
      /\ BUF' mm s RNG bufp A cap DATA junk
      /\ ABASE' stdout_init mm /\ AARGV' mm /\ RNGS' RNG /\ frm0 fc.
  Lemma diagC_exit : forall (d : diag_msg) (msg : list Z) (PA : Z) (s : APS) RNG (bufp : AsanCtrl.aptr) (A cap : Z) (DATA junk : list byte)
      x1 t0 t1 t2 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : amem),
    s_diag (St:=APS) d = stderr_fwrite msg -> ro_bytes_b bsegs PA (zb msg) = true -> zlength msg = 31 -> Forall (fun c => 0 <= c < 256) msg ->
    0x10000 + 64 <= PA -> PA + 31 + 64 <= 0x20cc0 ->
    BUF' mm s RNG bufp A cap DATA junk -> ABASE' stdout_init mm -> RNGS' RNG ->
    implMA RNG (s_diag d ;;; afree_M bufp ;;; mret 2) s RQEXIT
      (GST8 0x801ec x1 t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 A) (Z_to_bv 64 PA) (Z_to_bv 64 31) (Z_to_bv 64 1) (Z_to_bv 64 RSTDERR) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_rlo USP16 USPLO
    USPHI DRV_CI HT BOT DFREE ASHENV argv P0 P1 slack0 slack1 RA0 RA1 J8 UF_ff0 UF0. ltac2:(PinC.pin_clear [@rc; @AI;
    @rng_fs; @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L;
    @RSTK_rlo; @USP16; @USPLO; @USPHI; @DRV_CI; @HT; @BOT; @DFREE; @ASHENV; @argv; @P0; @P1; @slack0; @slack1; @RA0;
    @RA1; @J8; @UF_ff0; @UF0; @geoA']).
    intros until mm. intros ED RO ML MRNG LOA HIA BU BA RG.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    destruct BU as (P0h & SO0 & RK & HA & BLK & [CAPR CAPK] & LENR & BR & RGA & RGAS). pose proof BR as (BR1 & BR2 & BR3
      & BR4).
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF). unfold AMFRAME
      in FR.
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    destruct (drv_got_of_aheap AI _ _ _ _ _ P0h) as (_ & _ & _ & GSSP).
    rewrite ED.
    apply implMA_from_evtF. zstep. apply evtF_done.
    eapply implMA_bind.
    { apply implMA_of_implAM.
      eapply (afwrite_diag_proof RNG) with (lo := LO) (s := msg) (A := PA); rewrite ?unsigned_lit by lia;
        first [ exact SE | reflexivity | exact ST | exact MI | exact ROD | exact RGimg | exact RRF | exact MRNG
              | split; [exact GSSP| exact GU] | exact (ASHENV _ _ _ _ _ P0h) | idtac ].
      all: first [ apply fmt_bytes_at; [exact MI| exact RO| lia| rewrite ML; lia]
                 | rewrite ML; lia
                 | rewrite ML; reflexivity
                 | lia
                 | unfold AFWRITE_DEPTH; lia | unfold KHIGH; lia
                 | eapply rng_sub'; [exact RGstk| lia] ]. }
    cbv beta. intros [] st' RNG' ms' [-> PO].
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1
      & ST1 & SEW & SSP1 & ->).
    rewrite ?unsigned_lit in MU1, ST1 by lia. fix_ret.
    assert (HW1 : Forall (WOK usp) [(LO, usp + -128); (RSTDERR, RSTDERR + 232)]) by (constructor; [left; cbn; lia|
      constructor; [right; right; left; cbn; split; reflexivity| constructor]]).
    assert (HP1 : AHEAP AI L RNG (aps_m s) [HB bufp A cap] m1).
    { eapply (AI_frame AI); [exact P0h| exact MU1| exact WM1|]. pose proof (AI_layout AI _ _ _ _ _ P0h) as (Y1 & Y2 & Y3
      & Y4 & _). unfold ALO in *.
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      - left. left. lia.
      - left. right; left. exists (RSTDERR, RSTDERR + 232)%Z. split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear;
        tauto| cbn; lia]. }
    assert (BA1 : ABASE' stdout_init m1).
    { eapply (ABASE_munch usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary); [exact BA| exact HW1| exact
      MU1| exact WM1| exact MI1| exact ST1| exact SEW|].
      exists errv. eapply rw_cells_magree; [eapply magree_of_munch; [exact MU1| exact WM1]| exact ERR|]. intros a' Ha'.
        rewrite ?errno_addr_ATP in Ha'. cbn in Ha' |- *. lia. }
    pose proof BA1 as (ST1' & _ & FR1 & AS1 & SE1 & GU1 & TR1 & HI1 & ROD1 & RCS1 & RCB1 & RSG1 & [errv1 ERR1] & SOF1).
      unfold AMFRAME in FR1.
    clear MU1 WM1.
    apply implMA_from_evtF. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (dfree_M AI DFREE L RNG) with (lo := LO) (p := bufp) (A := A) (n := cap); try reflexivity; rewrite
      ?(unsigned_lit (usp + -128)) by lia;
        first [ exact HP1 | left; reflexivity | exact MI1 | exact ST1 | exact BOT | exact UF_ff0 | exact UF0 | exact
          RGtop | match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _ Hr); lia end | match goal
          with H : aps_ok _ _ |- aps_ok _ _ => exact H end | unfold AFREE_STACK; lia | idtac ].
      all: rewrite ?unsigned_lit by lia; unfold AFREE_PC; lia. }
    cbv beta. intros [] s2 RNG2 ms3 [SOE3 PO].
    destruct PO as (LE2 & w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 &
      ST3 & HPR3 & HSP3 & HEAP3).
    rewrite ?(unsigned_lit (usp + -128)) in ST3, HPR3, HSP3 by lia.
    fix_ret. cbn [aps_m aset_m fst snd] in HEAP3.
    pose proof (AI_hb_ids AI _ _ _ _ _ HP1) as ND.
    rewrite (lb_remove_headA bufp A cap [] ND) in HPR3, HEAP3.
    assert (BA3 : ABASE' stdout_init m3).
    { eapply (ABASE_after_dpost AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK RSTK_rlo USP16 USPLO USPHI DRV_CI canary);
        [exact HPR3| exact HSP3| exact HEAP3| exact MI3| exact ST3| exact BA1]. }
    pose proof BA3 as (_ & _ & FR3 & AS3 & SE3 & GU3 & TR3 & _).
    assert (RG2' : RNGS' RNG2) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE2| exact RG]).
    pose proof RG2' as (RGstk2 & _ & RGimg2 & RGimsh2 & _ & _ & _ & _ & RG02 & _).
    apply implMA_ret. unfold RQEXIT.
    eapply (amain_return AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 USP16 USPLO USPHI canary);
      first [exact FR3 | exact ST3 | exact AS3 | exact (atx_exit_of_cells1 _ (atx_cells1w_1 _ (proj1 (proj2 (proj2
        TR3))))) | exact HEAP3 | exact MI3 | exact HT | exact RGimg2 | exact RGimsh2 | exact RG02 | exact GU3 | idtac].
    - rewrite (aps_so_of_rest _ _ SOE3). cbn [aps_so aset_m]. rewrite SO0. destruct BA3 as (_ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & SOF3). exact SOF3.
    - apply stderr_wfile0_file. exact SE3.
    - eapply rng_sub'; [exact RGstk2| lia].
  Qed.
  Lemma phaseC : forall bufp content s RNG ms,
    RDONE' bufp content s RNG ms ->
    (forall DATA A cap cw Lc cfg sc s1 RNG1 ms1, content = map bv_unsigned DATA -> RUN0 bufp A cap DATA cw Lc cfg sc s1 RNG1 ms1 ->
       implMA RNG1 (main_tail bufp cw cfg (skipn (Z.to_nat (6 + Lc)) content)) s1 RQEXIT ms1) ->
    implMA RNG (main_rest bufp content) s RQEXIT ms.
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_rlo USP16 USPLO
    USPHI DRV_CI HT BOT DFREE ASHENV argv P0 P1 slack0 slack1 RA0 RA1 J8 UF_ff0 UF0. ltac2:(PinC.pin_clear [@rc; @AI;
    @rng_fs; @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L;
    @RSTK_rlo; @USP16; @USPLO; @USPHI; @DRV_CI; @HT; @BOT; @DFREE; @ASHENV; @argv; @P0; @P1; @slack0; @slack1; @RA0;
    @RA1; @J8; @UF_ff0; @UF0; @geoA']).
    intros bufp content s RNG ms RD K.
    destruct RD as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & x23 & F & fc & mm & A & cap & fd & DATA & junk
                    & -> & HC & BU & BA & ARG & RG & FRM).
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF). unfold AMFRAME in FR.
    pose proof BU as (P0h & SO0 & RK & HA & BLK & [CAPR CAPK] & LENR & BR & RGA & RGAS). unfold MAX_INPUT in CAPR.
    pose proof BR as (BR1 & BR2 & BR3 & BR4).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    assert (LENZ : zlength content = Z.of_nat (length DATA)) by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
    pose proof BLK as BLKB. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB. destruct BLKB as [BLKB _].
    apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
    destruct (drv_got_of_aheap AI _ _ _ _ _ P0h) as (GSE & PSE & _ & GSSP). unfold AGOT_STDERRP, ASTDERRP in GSE, PSE.
    unfold main_rest. rewrite LENZ. unfold HDR_MIN.
    remember (length DATA) as nD eqn:HnD.
    apply implMA_from_evtF. zstep. zstep. if_cases K0; zify_cond K0.
    {
      replace (Z.of_nat nD <? 6) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
      cbn [io_diag ioA io_S].
      eapply (diagC_exit DShortHdr s_short AS_SHORT); [reflexivity| apply s_short_ro| reflexivity| unfold s_short; apply Forall_app; split; [apply str_range| constructor; [lia| constructor]]
        | unfold AS_SHORT; lia| unfold AS_SHORT; lia| exact BU| exact BA| exact RG]. }
    replace (Z.of_nat nD <? 6) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    destruct (list6 DATA ltac:(lia)) as (d0 & d1 & d2 & d3 & d4 & d5 & rest & ED). subst DATA. subst content.
    pose proof (byte_range d0) as Rd0. pose proof (byte_range d1) as Rd1. pose proof (byte_range d2) as Rd2.
    rewrite le16_cons.
    remember (bv_unsigned d0 + bv_unsigned d1 * 256) as cw eqn:Ecw.
    assert (RL : 0 <= Z.land cw 32767 <= cw) by (rewrite land15_mod; Z.div_mod_to_equations; lia).
    pose proof (u8ro_read bsegs mm _ _ 1 d1 (wa (A + 1)) BLKB eq_refl ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    pose proof (u8ro_read bsegs mm _ _ 0 d0 (wa (A + 0)) BLKB eq_refl ltac:(lia) eq_refl) as R0.
    zstep. clear R0. cbv beta.
    zstep. zstep. zstep.
    replace (bv_unsigned (sxb d1)) with ((sx8 (bv_unsigned d1)) mod 2^64) by (unfold sxb; rewrite Z_to_bv_unsigned, signed_byte; reflexivity).
    rewrite (cfg15_Z _ _ Rd0 Rd1). rewrite <- Ecw.
    remember (Z.land cw 32767) as Lc eqn:EL.
    zstep. zstep. if_cases K1; zify_cond K1.
    {
      replace (Z.of_nat nD <? 6 + Lc) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
      cbn [io_diag ioA io_S].
      eapply (diagC_exit DCfgOverrun s_over AS_OVER); [reflexivity| apply s_over_ro| reflexivity| unfold s_over; apply Forall_app; split; [apply str_range| constructor; [lia| constructor]]
        | unfold AS_OVER; lia| unfold AS_OVER; lia| first [exact BU | rewrite <- HnD; exact BU | rewrite HnD in BU; exact BU]| exact BA| exact RG]. }
    replace (Z.of_nat nD <? 6 + Lc) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    zstep. zstep.
    destruct (skipn4 (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) (Z.to_nat (2 + Lc)) ltac:(cbn [length] in *; lia)) as (q0 & q1 & q2 & q3 & rest' & EQ4).
    pose proof (byte_range q0) as Rq0. pose proof (byte_range q1) as Rq1. pose proof (byte_range q2) as Rq2. pose proof (byte_range q3) as Rq3.
    assert (QB : bytes_at bsegs mm (A + 2 + Lc) (q0 :: q1 :: q2 :: q3 :: rest')).
    { rewrite <- EQ4. rewrite <- (firstn_skipn (Z.to_nat (2 + Lc)) (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) in BLKB.
      apply bytes_at_app in BLKB. destruct BLKB as [_ X]. rewrite length_firstn in X.
      replace (A + Z.of_nat (Nat.min (Z.to_nat (2 + Lc)) (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)))) with (A + 2 + Lc) in X by (cbn [length] in *; lia). exact X. }
    rewrite skipn_map, EQ4, le32_cons.
    remember (bv_unsigned q0 + bv_unsigned q1 * 256 + bv_unsigned q2 * 65536 + bv_unsigned q3 * 16777216) as BM eqn:EBM.
    assert (SH1 : 0 <= Z.shiftl (bv_unsigned q1) 8 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    assert (SH2 : 0 <= Z.shiftl (bv_unsigned q2) 16 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    assert (SH3 : 0 <= Z.shiftl (bv_unsigned q3) 24 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    pose proof (u8ro_read bsegs mm _ _ 1 q1 (wa (A + 2 + Lc + 1)) QB eq_refl ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    pose proof (u8ro_read bsegs mm _ _ 0 q0 (wa (A + 2 + Lc)) QB eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as R0.
    zstep. clear R0. cbv beta.
    pose proof (u8ro_read bsegs mm _ _ 2 q2 (wa (A + 2 + Lc + 2)) QB eq_refl ltac:(lia) eq_refl) as R2.
    zstep. clear R2. cbv beta.
    pose proof (u8ro_read bsegs mm _ _ 3 q3 (wa (A + 2 + Lc + 3)) QB eq_refl ltac:(lia) eq_refl) as R3.
    zstep. clear R3. cbv beta.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. apply evtF_done.
    eapply implMA_bind. { apply atarget_alloc_init_spec. }
    cbv beta. intros [] s' RNG' ms' (-> & -> & ->).
    fix_ret.
    replace (Z_to_bv 64 (A + 2 + Lc + 4)) with (Z_to_bv 64 (A + 6 + Lc)) by (f_equal; lia).
    replace (Z_to_bv 64 (Z.of_nat nD + - Lc + -6)) with (Z_to_bv 64 (Z.of_nat (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) - 6 - Lc)) by (f_equal; lia).
    replace (Z_to_bv 64 (Z.of_nat nD - Lc + -6)) with (Z_to_bv 64 (Z.of_nat (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) - 6 - Lc)) by (f_equal; lia).
    replace (sxb d1) with (Z_to_bv 64 (sx8 (bv_unsigned d1))) by (unfold sxb; rewrite signed_byte; reflexivity).
    eapply (K (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) A cap cw Lc _ (sx8 (bv_unsigned d1))); [reflexivity|].
    unfold RUN0. do 21 eexists. split; [reflexivity|].
    split.
    { unfold HDR. cbn [length] in *. rewrite le16_cons, znth2_cons. unfold MAX_INPUT.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact BR|]. split; [lia|]. split; [exact EL|].
      split; [rewrite EL, land15_mod; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [exact Ecw|]. split; [reflexivity|].
      split; [destruct (0 <? Lc); lia|].
      split; [unfold sx8; destruct (Z.ltb_spec (bv_unsigned d1) 128); lia|].
      rewrite Ecw, (testbit15 _ _ Rd0 Rd1). unfold sx8.
      destruct (Z.ltb_spec (bv_unsigned d1) 128); [rewrite (proj2 (Z.leb_gt _ _)) by lia; symmetry; apply Z.ltb_ge; lia | rewrite (proj2 (Z.leb_le _ _)) by lia; symmetry; apply Z.ltb_lt; lia]. }
    split; [first [exact BU | rewrite <- HnD; exact BU | rewrite HnD in BU; exact BU]|]. split; [exact BA|]. split; [exact ARG|]. split; [exact RG| exact FRM].
  Qed.
End C.
End CANSEC1.
End AD_main_C.
Module AD_main_D.
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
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
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import RtCells.
Import C8_2.RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require F_syscalls.
Import BothStatementsAndWalkKit.AUri_kit BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Stdio_kit.
Import C8_2.Stdio_kit C8_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Stdio_iface MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import Strnlen_iface.
Import BothWalks.C8_9.I_printf_formats C8_2.I_read C8_2.I_memcpy.
Import BothOutputAndExit.ADriver_iface.
Import C8_2.AF_atexit C8_3.ADriver_iface C8_3.AD_kit C8_3.AD_ctx C8_10.AD_diag C8_10.AD_main_A C8_10.AD_main_B1
  C8_10.AD_main_B2 C8_10.AD_main_B3 C8_10.AD_main_B4 C8_10.AD_main_C.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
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
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation wz := (Z_to_bv 64).
Notation gpv := (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_rodata_p520).
Notation tpv := (Z_to_bv 64 ATP).
Section CANSEC1.
Context {rc : runConstT}.
Lemma implMA_retb : forall {X Y} RNG (a : X) (f : X -> @Monad.M APS Y) (s : APS) Q ms,
  implMA RNG (f a) s Q ms -> implMA RNG (Monad.mbind (Monad.mret a) f) s Q ms.
Proof using . ltac2:(PinC.pin_clear [@DRV_CI]). intros X Y RNG a f s Q ms H. exact H. Qed.
Section D.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Variable J8 : list byte.
  Notation AMFRAME' := (AMFRAME usp S0 S1 S2 S3 S4 S5 S6 S7 J8).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  Hypothesis UM_e48 : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_p54] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_pa8] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_pcc] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_p1fc] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; Symbols.AsanUbsan.s_target_run_p64] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; Symbols.AsanUbsan.s_target_run_pf8] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).
  Notation RUN0' := (RUN0 AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  Hypothesis HUL : HU L.
  Hypothesis TRUN : atarget_run_stmtA AI rng_fs.
  Notation GST8 pc x1 t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).
  Definition ABASE2 (mm : amem) : Prop :=
    stk bsegs mm LO (usp + -128) /\ mem_inv bsegs mm /\ AMFRAME' mm /\ ASTAT TID mm /\ stderr_wfile0 mm
    /\ rw_cells bsegs mm ssp_guard [C8 canary].
  Lemma dpost_adrv : forall LB SP m m', aheap_pres CI LB SP m m' -> astk_shadow_pres SP m m' -> adrv_pres AI LB SP m m'.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI]).
    intros LB SP m m' HP HS a Ha Hc _. exact (magree_of_dpost _ _ _ _ _ HP HS a Ha Hc).
  Qed.
  Lemma adrv_magree : forall LB SP m m', adrv_pres AI LB SP m m' ->
    magree bsegs (fun a => dcli CI LB SP a /\ ~ rin_ivs atrun_ivs a) m m'.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI; @DRV_CI]). intros LB SP m m' H a Ha [Hc Hn]. exact (H a Ha Hc Hn).
    Qed.
  Local Ltac not_ivs := unfold atrun_ivs, rin_ivs, AINIT_FLAG, AATX, AATX_N; cbn [fst snd]; lia.
  Lemma ABASE2_after_adrv : forall LB m m',
    adrv_pres AI LB (usp + -128) m m' -> stk bsegs m' LO (usp + -128) -> mem_inv bsegs m' ->
    AMFRAME' m -> ASTAT TID m -> stderr_wfile0 m -> rw_cells bsegs m ssp_guard [C8 canary] ->
    ABASE2 m'.
  Proof using rc AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 RSTK canary RSTK_rlo USP16 USPLO USPHI DRV_CI HT J8.
    ltac2:(PinC.pin_clear [@rc; @AI; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @RSTK; @canary; @RSTK_rlo;
    @USP16; @USPLO; @USPHI; @DRV_CI; @HT; @J8; @geoA']).
    intros LB m m' HPR ST' MI' FR AS SE GU.
    pose proof (adrv_magree _ _ _ _ HPR) as AG.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). pose proof RSTK_rlo as RSC. atop_facts. unfold KHIGH in G3.
    split; [exact ST'|]. split; [exact MI'|].
    split. { unfold AMFRAME in *. eapply rw_cells_magree; [exact AG| exact FR|]. intros a Ha. cbn in Ha.
             split; [apply (stack_dcli AI usp); lia| not_ivs]. }
    split. { eapply ASTAT_agree; [exact AG| | exact AS]. intros a [Ha|Ha].
             - unfold astat_app in Ha. split; [| not_ivs]. left. right; left.
               Ltac tryr2 lo hi := lazymatch goal with Hx : (lo <= _ < _) |- _ => idtac end;
                   exists (lo, hi); split; [apply DRV_CI; unfold drv_img_ranges; cbn; clear; tauto | cbn; lia].
               repeat match type of Ha with _ \/ _ => destruct Ha as [Ha|Ha] end;
                 first [ tryr2 0x5d49e8 0x5d49f0 | tryr2 Symbols.AsanUbsan.s_exit_exit_lock%Z 0x5f4d08 | tryr2
                   Symbols.AsanUbsan.s___libc%Z 0x5f4d30 
                       | tryr2 Symbols.AsanUbsan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE%Z 0x1339a1 | tryr2
                         Symbols.AsanUbsan.s___do_fini___finalized%Z 0x9e491 | tryr2 Symbols.AsanUbsan.s___dso_handle%Z
                         0x9b5d8
                       | tryr2 Symbols.AsanUbsan.s_ofl_lock%Z 0x5f55d0 | tryr2 Symbols.AsanUbsan.s___stdin_used%Z
                         0x9e158 | tryr2 0x9e068 0x9e0f8 | tryr2 Symbols.AsanUbsan.s___stdout_used%Z 0x9e068
                         | tryr2 Symbols.AsanUbsan.s___stderr_used%Z 0x9df78
                       | tryr2 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18%Z 0x9f314 | tryr2
                         Symbols.AsanUbsan.Sec.s_asan_globals%Z 0x9e448 | tryr2 Symbols.AsanUbsan.Sec.s_bss_pf70%Z
                         0x9f3b8 ].
             - unfold astat_sh in Ha. split; [| rewrite ?shad_div in Ha; unfold ASHOFF in Ha; not_ivs]. destruct Ha as
               [Ha|[Ha|[Ha|Ha]]].
               + apply (ci_drv_sh' AI usp DRV_CI LB Symbols.AsanUbsan.Sec.s_rodata_p10a40 0x20fe0); [unfold
                 drv_img_ranges; cbn; clear; tauto |
                 rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB Symbols.AsanUbsan.s_crc_table 0x228e0); [unfold drv_img_ranges; cbn;
                 clear; tauto |
                 rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB Symbols.AsanUbsan.Sec.s_rodata_p12600 0x22980); [unfold
                 drv_img_ranges; cbn; clear; tauto |
                 rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB Symbols.AsanUbsan.Sec.s_asan_globals 0x9e448); [unfold
                 drv_img_ranges; cbn; clear; tauto |
                 rewrite !shad_div; unfold ASHOFF; lia | reflexivity]. }
    split. { destruct SE as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [|
      exact HR].
             eapply rw_cells_magree; [exact AG| exact Hc|]. intros a Ha. cbn in Ha.
             split; [apply (ci_drv AI usp DRV_CI LB RSTDERR (RSTDERR + 232)); [unfold drv_img_ranges; cbn; clear; tauto|
               lia] | not_ivs]. }
    eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. unfold ssp_guard in Ha. cbn in Ha.
    split; [apply (ci_drv AI usp DRV_CI LB Symbols.AsanUbsan.s___stack_chk_guard 0x5f4ad8); [unfold drv_img_ranges; cbn;
      clear; tauto| unfold
      ssp_guard; lia] | not_ivs].
  Qed.
  Lemma free_return : forall (code : Z) (s : APS) RNG (bufp : AsanCtrl.aptr) (A cap : Z)
      x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : amem),
    0 <= code <= COUNT_MAX ->
    AHEAP AI L RNG (aps_m s) [HB bufp A cap] mm ->
    atx_cellsR mm ->
    ABASE2 mm -> stdout_file mm (aps_so s) -> RNGS' RNG -> aps_ok L s ->
    implMA RNG (afree_M bufp ;;; mret code) s RQEXIT
      (GST8 0x801f0 x1 t0 t1 t2 (Z_to_bv 64 code) (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_rlo USP16 USPLO
    USPHI DRV_CI HT BOT DFREE argv P0 P1 slack0 slack1 RA0 RA1 J8 UF_ff0 UF0. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs;
    @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L;
    @RSTK_rlo; @USP16; @USPLO; @USPHI; @DRV_CI; @HT; @BOT; @DFREE; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @J8;
    @UF_ff0; @UF0; @geoA']).
    intros until mm. intros CR HP1 ATXR B2 SOF RG RK.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH, COUNT_MAX in *.
    pose proof B2 as (ST1 & MI1 & FR1 & AS1 & SE1 & GU1).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    apply implMA_from_evtF. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (dfree_M AI DFREE L RNG) with (lo := LO) (p := bufp) (A := A) (n := cap); try reflexivity; rewrite
      ?(unsigned_lit (usp + -128)) by lia;
        first [ exact HP1 | left; reflexivity | exact MI1 | exact ST1 | exact BOT | exact UF_ff0 | exact UF0 | exact
          RGtop | match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _ Hr); lia end | exact RK |
          unfold AFREE_STACK; lia | idtac ].
      all: rewrite ?unsigned_lit by lia; unfold AFREE_PC; lia. }
    cbv beta. intros [] s2 RNG2 ms3 [SOE3 PO].
    destruct PO as (LE2 & w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 &
      ST3 & HPR3 & HSP3 & HEAP3).
    rewrite ?(unsigned_lit (usp + -128)) in ST3, HPR3, HSP3 by lia.
    fix_ret. cbn [aps_m aset_m fst snd] in HEAP3.
    pose proof (AI_hb_ids AI _ _ _ _ _ HP1) as ND.
    rewrite (lb_remove_headA bufp A cap [] ND) in HPR3, HEAP3.
    assert (ATX3 : atx_cellsR m3).
    { eapply atx_cellsR_agree; [eapply magree_of_dpost; [exact HPR3| exact HSP3]| | exact ATXR]. intros a Ha. unfold
      atx_addr, AATX, AATX_N, AAEF_INCB in Ha.
      destruct Ha as [Ha|Ha]; [apply (ci_drv AI usp DRV_CI _ Symbols.AsanUbsan.s_finished_atexit 0x5f4d00); [unfold
        drv_img_ranges; cbn; clear;
        tauto| exact Ha] | apply (ci_drv AI usp DRV_CI _ Symbols.AsanUbsan.s_target_run_initialized 0x5d4170); [unfold
          drv_img_ranges; cbn; clear; tauto|
        lia]]. }
    assert (BA3 : ABASE2 m3).
    { eapply (ABASE2_after_adrv []); [apply dpost_adrv; [exact HPR3| exact HSP3]| exact ST3| exact MI3| exact FR1| exact
      AS1| exact SE1| exact GU1]. }
    pose proof BA3 as (_ & _ & FR3 & AS3 & SE3 & GU3).
    assert (RG2' : RNGS' RNG2) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE2| exact RG]).
    pose proof RG2' as (RGstk2 & _ & RGimg2 & RGimsh2 & _ & _ & _ & _ & RG02 & _).
    apply implMA_ret. unfold RQEXIT.
    eapply (amain_return AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 USP16 USPLO USPHI canary);
      first [exact FR3 | exact ST3 | exact AS3 | exact (atx_exit_of_cellsR _ ATX3) | exact HEAP3 | exact MI3 | exact HT
        | exact RGimg2 | exact RGimsh2 | exact RG02 | exact GU3 | idtac].
    - rewrite (aps_so_of_rest _ _ SOE3). eapply stdout_file_magree; [eapply magree_of_dpost; [exact HPR3| exact HSP3]| |
      exact SOF].
      intros a [Ha|Ha].
      + apply (ci_drv AI usp DRV_CI _ RSTDOUT (RSTDOUT + 232)); [unfold drv_img_ranges; cbn; clear; tauto| exact Ha].
      + apply (ci_drv AI usp DRV_CI _ Symbols.AsanUbsan.s_ofl_lock 0x5f55d0); [unfold drv_img_ranges; cbn; clear; tauto|
        cbn in Ha
        |- *; lia].
    - apply stderr_wfile0_file. exact SE3.
    - eapply rng_sub'; [exact RGstk2| lia].
  Qed.
  Lemma phaseDE : forall bufp A cap DATA cw Lc cfg sc s RNG ms,
    RUN0' bufp A cap DATA cw Lc cfg sc s RNG ms ->
    implMA RNG (main_tail bufp cw cfg (skipn (Z.to_nat (6 + Lc)) (map bv_unsigned DATA))) s RQEXIT ms.
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi
    RSTK_rlo USP16 USPLO USPHI DRV_CI HT SPG BOT DFREE argv P0 P1 slack0 slack1 RA0 RA1 J8 UF_ff0 UM_14c UF_1a0 UM0 UF0
    HUL TRUN. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6;
    @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L; @RSTK_lo; @RSTK_hi; @RSTK_rlo; @USP16; @USPLO; @USPHI; @DRV_CI; @HT;
    @SPG; @BOT; @DFREE; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @J8; @UF_ff0; @UM_14c; @UF_1a0; @UM0; @UF0; @HUL;
    @TRUN; @geoA']).
    intros bufp A cap DATA cw Lc cfg sc s RNG ms R0.
    destruct R0 as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & x23 & F & fc & mm & junk
                    & -> & HD & BU & BA & ARG & RG & FRM).
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF). unfold AMFRAME in FR.
    pose proof BU as (P0h & SO0 & RK & HA & BLK & [CAPR CAPK] & LENR & BR & RGA & RGAS). unfold MAX_INPUT in CAPR.
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    destruct HD as (LEN6 & LENC & CAPM & _ & CW & EL & LR & LCW & ECW & ECFG & CFGR & SCR & TB). unfold MAX_INPUT in CAPM.
    pose proof BLK as BLKB. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB. destruct BLKB as [BLKB _].
    apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
    destruct (drv_got_of_aheap AI _ _ _ _ _ P0h) as (_ & _ & _ & GSSP).
    unfold main_tail. rewrite ECFG.
    apply implMA_from_evtF. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (TRUN L RNG RSTK) with (lo := LO) (p := bufp) (cap := cap) (LB := [HB bufp A cap]) (canary := canary);
        rewrite ?(unsigned_lit (usp + -128)) by lia;
        first [ exact P0h | left; reflexivity | exact TR | exact HI | exact ST | exact BOT | exact MI | exact FRM | exact RCS | exact ROD | exact RCB
              | exact HUL | exact UM_14c | exact UF_1a0 | exact UM0 | exact UF0 | exact RGtop | exact RGimg | exact RGimsh | exact RGfs
              | exact RRS | exact RRF | exact RRB | reflexivity | idtac ].
      all: try (unfold zlength; rewrite ?length_map; unfold ATARGET_RUN_STACK, AHARNESS_STACK; lia).
      all: first [ intros b [<-|[]]; do 3 eexists; reflexivity
                 | rewrite zbytes_map_unsigned'; exact BLKB
                 | apply map_unsigned_range
                 | rewrite SO0; exact SOF
                 | split; [exact GSSP| exact GU]
                 | clear -G5; Z.div_mod_to_equations; lia
                 | unfold zlength; rewrite length_map; f_equal; lia
                 | eapply rng_sub'; [exact RGstk| lia]
                 | exact RK
                 | atop_facts; lia ]. }
    cbv beta. intros r s1 RNG1 ms1 [LE1 PO].
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1
                    & -> & RR & MI1 & FRM1 & ST1 & DP & HP1 & SOF1 & SSP1 & RK1 & ATXR1).
    rewrite ?(unsigned_lit (usp + -128)) in ST1, DP by lia.
    fix_ret.
    assert (BA2 : ABASE2 m1).
    { eapply (ABASE2_after_adrv [HB bufp A cap]); [exact DP| exact ST1| exact MI1| unfold AMFRAME; exact FR| exact AS| exact SE| exact GU]. }
    assert (RG1' : RNGS' RNG1) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE1| exact RG]).
    clear DP.
    rewrite TB.
    destruct (Z.lt_ge_cases sc 0) as [SNEG|SPOS].
    -
      replace (sc <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z_to_bv 64 sc) with (Z_to_bv 64 (sc + 2^64)) by (apply Z_to_bv_eqm; rewrite <- (Z.mod_add sc 1) by lia; f_equal; lia).
      apply implMA_from_evtF. zstep. if_cases K; zify_cond K; [| exfalso; rewrite ?unsigned_lit in K by lia; lia].
      zstep. apply evtF_done.
      apply implMA_bind_assoc. eapply implMA_bind; [apply atarget_alloc_count_spec|].
      cbv beta. intros n s2 RNG2 ms2 (-> & -> & -> & ->). apply implMA_retb.
      fix_ret.
      unfold COUNT_MAX. change (if 0 <? 251 then 0 else 251) with 0.
      apply implMA_from_evtF. zstep. zstep. zstep. if_cases K2; zify_cond K2; [| exfalso; rewrite ?unsigned_lit in K2 by lia; lia].
      apply evtF_done.
      eapply free_return; [unfold COUNT_MAX; lia| exact HP1| exact ATXR1| exact BA2| exact SOF1| exact RG1'| exact RK1].
    -
      replace (sc <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      apply implMA_retb.
      apply implMA_from_evtF. zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
      zstep. zstep. apply evtF_done.
      eapply free_return; [unfold COUNT_MAX; lia| exact HP1| exact ATXR1| exact BA2| exact SOF1| exact RG1'| exact RK1].
  Qed.
End D.
End CANSEC1.
End AD_main_D.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Module PrimaryShadow0.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
Import AsanMainEntry.MainExport. From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS
  Require Import MainFactsBoth MainEntryBoth.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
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
Definition pfact_eqb (f g : pfact) : bool :=
  match f, g with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a1 n1 a2 n2, PDisj a1' n1' a2' n2' => zexp_eqb a1 a1' && Z.eqb n1 n1' && zexp_eqb a2 a2' && Z.eqb n2 n2'
  | _, _ => false
  end.
Lemma pfact_eqb_eq : forall f g, pfact_eqb f g = true -> f = g.
Proof.
  intros f g H. destruct f, g; cbn in H; try discriminate;
    repeat (apply andb_prop in H as [H ?X]);
    repeat match goal with
    | K : zexp_eqb _ _ = true |- _ => apply zexp_eqb_eq in K
    | K : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in K
    | K : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in K
    end; subst; reflexivity.
Qed.
Lemma pfact_find : forall V (l : list pfact) f,
  Forall (pfact_ok V) l -> existsb (pfact_eqb f) l = true -> pfact_ok V f.
Proof.
  intros V l f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply pfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.
Local Ltac pf V HP f H := pose proof (pfact_find V _ f HP ltac:(vm_compute; reflexivity)) as H; cbn [pfact_ok zv] in H.
Definition aspace_beg (V : nat -> Z) : Z := 4096 * V 208%nat - 4096 * V 209%nat + 65536.
Theorem primary_shadow0 : forall (V : nat -> Z) (m : word -> option byte),
  bshadow0 V m -> Forall (pfact_ok V) both_pure_facts ->
  (forall i, 0 <= i < 2^34 -> m (wa (shad (aspace_beg V) + i)) = Some (Z_to_bv 8 0))
  /\ wr_at bsegs m (shad (aspace_beg V)) (2^34).
Proof.
  intros V m SH HP.
  pf V HP (PVar 208 4295491576 34326181871) P208. pf V HP (PVar 209 0 15) P209.
  pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 10 0 7) P10.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 208)) 137439023104) D207.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 208)) 137439023104) D78.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 226)) 8388608) D226.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 227)) 4096) D227.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 228)) 65536) D228.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 245)) 4096) D245.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 310)) 4096) D310.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 377)) 11571200) D377.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 453)) 1048576) D453.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 454)) 8388608) D454.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 471)) 4096) D471.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
  set (SB := aspace_beg V).
  assert (SBR : 4096 * V 208%nat + 4096 <= SB /\ SB + 2^37 + 4096 <= 4096 * V 208%nat + 137439023104 /\ SB mod 8 = 0).
  { subst SB. unfold aspace_beg. split; [lia|]. split; [lia|]. Z.div_mod_to_equations. lia. }
  destruct SBR as (S1 & S2 & S8).
  assert (SHE : shad SB = 2147450880 + SB / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  destruct (bshadow0_range V m (shad SB) (2^34) SH ltac:(lia)) as (Z0 & W0 & _); [| split; [exact Z0| exact W0]].
  intros a Ha. rewrite SHE in Ha.
  split.
  - unfold bshadow. right. clear - Ha P208 S1 S2. Z.div_mod_to_equations. lia.
  - intros (bn & Hin & Hr). unfold both_vis_app in Hin. cbn [In] in Hin. unfold ASHOFF in Hr.
    destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]; cbn [fst snd zv] in Hr.
    + clear - Ha Hr D471 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D454 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D453 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D377 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D310 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D245 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D228 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D227 S1 S2 S8. Z.div_mod_to_equations. lia.
    +
      clear - Ha Hr S1 S2 S8 P209. subst SB. unfold aspace_beg in *. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D207 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D78 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr P208 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr DW P0 P10 P208 S1 S2 S8. Z.div_mod_to_equations. lia.
Qed.
End PrimaryShadow0.
Module RT_stubs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Definition eff_mem (m : word -> option byte) (e : resp) : word -> option byte :=
  apply_writes (apply_copies m (apply_zeros (apply_unmaps m (eff_unmaps e)) (eff_zeros e)) (eff_copies e)) (eff_writes e).
Lemma nret_MSsvc_gen : forall R F pc x8 fc rv m ro e,
  (* the return from a syscall clears the LR/SC reservation (Run.v advance_past_svc) *)
  nret (MSsvc R F pc x8 fc rv m ro) e = MS (bvmap_set 10 (eff_ret e) R) F (pc + Z_to_bv 64 4) fc None (eff_mem m e) ro.
Proof using . ltac2:(PinC.pin_clear []). intros. destruct e. reflexivity. Qed.
Lemma eff_mem_zeros : forall m r z ci, eff_mem m (mkEffectU r [] [z] [] [] ci) = apply_zeros m [z].
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Section STUBS.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
          (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte).
Definition rt_regs (a0 a1 a2 a3 a4 a5 a7 : word) : bvmap 5 word :=
  mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
Local Ltac stub_tail HF Hdec rsp :=
  rewrite nret_MSsvc_gen; rewrite ?mkR_set_a0; simp_regs;
  (lazymatch goal with
   | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?p + Z_to_bv 64 4) _ _ _ _) =>
       let p' := eval vm_compute in (p + 4)%Z in
       replace (Z_to_bv 64 p + Z_to_bv 64 4 : word) with (Z_to_bv 64 p' : word) by (rewrite lit_add_lit; reflexivity)
   end).
Lemma rt_mmap_stubP : forall (fst : node -> resp -> footprint -> footprint -> Prop) RNG {X} (dec : resp -> option X)
    (addr len prot flags : Z) (x17 : word),
  @implF node bsegs (at_nodeA bsegs) fst _ RNG (enode (NMmap addr len prot flags) dec)
    (epostF (fun a RNG' ms' => exists rsp,
        fst (NMmap addr len prot flags) rsp RNG RNG' /\ dec rsp = Some a /\
        ms' = MS (rt_regs (eff_ret rsp) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) (Z_to_bv 64 222))
                 F (ret_pc ra) fc None (eff_mem m rsp) (seg_rom bsegs)))
    (MS (rt_regs (Z_to_bv 64 addr) (Z_to_bv 64 len) (Z_to_bv 64 prot) (Z_to_bv 64 flags) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) x17)
        F (Z_to_bv 64 0x64174) fc None m (seg_rom bsegs)).
Proof using ra sp gp tp t0 t1 t2 s0 s1 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m. ltac2:(PinC.pin_clear
  [@ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a6; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5;
  @t6; @F; @fc; @m]).
  intros fst RNG X dec addr len prot flags x17. unfold rt_regs. apply implF_enode.
  step. step_ecall. split. { at_nodeA_solve. }
  intros rsp RNG' a HF Hdec. stub_tail HF Hdec rsp.
  step.
  apply evtF_done. exists rsp. split; [exact HF|]. split; [exact Hdec|]. reflexivity.
Qed.
End STUBS.
End CANSEC1.
End RT_stubs.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::= C8_3.AKit2.addr_diff_of_c8_3 E A.
Module F_ammap.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells Exec Frame Arr Tac
  ITree Nodes Decode SysStep.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import MM_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto.
Import C8_1.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import AKit.
Import C8_1.AKit C8_3.AKit2 C8_10.RT_stubs.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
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
Definition rmap_entry := Symbols.AsanUbsan.s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc.
End CANSEC1.
Notation RMAP_STACK := 400 (only parsing).
Section CANSEC2.
Context {rc : runConstT}.
Definition rmap_cells (m : amem) : Prop :=
     rw_cells bsegs m 0x998b8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]
  /\ rw_cells bsegs m 0x998c8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv
    64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address);
                               C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                                 Symbols.AsanUbsan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                                 Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p104 [C1 (Z_to_bv 8 0)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p90 [C8 (Z_to_bv 64 0)].
Definition rmap_post (RNG : footprint) (sp : word) (addr size lo : Z) (m : amem) (RNG' : footprint) (m' : amem) : Prop :=
     fp_le RNG RNG'
  /\ addr + size <= ATOP
  /\ munch [(bv_unsigned sp - RMAP_STACK, bv_unsigned sp); (addr, addr + size)]%Z m m' /\ wmono bsegs m m'
  /\ mem_inv bsegs m'
  /\ stk bsegs m' lo (bv_unsigned sp)
  /\ rw_cells bsegs m' addr [CB (Z.to_nat size) (repeat (Z_to_bv 8 0) (Z.to_nat size))]
  /\ rng RNG' addr size /\ rng RNG' (shad addr) (shlen size)
  /\ fp_bw RNG'
  /\ rmap_cells m'.
Lemma page_round_up_mult : forall s, s mod 4096 = 0 -> 0 <= s -> page_round_up_Z s = s.
Proof using . ltac2:(PinC.pin_clear []). intros s Hs H0. unfold page_round_up_Z, page_size. Z.div_mod_to_equations. nia.
  Qed.
Lemma land_align4096 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709547520 = x - x mod 4096.
Proof using . ltac2:(PinC.pin_clear []).
  intros x Hx.
  replace 18446744073709547520 with (Z.ldiff (Z.ones 64) (Z.ones 12)) by reflexivity.
  replace (x - x mod 4096) with (Z.shiftl (Z.shiftr x 12) 12).
  2:{ rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2^12) with 4096. Z.div_mod_to_equations. lia. }
  rewrite <- Z.ldiff_ones_r by lia.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !Z.ldiff_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec i 64) as [L|L]; cbn.
  - reflexivity.
  - destruct (Z.eq_dec x 0) as [->|NZ]. { rewrite Z.bits_0. reflexivity. }
    rewrite (Z.bits_above_log2 x i); [reflexivity| lia |].
    apply Z.lt_le_trans with 64; [|lia]. apply Z.log2_lt_pow2; lia.
Qed.
Lemma land_align2p18 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709289472 = x - x mod 262144.
Proof using . ltac2:(PinC.pin_clear []).
  intros x Hx.
  replace 18446744073709289472 with (Z.ldiff (Z.ones 64) (Z.ones 18)) by reflexivity.
  replace (x - x mod 262144) with (Z.shiftl (Z.shiftr x 18) 18).
  2:{ rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2^18) with 262144. Z.div_mod_to_equations. lia. }
  rewrite <- Z.ldiff_ones_r by lia.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !Z.ldiff_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec i 64) as [L|L]; cbn.
  - reflexivity.
  - destruct (Z.eq_dec x 0) as [->|NZ]. { rewrite Z.bits_0. reflexivity. }
    rewrite (Z.bits_above_log2 x i); [reflexivity| lia |].
    apply Z.lt_le_trans with 64; [|lia]. apply Z.log2_lt_pow2; lia.
Qed.
Lemma adec_mmap_rw_Some : forall len rsp a, adec_mmap ATOP len 3 rsp = Some a ->
  exists ci, rsp = mkEffectU (Z_to_bv 64 a) [] [(wa a, Z_to_bv 64 (mmap_len len))] [] [] ci
          /\ a mod 4096 = 0 /\ 0 < a /\ a + mmap_len len <= ATOP.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros len rsp a H. unfold adec_mmap in H. cbn [Z.eqb] in H.
  destruct (dec_mmap ATOP len [] rsp) as [[e|a']|] eqn:D; try discriminate. injection H as <-.
  destruct (dec_mmap_Some _ _ _ _ _ D) as [ci [E OK]]. exists ci. split; [exact E|].
  pose proof (mmap_addr_ok_true _ _ _ _ OK) as [(M1 & M2 & M3) _]. unfold page_size in M1. auto.
Qed.
Lemma rmap_spec : forall RNG {R} (K : Z -> itree node (exc R)) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size lo : Z),
  stk bsegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RMAP_STACK ->
  mem_inv bsegs m ->
  a1 = Z_to_bv 64 addr -> a2 = Z_to_bv 64 size -> 0x10000 <= bv_unsigned a3 < 2^47 ->
  addr mod 4096 = 0 -> size mod 4096 = 0 -> 0 < size -> AIMG_HI <= addr -> addr + size < 2^63 ->
  rmap_cells m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall a RNG' ms', a <> addr -> 0 < a -> a + size <= ATOP -> implS bsegs RNG' (K a) (epostF Q) ms') ->
  (forall RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      rmap_post RNG sp addr size lo m RNG' m' ->
      implS bsegs RNG' (K addr) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 addr) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom bsegs))) ->
  implS bsegs RNG (ebind (enode (NMmap addr size 3 50) (adec_mmap ATOP size 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 rmap_entry) fc None m (seg_rom bsegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros until lo. intros ST CEIL LO MI -> -> NAME AAL SAL SPOS A0 ASZ RC RIMG RSTK UNR KONT. unfold AIMG_HI in A0.
  pose proof RC as RC0. destruct RC0 as (GPG & PGSZ & GOT & DPM & MLIM).
  unfold rmap_entry in *. word_range sp SPR. word_range a3 A3R.
  pose proof (munch_refl [(bv_unsigned sp - RMAP_STACK, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl bsegs m) as WM.
  eapply (implF_ebind _ _ _ _ _ _ _
            (fun a RNG' ms' => (a <> addr /\ 0 < a /\ a + size <= ATOP) \/ a = addr /\ exists m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               rmap_post RNG sp addr size lo m RNG' m' /\
               ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 addr) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (ret_pc ra) fc None m' (seg_rom bsegs))).
  2: { intros a RNG' ms' [(NE & P1 & P2)|[-> PO]]; [apply UNR; [exact NE | exact P1 | exact P2]|].
       destruct PO as (m' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & PO & ->).
       eapply KONT. exact PO. }
  iprefix.
  carve_frame 32%nat ST.
  step. step. step. step. step.
  step. step. step. step. step.
  step.
  step. step. step.
  carve_frame 96%nat ST.
  step. step. step. step. step. step. step.
  step. step. step.
  step. step. step.
  step. step. if_lit.
  zstep. zstep. step. if_lit.
  zstep. zstep. zstep. zstep.
  setreg 8 (Z_to_bv 64 size) ltac:(rewrite land_align4096 by lia; f_equal; clear -SAL SPOS ASZ A0; Z.div_mod_to_equations; lia).
  step. if_lit.
  zstep.
  setreg 18 (Z_to_bv 64 addr) ltac:(rewrite land_align4096 by lia; f_equal; clear -AAL A0 ASZ SPOS; Z.div_mod_to_equations; lia).
  step. step. step. step. step.
  step.
  carve_frame 56%nat ST.
  step. step. step. step. step. step. step. step.
  step. step.
  step. if_cases K0; zify_cond K0. { exfalso. clear -K0 NAME. lia. }
  step. step. step. lstep.
  zstep. step. if_lit.
  zstep.
  step. step. step. step. step. step. step. step. step.
  release_frame FR1 ST (bv_unsigned sp + -128).
  step. setreg 13 (Z_to_bv 64 50) ltac:(vm_compute; reflexivity).
  step. step. step. step. step.
  step.
  icallk rt_mmap_stubP.
  intros a RNG' ms' (rsp & HF & Hdec & ->).
  destruct (adec_mmap_rw_Some _ _ _ Hdec) as (ci & -> & AM1 & AM2 & AM3).
  pose proof (page_round_up_mult size SAL ltac:(clear -SPOS; lia)) as PRU. unfold mmap_len in *. rewrite PRU in AM3. rewrite PRU.
  pose proof (fstepS_mmap_grant addr size 50 _ RNG RNG' HF (eq_refl : Z.land 50 MAP_NORESERVE = 0)) as GR. cbn [eff_ret] in GR.
  rewrite (unsigned_lit a) in GR by (clear -AM2 AM3 SPOS; lia). rewrite (unsigned_lit size) in GR by (clear -SPOS ASZ A0; lia).
  rewrite PRU in GR. specialize (GR ltac:(unfold page_size; exact AM1)). destruct GR as [GR1 GR2].
  pose proof HF as HF0. fstepS_transport HF.
  destruct (Z.eq_dec a addr) as [->|NE]. 2: { apply evtF_done. left. split; [exact NE|]. split; [exact AM2| atop_facts; exact AM3]. }
  unfold rt_regs. cbn [eff_ret]. rewrite eff_mem_zeros.
  replace (ret_pc (Z_to_bv 64 417592)) with (Z_to_bv 64 417592 : word) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
  apply (munch_weaken _ [(bv_unsigned sp - RMAP_STACK, bv_unsigned sp); (addr, addr + size)]%Z) in MU.
  2: { unfold sub_fp. cbn [outside]. clear. intros x Hx. tauto. }
  sys_mem_zeros.
  step. step. step.
  step. step. step. if_cases K1; zify_cond K1. 2: { exfalso. clear -K1 AM3 SPOS A0. lia. }
  zstep. step.
  setreg 10 (Z_to_bv 64 0) ltac:(f_equal; destruct (Z.ltb_spec 18446744073709547520 addr) as [LT|GE]; [exfalso; clear -AM3 SPOS LT; lia| reflexivity]).
  step. step. step. step. step. step.
  step. step. step. if_cases K2; zify_cond K2. 2: { exfalso. clear -K2 AM3 SPOS A0. lia. }
  zstep. step.
  setreg 10 (Z_to_bv 64 0) ltac:(f_equal; destruct (Z.ltb_spec 18446744073709547520 addr) as [LT|GE]; [exfalso; clear -AM3 SPOS LT; lia| reflexivity]).
  step. if_lit.
  step. step.
  step. step. step. step. if_lit. step.
  step. step. step. step. step. step. step. step. step.
  lazymatch goal with FRM : rw_cells bsegs ?mm (bv_unsigned sp + -128) _, STK : stk bsegs _ lo _ |- _ => release_frame FRM STK (bv_unsigned sp + -32) end.
  step. if_cases K3; zify_cond K3. { exfalso. clear -K3 A0 ASZ SPOS. lia. }
  step. step. step. step. step. step.
  lazymatch goal with FRM : rw_cells bsegs ?mm (bv_unsigned sp + -32) _, STK : stk bsegs _ lo _ |- _ => release_frame FRM STK (bv_unsigned sp) end.
  apply evtF_done. right. split; [reflexivity|].
  do 15 eexists. split. 2: reflexivity.
  unfold rmap_post. destruct HF0 as [[FPLE _] [_ BW]].
  split; [exact FPLE|]. split; [exact AM3|].
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [exact ZNEW|]. split; [exact GR1|]. split; [exact GR2|]. split; [exact BW|].
  unfold rmap_cells. repeat (split; [assumption|]). assumption.
  Unshelve. all: apply ref_ro_addr_false; right; lia.
Qed.
End CANSEC2.
End F_ammap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require AsanCtrlProps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require ACanary APoisonR_iface.
Module F_aalloc2s.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Mem Cells Exec Frame Arr Tac
  ITree Nodes Decode SysStep InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanCtrlProps AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg AProto.
Import C8_1.AProto.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import ABase.
Import C8_1.ABase.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import ABytes AKit.
Import C8_1.AKit C8_3.AKit2.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AModelFacts.
Import C8_5.APrimFacts C8_5.ASecFacts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BothRuntimeState.
Import BothRuntimeState.ADepot_iface BothRuntimeState.ARep.
Import C8_1.ARep.
Import BothRuntimeState.ARepFrame.
Import C8_10.F_ammap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_apoison.
Import C8_1.F_apoison C8_1.F_apoison0.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import ACanary
  APoisonR_iface.
Import C8_4.F_aalloc2 C8_5.F_aalloc2g.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac mem_after_store ::= mem_after_store_fast.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Stdlib.micromega.Lia.lia ::= gdisp ltac:(first [ zify_prune_relevant_nog; zify_noeuclid_nosat;
  Z.euclidean_division_equations_cleanup; xlia zchecker | Zify.zify; xlia zchecker ]).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Local Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof. induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto]. Qed.
Local Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof.
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Local Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ]; Stdlib.micromega.Lia.lia.
Local Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Local Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
Local Ltac fp_find8s X tac := first [ lazymatch goal with |- Exists _ ((?lo', _) :: _) => let Y := leftmost lo' in constr_eq X Y end; apply Exists_cons_hd; cbn [fst snd]; split; tac
                                    | apply Exists_cons_tl; fp_find8s X tac ].
Local Ltac fp_piece8 :=
  first [ lazymatch goal with |- (_ <= ?lo)%Z \/ _ => let X := leftmost lo in right; first [ fp_find8s X ltac:(fp_cheap8) | fp_find8s X ltac:(lia) ] end
        | left; fp_cheap8 | right; fp_find8c | right; fp_find8 ].
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; fp_piece8 | ]); apply Forall_nil.
Local Ltac transport_after_call segs m m' MU WM ::=
  repeat match goal with E : shad _ = _ |- _ => rewrite E in MU end;
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [
              lazymatch W with context [(Z.sub (bv_unsigned ?s0) (Zpos _), bv_unsigned ?s0)] => assert_succeeds (assert (bv_unsigned s0 = hiq) by fp_cheap8) end; clear H
            | apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
Local Ltac dlia := repeat match goal with |- _ /\ _ => split end; first [exact I | lia].
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.
Section CANSEC1.
Context {rc : runConstT}.
Local Lemma ablk_int : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ 6254592 <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof using . ltac2:(PinC.pin_clear []). intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1];
  lia. Qed.
Local Lemma ablk_shad_int : forall a ms, ablk a (a + ms) -> a mod 8 = 0 -> 0 <= ms ->
  exists k, 0 <= k <= 1 /\ a + ms <= shad a + k * 18446744073709551616 /\ shad a + ms / 8 + 8 <= a + (1 - k) * 18446744073709551616
            /\ 2148232704 <= shad a /\ shad a + ms / 8 <= 17594333495296.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros a ms H A8 M0. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. rewrite !Shadow.shad_div. unfold AsanEmbed.ASHOFF.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; Z.div_mod_to_equations; lia.
Qed.
Lemma gaas_sec_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (a SB ms needed idx : Z),
  rw_cells bsegs m 0x9e4b8 [C8 (Z_to_bv 64 SB)] ->
  rw_cells bsegs m 0x9e4d8 [C8 (Z_to_bv 64 4096)] ->
  rw_cells bsegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 needed); C8 (Z_to_bv 64 idx)] ->
  a mod 4096 = 0 -> ablk a (a + ms) -> a + ms <= ATOP -> 0 <= needed <= ms -> 8192 <= ms -> 0 <= SB -> SB + 137438953472 <= ATOP ->
  (a + ms <= SB \/ SB + 137438953472 <= a) ->
  rng_aimg RNG -> rng RNG a 32 ->
  evtF bsegs RNG (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 ((needed + 4095) / 4096 * 4096)) s1
                    (Z_to_bv 64 4096) (Z_to_bv 64 (needed + 4095)) (Z_to_bv 64 needed) a3 a4 a5 a6 a7
                    (Z_to_bv 64 (a + 4096)) s3 s4 s5 (Z_to_bv 64 AINSTANCE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x32ea4) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (a + 4096)) s3 s4 s5 (Z_to_bv 64 AINSTANCE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x32e14) fc None m (seg_rom bsegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros until idx. intros I32 I64 HDR AL LO HI ND MS SB0 SBH DJ RIMG RA. pose proof (ablk_lin _ _ LO) as (ALO & AZ0 & _ & _).
  unfold AINSTANCE in *.
  pose proof HDR as HDR0. rw_split HDR0 2%nat HDRa HDRb. rw_split HDRb 1%nat HDRs HDRc. clear HDRa HDRc.
  replace (a + Z.of_nat (cells_size [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms)])) with (a + 16) in HDRs by (cbn; lia).
  lstep.
  step. if_cases K0; zify_cond K0.
  2: step; zstep; zstep; step; if_cases K1; zify_cond K1.
  3: { exfalso. clear -K0 K1 DJ ND ALO HI AL MS; lia. }
  all: lstep.
  all: zstep; zstep.
  all: step; if_cases K2; [zify_cond K2| clear K2].
  1,3: exfalso; apply K2; change 4095 with (2^12 - 1); rewrite zb_land_mask_l by lia; change (2^12) with 4096; clear -AL; Z.div_mod_to_equations; lia.
  all: zstep; step; if_lit.
  all: zstep.
  all: setreg 12 (Z_to_bv 64 a) ltac:(f_equal; lia).
  all: lstep.
  all: zstep; zstep; zstep.
  all: setreg 8 (Z_to_bv 64 ((needed + 4095) / 4096 * 4096)) ltac:(rewrite land_align4096 by lia; f_equal; clear -ND MS HI ALO; Z.div_mod_to_equations; lia).
  all: step.
  all: apply evtF_done; reflexivity.
Qed.
Definition wpiece_ok (iv : Z * Z) : Prop := AIMG_HI <= fst iv \/ (0x1739c8 <= fst iv /\ snd iv <= 0x5c3a10).
Lemma disjoint_img2 : forall W A n, Forall wpiece_ok W -> 0 <= n ->
  (A + n <= 0x1739c8 \/ (0x5c3a10 <= A /\ A + n <= AIMG_HI)) -> disjoint_from W A n.
Proof using . ltac2:(PinC.pin_clear []).
  intros W A n HW Hn HA. unfold wpiece_ok, AIMG_HI in *. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact I|]. split; [lia| exact IH].
Qed.
Lemma premap_cells_frame2 : forall m m' W,
  premap_cells m -> munch W m m' -> wmono bsegs m m' -> Forall wpiece_ok W -> premap_cells m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' W PC MU WM HW. unfold premap_cells in *. destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  repeat lazymatch goal with |- _ /\ _ => split end;
    first [ apply premap_canary_any
          | (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply disjoint_img2; [exact HW| cbn; lia| cbn; unfold AIMG_HI; lia]]) ].
Qed.
Lemma arelro_frame2 : forall m m' W,
  (forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None) -> munch W m m' -> Forall wpiece_ok W ->
  forall i, ARELRO_LO <= i < ARELRO_HI -> m' (wa i) = None.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' W RR MU HW i Hi. rewrite <- (RR i Hi). pose proof (MU (wa i)) as E.
  unfold ARELRO_LO, ARELRO_HI in Hi. rewrite wa_unsigned in E by lia. apply E.
  eapply disjoint_outside with (a := i) (n := 1); [| lia]. apply disjoint_img2; [exact HW| lia| unfold AIMG_HI; lia].
Qed.
Lemma land_lnot7_eq : forall n, 0 <= n -> Z.land n (Z.lnot 7) = n - n mod 8.
Proof using . ltac2:(PinC.pin_clear []).
  intros n Hn. rewrite <- Z.ldiff_land. change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia.
Qed.
Section WithDepot.
Variable DI : ADepotIface.
Hypothesis PR : poison_remap_stmt.
Notation allocBC_WS L sp a ms :=
  ([(bv_unsigned sp + -128 - ADEPOT_STACK, bv_unsigned sp + -128); (a + 6128, a + 6144);
    (shad a + 512, shad a + ms / 8);
    (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z) (only parsing).
Definition allocBC_postS (L : alayout) (RNG : footprint) (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32)
    (n S t a ms lo : Z) (m : amem) (RNG' : footprint) (m' : amem) : machine_state -> Prop :=
  fun ms' => exists (id : Z) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 t3 t4 t5 t6,
    let AB := a + 4096 in let UB := a + 6144 in
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 AB) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3 t4 t5 t6)
             F (Z_to_bv 64 0x32f84) fc None m' (seg_rom bsegs)
    /\ fp_le RNG RNG'
    /\ munch (allocBC_WS L sp a ms) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp + -128)
    /\ 0 < id < 2^31
    /\ rw_cells bsegs m' (a + 6128) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 (hdr_b1_mid 0)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 id)]
    /\ fill_at m' (shad a + 512) 256 0xfa
    /\ rw_cells bsegs m' (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))]
    /\ (n mod 8 <> 0 -> rw_cells bsegs m' (shad UB + shlen (n - n mod 8)) [C1 (Z_to_bv 8 (n mod 8))])
    /\ fill_at m' (shad UB + granules n) (ms / 8 - 768 - granules n) 0xfa
    /\ ADEPOT DI L m' /\ poison_cells m' /\ premap_cells m'.
Lemma allocBC_sec : forall (L : alayout) RNG (R : Type) (k : AM R) (Q : R -> footprint -> machine_state -> Prop)
    sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n S t a ms idx SB lo sz pc : Z) (tb : list word) (tr : list Z) (fr0 : list byte)
    (ra0 s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v : word),
  let AB := a + 4096 in let UB := a + 6144 in let size := needed_size n in
  stk bsegs m lo (bv_unsigned sp + -128) -> ATOP <= lo -> lo <= bv_unsigned sp + -128 - ADEPOT_STACK ->
  mem_inv bsegs m ->
  tp = Z_to_bv 64 ATP ->
  1 <= n <= AREQMAX -> is_primary n = false -> ms = sec_map_size n ->
  a mod 4096 = 0 -> ablk a (a + ms) -> a + ms <= ATOP ->
  (a + ms <= SB \/ SB + 137438953472 <= a) -> 0 <= SB -> SB + 137438953472 <= ATOP ->
  (a + ms <= t \/ t + 4096 <= a) -> (a + ms <= al_ctx L \/ al_ctx L + 65536 <= a) ->
  (a + ms <= al_nodes L \/ al_nodes L + 1048576 <= a) -> (a + ms <= al_store L \/ al_store L + 8388608 <= a) ->
  rw_cells bsegs m (bv_unsigned sp + -128)
     [CB 8 fr0; C8 (Z_to_bv 64 1); C8 (Z_to_bv 64 16); C8 s11v; C8 s10v; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v;
      C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra0] ->
  rw_cells bsegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 idx)] ->
  rw_cells bsegs m (a + 6128) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
  rw_cells bsegs m (shad AB) [CB 256 (repeat (Z_to_bv 8 0) 256)] ->
  rw_cells bsegs m (shad UB) [CB (Z.to_nat (shlen (n - n mod 8))) (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))] ->
  (n mod 8 <> 0 -> rw_cells bsegs m (shad UB + shlen (n - n mod 8)) [C1 (Z_to_bv 8 0)]) ->
  (exists junk, rw_cells bsegs m (shad UB + granules n) [CB (Z.to_nat (ms / 8 - 768 - granules n)) junk]) ->
  poison_cells m -> premap_cells m -> (forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None) ->
  rw_cells bsegs m 0x9f34d [C1 (Z_to_bv 8 1)] ->
  rw_cells bsegs m 0x9e4b8 [C8 (Z_to_bv 64 SB)] -> rw_cells bsegs m 0x9e4d8 [C8 (Z_to_bv 64 4096)] ->
  rw_cells bsegs m (al_ctx L + 8) [C4 (Z_to_bv 64 0)] -> rw_cells bsegs m t [C8 (Z_to_bv 64 (al_ctx L))] ->
  AIMG_HI <= al_ctx L -> al_ctx L + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  sclr t 4096 -> sclr (al_ctx L) 65536 -> sclr (al_nodes L) 1048576 -> sclr (al_store L) 8388608 ->
  rw_cells bsegs m S [C8 (Z_to_bv 64 (S + 16)); C8 (Z_to_bv 64 sz)] ->
  sz = 1 + Z.of_nat (length tr) -> sz <= 255 ->
  u64arr bsegs m (S + 16) tb -> length tb = 255%nat -> map bv_unsigned (firstn (Datatypes.S (length tr)) tb) = pc :: tr ->
  In (pc :: tr) (al_U L) -> bv_unsigned sp <= S -> S + 2056 <= 2^47 ->
  ADEPOT DI L m ->
  AIMG_HI <= al_nodes L -> al_nodes L + 1048576 <= ATOP -> AIMG_HI <= al_store L -> al_store L + 8388608 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG S 2056 ->
  rng RNG (al_nodes L) 1048576 -> rng RNG (al_store L) 8388608 -> rng RNG (al_ctx L) 4096 -> rng RNG t 4096 ->
  rng RNG a ms -> rng RNG (shad a) (ms / 8) ->
  (forall RNG' m' id rax t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' t3' t4' t5' t6',
     allocBC_postS L RNG sp gp tp F fc n S t a ms lo m RNG' m'
        (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0' t1' t2'
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 AB) (Z_to_bv 64 size) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6'
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3' t4' t5' t6') F (Z_to_bv 64 0x32f84) fc None m' (seg_rom bsegs)) ->
     0 < id < 2^31 ->
     implS bsegs RNG' (aembed ATOP k) (epostF Q)
        (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0' t1' t2'
                  (Z_to_bv 64 (ms - 4096)) (Z_to_bv 64 n) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 AB) (Z_to_bv 64 size) (Z_to_bv 64 UB) (Z_to_bv 64 (a + 6128)) s6'
                  (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 (UB + n + 7)) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3' t4' t5' t6') F (Z_to_bv 64 0x32f84) fc None m' (seg_rom bsegs))) ->
  implS bsegs RNG (aembed ATOP (poison0 UB (Z.land n (Z.lnot 7)) k)) (epostF Q)
    (MS (mkR (Z_to_bv 64 0x32cd8) (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
              (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 AB) a1 a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 8) (Z_to_bv 64 size) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n)
              (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 S) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 t) (Z_to_bv 64 1)
              t3 t4 t5 t6)
        F (Z_to_bv 64 0x32cd8) fc None m (seg_rom bsegs)).
Proof using rc DI PR. ltac2:(PinC.pin_clear [@rc; @DI; @PR]).
  intros until s11v. cbv zeta.
  intros ST CEIL LO MI TP N PRIM HMS AAL ALO AHI DJSB SB0 SBH DJT DJC DJN DJS FR HDRP HDR SHL SHU SHP [junkT SHT] PC PMC RELRO PP I32 I64
         CT8 TT0 CX0 CX1 T0 T1 SHT0 SHC SHN SHS SS SZ SZB TB LTB TRF TRU SPS S47 DEP N0 N1 R0 R1
         RIMG RSTK RS RNO RST RCTX RT RA RSA KONT. band_lin.
  unfold AIMG_HI, AINSTANCE, AREQMAX in *.
  pose proof (sec_facts n ltac:(unfold AREQMAX; clear -N; lia) PRIM) as (NB & RZ & RSE & RSR & RSM & NSE & MSE & MSR & MSM & MSB). rewrite <- HMS in MSE, MSR, MSM, MSB.
  word_range sp SPR.
  destruct PC as (PC1 & PC2 & PC3 & PC4 & PC5 & PC6 & PC7).
  rewrite (land_lnot7_eq n) by (clear -N; lia).
  pose proof (ablk_lin _ _ ALO) as (ALO1 & AZ0 & _ & _). unfold AIMG_HI in ALO1.
  destruct (ablk_int _ _ ALO) as (kA & ABND & ABNDa & ABNDb & ABNDc & ABNDd).
  assert (SG : shad (a + 4096) = shad a + 512 /\ shad (a + 6144) = shad a + 768 /\ 0x800b6e00 <= shad a /\ shad a + ms / 8 <= 0x10007fff8000
               /\ 0 <= shlen (n - n mod 8) <= granules n /\ granules n <= shlen (n - n mod 8) + 1 /\ 768 + granules n + 256 <= ms / 8
               /\ shlen (n - n mod 8) = (n - n mod 8) / 8 /\ granules n = (n + 7) / 8).
  { unfold granules. rewrite !shad_div, !shlen_div. unfold ASHOFF. clear -AAL ABND ABNDa ABNDb ABNDc ABNDd AHI N RSR NSE MSR MSM. Z.div_mod_to_equations. lia. }
  destruct SG as (SG1 & SG2 & SG3 & SG4 & SG5 & SG6 & SG7 & SG8 & SG9).
  destruct (ablk_shad_int _ _ ALO ltac:(clear -AAL; Z.div_mod_to_equations; lia) ltac:(clear -MSB; lia)) as (kS & ASD & ASDa & ASDb & _ & _).
  destruct (sclr_int _ _ SHN ltac:(clear -N0; unfold AIMG_HI in *; lia) ltac:(clear -N1; lia)) as (kN & NBND & NBNDa & NBNDb).
  destruct (sclr_int _ _ SHS ltac:(clear -R0; unfold AIMG_HI in *; lia) ltac:(clear -R1; lia)) as (kR & SBND & SBNDa & SBNDb).
  pose proof (munch_refl (allocBC_WS L sp a ms) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  box TT0. box CT8. box DJT. box DJC. box DJN. box DJS. box DJSB.
  box SHP. box PMC.
  iprefix.
  snapshot [(a + 6128, a + 6144)]%Z MUh WMh.
  snapshot [(bv_unsigned sp + -128 - ADEPOT_STACK, bv_unsigned sp + -128); (a + 6128, a + 6144); (shad a + 512, shad a + 768);
            (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z MUq WMq.
  step. step. if_cases K0; zify_cond K0. { exfalso. clear -K0 ALO AHI MSR NSE RSR ALO1; lia. }
  zstep. rewrite RZ. setreg 20 (Z_to_bv 64 (a + 6144)) ltac:(f_equal; clear; lia).
  zstep. zstep.
  step. if_cases K1; zify_cond K1.
  2: { exfalso. apply K1. change 7 with (2^3 - 1). rewrite zb_land_mask by lia. change (2^3) with 8. clear -AAL. Z.div_mod_to_equations. lia. }
  zstep.
  step. if_cases K2; zify_cond K2. { exfalso. clear -K2 NSE RSR MSR AHI ALO N ALO1; lia. }
  lstep.
  zstep. zstep. zstep. zstep. zstep.
  rewrite (Z.shiftr_eq_0 n 32) by (try lia; apply Z.log2_lt_pow2; lia).
  rewrite (Z.shiftr_eq_0 n 48) by (try lia; apply Z.log2_lt_pow2; lia).
  sstep. step. step.
  step. if_lit.
  zstep. zstep. step. zstep.
  sstep.
  step. if_cases K3; zify_cond K3. { exfalso. clear -K3 T0 SHT0; lia. }
  carry TT0 MUh WMh ltac:(with_box DJT lia).
  step.
  carry CT8 MUh WMh ltac:(with_box DJC lia).
  lstep. zstep. step.
  step. step.
  clear TT0 CT8.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (DEP' : ADEPOT DI L mm) end.
  { eapply (adi_frame DI); [exact DEP | exact MUh | exact WMh |].
    apply Forall_cons; [|apply Forall_nil]. cbn [fst snd].
    intros x Hx. pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2. clear -Hx X1 X2 SHN SHS ALO MSB ALO1. lia. }
  clear MUh WMh. box HDR. box HDRP.
  box SHL. box SHU. box SHT.
  box FR. box PC1. box PC2. box PC3. box PC4. box PC5. box PC6. box PC7. box PP. box I32. box I64.
  snapshot (adepot_W L (bv_unsigned sp + -128)) MUd WMd.
  step. call_sp ((adi_put DI) L RNG).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ = 1 + _ => exact SZ
       | |- u64arr _ _ _ _ => exact TB
       | |- length _ = _ => exact LTB
       | |- map _ _ = _ => exact TRF
       | |- In _ _ => exact TRU
       | |- ADEPOT _ _ _ => exact DEP'
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- rng _ _ _ => solve_rng
       | |- _ => unfold AIMG_HI; clear -SPR CEIL LO SPS S47 SZB N0 N1 R0 R1 SHN SHS CX0 CX1 T0 T1; lia
       end.
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-DEPOT" G end.
  lazymatch goal with H : 0 < ?i < 2 ^ 31 |- _ => rename H into IDR end.
  lazymatch goal with H : ADEPOT DI L _ |- _ => rename H into DEP2 end.
  snapshot [(bv_unsigned sp + -128 - 592, bv_unsigned sp + -128); (a + 6128, a + 6144); (shad a + 512, shad a + ms / 8)]%Z MUp WMp.
  carry HDR MUd WMd ltac:(pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2; clear -X1 X2 SPR CEIL LO AHI ALO SHN SHS MSB ALO1; lia).
  carry HDRP MUd WMd ltac:(pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2; clear -X1 X2 SPR CEIL LO AHI ALO SHN SHS MSB ALO1; lia).
  carry FR MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PP MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry I32 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry I64 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry PC1 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC2 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC3 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry PC4 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC5 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia). carry PC6 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry PC7 MUd WMd ltac:(clear -SPR CEIL LO N0 N1 R0 R1; lia).
  carry SHL MUd WMd ltac:(clear -SPR CEIL LO ALO1 AHI MSB SG1 SG2 SG3 SG4 SG5 SG7 NBND NBNDa NBNDb SBND SBNDa SBNDb N1 R1; dlia).
  carry SHU MUd WMd ltac:(clear -SPR CEIL LO ALO1 AHI MSB SG1 SG2 SG3 SG4 SG5 SG7 NBND NBNDa NBNDb SBND SBNDa SBNDb N1 R1; dlia).
  carry SHT MUd WMd ltac:(clear -SPR CEIL LO ALO1 AHI MSB SG1 SG2 SG3 SG4 SG5 SG7 NBND NBNDa NBNDb SBND SBNDa SBNDb N1 R1; dlia).
  clear MUd WMd.
  zstep. zstep. zstep.
  rewrite Z.lor_0_l. rewrite (Z.mod_small x 4294967296) by lia.
  step.
  step. if_lit.
  eapply evtF_cut.
  { eapply (gaas_sec_spec RNG).
    all: try lazymatch goal with
         | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
         | |- rw_cells _ _ _ _ => first [exact I32 | exact I64 | exact HDRP]
         | |- rng_aimg _ => exact RIMG
         | |- rng _ _ _ => eapply rng_sub'; [exact RA|]; clear -MSB; lia
         | |- _ \/ _ => unboxed DJSB
         | |- _ => atop_facts; clear -AAL ALO AHI N NSE RSR MSR MSE MSB SB0 SBH ALO1; lia
         end.
    all: match goal with |- ?G => idtac "REM-GAAS" G end. }
  cbv beta. intros msG ->.
  setreg 8 (Z_to_bv 64 (ms - 4096)) ltac:(f_equal; clear -MSE; lia).
  zstep. zstep.
  setreg 22 (Z_to_bv 64 (a + 6144 + 8 * granules n)) ltac:(f_equal; change 18446744073709551608 with (2^64 - 2^3); rewrite land_align_down by (clear -ALO AHI N NSE RSR MSR ALO1; lia); change (2^3) with 8; rewrite SG9; clear -N AAL; Z.div_mod_to_equations; lia).
  zstep. step. step.
  setreg 11 (Z_to_bv 64 2048) ltac:(f_equal; clear; lia).
  rewrite SG1 in SHL.
  step. call_sp (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a + 4096) 2048 256 250 lo (repeat (Z_to_bv 8 0) 256)).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SG1; exact SHL
       | |- shlen _ = _ => reflexivity
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- rng _ _ _ => first [solve_rng | rewrite SG1; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB N ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-P1" G end.
  rename POST into ST.
  lazymatch goal with H : rw_cells _ _ (shad _) [CB _ (repeat _ _)] |- _ => rename H into SHL' end.
  rewrite SG1 in SHL'.
  zstep. zstep.
  setreg 11 (Z_to_bv 64 (ms - 6144 - 8 * granules n)) ltac:(f_equal; clear -SG7 MSB SG5; Z.div_mod_to_equations; lia).
  step. step.
  assert (SGX : shad (a + 6144 + 8 * granules n) = shad a + 768 + granules n) by (rewrite !shad_div; clear -AAL SG9 N; Z.div_mod_to_equations; lia).
  assert (SLX : shlen (ms - 6144 - 8 * granules n) = ms / 8 - 768 - granules n) by (rewrite shlen_div; clear -MSM SG7; Z.div_mod_to_equations; lia).
  rewrite SG2 in SHU. rewrite SG2 in SHT.
  unbox SHP.
  destruct (Z.eqb_spec (n mod 8) 0) as [M0|M0].
  1: clear SHP.
  2: specialize (SHP M0); rewrite SG2 in SHP; box SHP; carry SHP MUq WMq ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 SHN SHS ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; dlia);
     assert (GLT : shlen (n - n mod 8) + 1 = granules n) by (rewrite SG8, SG9; clear -M0 N; Z.div_mod_to_equations; lia).
  all: clear MUq WMq.
  all: step; call_sp (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        (a + 6144 + 8 * granules n) (ms - 6144 - 8 * granules n) (ms / 8 - 768 - granules n) 250 lo junkT).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SGX; exact SHT
       | |- shlen _ = _ => exact SLX
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- rng _ _ _ => first [solve_rng | rewrite SGX; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB MSM SG5 SG7 N ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-P2" G end.
  all: rename POST into ST.
  all: lazymatch goal with H : rw_cells _ _ (shad _) [CB _ (repeat _ _)] |- _ => rename H into SHT' end.
  all: rewrite SGX in SHT'.
  all: step; zstep; zstep.
  all: rewrite (land_align8_48 n) by (clear -N; lia).
  all: step; if_cases K4; [zify_cond K4; exfalso; clear -K4 NB N; Z.div_mod_to_equations; lia| clear K4].
  all: step; step; step.
  all: step.
  all: apply evtF_done.
  all: destruct (Z_lt_le_dec (shlen (n - n mod 8)) 65536) as [SM|BG].
  1,3: rewrite (poison0_small R (a + 6144) (n - n mod 8) k) by (first [clear -AAL; Z.div_mod_to_equations; lia | rewrite SG8 in SM; clear -SM N; Z.div_mod_to_equations; lia]).
  1,2: iprefix.
  1,2: call_sp (poison_shadow_spec_k RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 (a + 6144) (n - n mod 8) (shlen (n - n mod 8)) 0 lo (repeat (Z_to_bv 8 0) (Z.to_nat (shlen (n - n mod 8))))).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SG2; exact SHU
       | |- shlen _ = _ => reflexivity
       | |- _ = 0 -> _ => intros _; exact SM
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- implS _ _ _ _ _ => idtac
       | |- rng _ _ _ => first [solve_rng | rewrite SG2; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB MSM MSR NSE RSR SG5 SG7 N NB ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).
  all: match goal with |- evtF _ _ _ _ => idtac | |- implS _ _ _ _ _ => idtac | |- ?G => idtac "REM-P3m" G end.
  1,2: rename POST into ST.
  1,2: lazymatch goal with H : rw_cells _ _ (shad _) [CB _ (repeat _ _)] |- _ => rename H into SHU' end.
  1,2: rewrite SG2 in SHU'.
  1,2: pose proof (fp_le_refl RNG) as FPLE.
  1,2: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (PMC' : premap_cells mm) end.
  1,3: eapply premap_cells_frame2; [unboxed PMC| exact MU| exact WM|]; unfold wpiece_ok;
       repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil.
  3,4: eapply (PR R k Q RNG) with (lo := lo).
  all: try lazymatch goal with |- evtF _ _ _ _ => idtac | |- implS _ _ _ _ _ => idtac | |- forall RNG' m', _ => idtac
                            | |- _ => rewrite !(unsigned_lit (bv_unsigned sp + -128)) by (clear -SPR CEIL LO; lia) end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)
       | |- premap_cells _ => eapply premap_cells_frame2; [unboxed PMC| exact MU| exact WM|]; unfold wpiece_ok;
                              repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil
       | |- forall i, _ -> _ = None => eapply arelro_frame2; [exact RELRO| exact MU|]; unfold wpiece_ok;
                              repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => rewrite SG2; exact SHU
       | |- _ <= shlen _ => exact BG
       | |- forall RNG' m', _ => idtac
       end.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- implS _ _ _ _ _ => idtac
       | |- forall RNG' m', _ => idtac
       | |- rng _ _ _ => first [solve_rng | rewrite SG2; eapply rng_sub'; [exact RSA|]; clear -SG7 SG5; lia]
       | |- _ => unfold PZR_STACK; clear -SPR CEIL LO AAL ALO AHI MSB MSM MSR NSE RSR SG5 SG7 N NB ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).
  all: match goal with |- evtF _ _ _ _ => idtac | |- forall RNG' m', _ => idtac | |- ?G => idtac "REM-P3r" G end.
  3,4: intros RNG' mR t0r t1r t2r a0r a1r a2r a3r a4r a5r a6r a7r t3r t4r t5r t6r PRP;
       destruct PRP as (FPLE & FBW & MUr & WMr & MIr & STr & SHU' & RSU & PCr & PMC'); rewrite SG2 in SHU'; rewrite SG2 in RSU;
       rewrite (unsigned_lit (bv_unsigned sp + -128)) in MUr by (clear -SPR CEIL LO; lia);
       rewrite (unsigned_lit (bv_unsigned sp + -128)) in STr by (clear -SPR CEIL LO; lia);
       rewrite SG2 in MUr; unfold PZR_STACK in MUr, STr; iprefix.
  3,4: lazymatch type of MU with munch ?W ?m0 ?m3 => lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         assert (MU2 : munch W m0 mm) by (eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MUr]; unfold sub_fp; cbn [outside]; intros q Hq; clear -Hq SPR SG5 SG7; lia]);
         assert (WM2 : wmono bsegs m0 mm) by (eapply wmono_trans; [exact WM| exact WMr]);
         clear MU WM; rename MU2 into MU; rename WM2 into WM end end.
  3,4: lazymatch type of MUp with munch ?W ?m0 ?m3 => lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         assert (MUp2 : munch W m0 mm) by (eapply munch_trans; [exact MUp| eapply munch_weaken; [| exact MUr]; unfold sub_fp; cbn [outside]; intros q Hq; clear -Hq SPR SG5 SG7; lia]);
         assert (WMp2 : wmono bsegs m0 mm) by (eapply wmono_trans; [exact WMp| exact WMr]);
         clear MUp WMp; rename MUp2 into MUp; rename WMp2 into WMp end end.
  3,4: xport HDR MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport SHL' MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport SHT' MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG6 SG7 ALO1 ASD ASDa ASDb; dlia).
  3,4: xport PP MUr WMr ltac:(clear -SPR CEIL LO SG3; lia).
  4: xport SHP MUr WMr ltac:(clear -SPR CEIL LO ALO AHI MSB SG3 SG4 SG5 SG7 GLT ALO1 ASD ASDa ASDb; dlia).
  3,4: destruct PCr as (PC1' & PC2' & PC3' & PC4' & PC5' & PC6' & PC7').
  all: replace (ret_pc (Z_to_bv 64 0x32ef0)) with (Z_to_bv 64 0x32ef0 : word) by (symmetry; apply ret_pc_even; [clear; lia|reflexivity]).
  3,4: clear MUr WMr.
  3,4: pose proof (rng_fp_le _ _ _ _ FPLE RIMG) as RIMGq.
  all: first [ lazymatch goal with H : _ mod 8 <> 0 |- _ => fail | _ => idtac end;
               call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 0 (Z_to_bv 8 0))
             | call (partial_specG _ n (a + 6144) (shad a + 768 + shlen (n - n mod 8)) 1 (Z_to_bv 8 0)) ].
  all: try clear RIMGq.
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- mem_inv _ _ => assumption
       | |- _ = shad _ + _ => rewrite SG2; reflexivity
       | |- _ = (if _ then _ else _) => first [rewrite (proj2 (Z.eqb_eq _ _) M0); reflexivity | rewrite (proj2 (Z.eqb_neq _ _) M0); reflexivity]
       | |- rw_cells _ _ 0x998c8 _ => assumption
       | |- rw_cells _ _ 0xa1af8 _ => assumption
       | |- rw_cells _ _ 0xa27e0 _ => assumption
       | |- rw_cells _ _ 0xa135c _ => assumption
       | |- rw_cells _ _ 0x9f34d _ => assumption
       | |- rng_aimg _ => first [exact RIMG | unfold rng_aimg; eapply rng_fp_le; [exact FPLE| exact RIMG]]
       | |- ~ _ -> rng _ _ _ => intros _; first [ eapply rng_sub'; [exact RSA|]; clear -SG5 SG7; lia
                                            | eapply rng_sub'; [eapply rng_fp_le; [eassumption| exact RSA]|]; clear -SG5 SG7; lia ]
       | |- ~ _ -> rw_cells _ _ _ _ => first [intros _; assumption | intros NE; exfalso; clear -NE M0; lia]
       | |- _ => atop_facts; clear -SPR CEIL LO AAL ALO AHI MSB MSR NSE RSR N NB SG5 SG7 ALO1; first [lia | Z.div_mod_to_equations; lia]
       end.
  all: try (eapply ablk_sub; [exact ALO | clear -SG5 SG9 N; Z.div_mod_to_equations; lia | clear -MSE NSE RSR MSB SG5 SG7 SG9 N; first [lia | Z.div_mod_to_equations; lia]]).
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-PART" G end.
  all: try lazymatch goal with H : _ -> rw_cells _ _ _ [C1 (Z_to_bv 8 (_ mod 8))] |- _ => rename H into SHPf end.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (DEPF : ADEPOT DI L mm) by
         (eapply (adi_frame DI); [exact DEP2 | exact MUp | exact WMp |];
          repeat (apply Forall_cons; [cbn [fst snd]; intros q Hq; pose proof DJN as X1; unbox X1; pose proof DJS as X2; unbox X2;
                                     clear -Hq X1 X2 SPR CEIL LO SHN SHS N1 R1 SG3 SG4 SG5 SG7 ALO AHI MSB ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil) end.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (PCF : poison_cells mm) by
         (unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => assumption | |- _ /\ _ => split end)) end.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (PMF : premap_cells mm) by
         (first [ assumption
                | eapply premap_cells_frame2; [unboxed PMC| exact MU| exact WM|]; unfold wpiece_ok;
                  repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI; clear -SPR CEIL LO SG3 SHN SHS ALO ALO1 ASD ASDa ASDb NBND NBNDa NBNDb SBND SBNDa SBNDb N0 R0; lia|]); apply Forall_nil ]) end.
  all: apply evtF_done; eapply KONT; [| exact IDR].
  all: unfold allocBC_postS; cbv zeta.
  all: lazymatch goal with |- exists id, _ => exists x end; do 17 eexists.
  all: split; [reflexivity|].
  all: split; [exact FPLE|].
  all: split; [exact MU|]. all: split; [exact WM|]. all: split; [assumption|]. all: split; [assumption|]. all: split; [exact IDR|].
  all: split; [exact HDR|].
  all: split; [unfold fill_at; exact SHL'|].
  all: split; [rewrite SG2; exact SHU'|].
  all: split; [rewrite SG2; first [exact SHPf | intros NE; exfalso; clear -NE M0; lia]|].
  all: split; [unfold fill_at; rewrite SG2; exact SHT'|].
  all: split; [exact DEPF| split; [exact PCF| exact PMF]].
Qed.
End WithDepot.
End CANSEC1.
End F_aalloc2s.
