(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: ABase.v (release lines 44-47, 79-84,
   87, 109, 135-151, 153-170; 3 names not in the release; addresses written as Symbols names), ADepot.v (release lines
   17-27, 29-31, 36-59, 70-78, 80-86, 90, 92-94, 96-104, 115-116, 118-125, 127-131, 133-136, 138-149, 151-161, 163-176,
   178-191, 193-200, 203-211, 213-219, 221-231, 233-288, 290-295, 297-305, 307-313, 315-316, 318-328, 330-333, 335-336,
   338-361; addresses written as Symbols names), ADepot_tabscan.v (release lines 21-28, 30-46, 49-51, 54-55, 57-58,
   60-68), AKitQ.v (release lines 29-58, 60-72, 75-88, 90-102, 105-110, 117-141, 143-146, 148-149, 151-152), AQConst.v
   (release lines 13-17, 19-24, 27, 29-43; addresses written as Symbols names), ARep.v (its Require, Import, Unset and
   Open Scope lines only), AFrameD.v (release lines 18-19, 21-26, 28-34, 36-44, 52-64, 66-78, 80-82), AHeapP.v (release
   lines 36-37, 39-45, 47-49, 51-52, 54-69, 71-88, 90-104, 106-115, 117-126, 128-134, 136-149, 151-152, 184-185),
   ARefill_iface.v (release lines 20-29, 31-35, 37-38, 42-43, 45-48, 51-58, 61-75, 77-93; addresses written as Symbols
   names), ARepQ.v (release lines 20, 22-26, 39-43, 45-47, 50-56, 58-64, 66-69, 71-73, 75-78, 81-85, 87-91, 96-104,
   106-109, 111-117, 119-120, 122), AFreeGeo.v (release lines 28-47, 49-56, 58-67, 70-82, 84-91, 93-97, 112-120,
   122-134), ARepQP.v (release lines 18-19, 21-26, 28-38, 40-55, 57-63, 65-70, 73-81, 83-85, 92-101, 103-113, 115-122,
   124-134, 136-142, 145-150, 152-198), AFreeRep.v (release lines 18-25, 27-35, 39, 43-47, 49-54, 56-66, 68-78, 80-81,
   83-87, 89-95, 97-105, 110-112, 116-120, 122-127, 129-133, 135-145, 147-157, 159-169, 171-172, 174-183, 185-191,
   193-200, 202-242, 247-250, 256-257, 259-268, 270-287, 289-292, 294-335, 338-339, 341-362, 364-416, 426-451, 453-477,
   479-512, 514-523, 526-556, 558-563, 565-574, 576-586, 588-597, 605-619, 621-624, 628-647), AFreeStoreK.v (release
   lines 20-25, 27-35, 55-66, 78-82, 84-86, 88-90, 92-95, 97-102, 104-109, 111-118, 120-124, 132-152, 154-173, 176-182;
   addresses written as Symbols names), F_aalloc_s.v (release lines 19-25, 27-50, 52-75, 77-89, 91-102, 104-119,
   121-146; 6 names not in the release; addresses written as Symbols names), F_acache.v (release lines 25-26, 29-39),
   F_acache2.v (release lines 24-25, 28-38; addresses written as Symbols names), F_acache3.v (release lines 19-20,
   38-42, 50-55, 62-68, 71-80, 82-89, 91-106), F_acache4.v (release lines 24-25, 28-104, 106-155, 157-207; 1 name not in
   the release; addresses written as Symbols names), F_aclass2.v (release lines 20-36), F_adepot1.v (release lines
   28-34, 40-41, 52, 54-89, 91-105, 109-115, 117-135, 137-150, 187-193, 195-217, 266-277, 279-387, 401-438, 459-461,
   463-500; addresses written as Symbols names), F_adepot.v (release lines 31-44, 46-57, 84-86, 89-135, 167, 169-347,
   350-351, 353; addresses written as Symbols names), F_aunwind.v (release lines 26-37, 39-70, 365-366, 369-380,
   382-462; 9 names not in the release; addresses written as Symbols names), F_aalloc1.v (release lines 25, 27-60,
   62-85, 87-93), F_aalloc1b.v (release lines 25-40, 42-114), F_aunwind2.v (release lines 27-28, 76-152; 9 names not in
   the release), F_extenddftf2.v (release lines 29-34, 42-93; 1 name not in the release), F_memset.v (release lines
   43-50, 187-200; 1 name not in the release; addresses written as Symbols names), F_apoison.v (release lines 30-40,
   42-49, 133-164; 1 name not in the release; addresses written as Symbols names); the modules Defaults_ShadowTac,
   Defaults_Step, Defaults_Tac and Defaults_ZBridge hold copies of the release bodies of tactic hooks, each renamed with
   _default, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ShadowTac.v (line 52),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Step.v (lines 251-257, 426-440, 620-635,
   637-661, 663-667, 768-790), projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Tac.v (lines
   904-907) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ZBridge.v (lines 313-328), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; each of these modules also has a Require of ZArithSel and a Require
   Import of the file it copies from; in the 29 modules made from release files, these sentences that the release texts
   do not have: 75 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis
   selection of ZArithSel (a Require of ZArithSel in 25 of the 29 modules); 8 Local redefinitions that set the tactic
   hooks zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in
   the Defaults_ modules of ck/C7_1.v; Proof using lines on 243 lemmas, each followed by ltac2:(PinC.pin_clear [...]),
   which clears from the proof's context the section variables that its list does not name, but not one that the goal
   depends on, nor a section Let whose hypotheses all stay; in those modules, besides the Requires of ZArithSel, 146
   Require, Import and Export sentences that the release texts do not have (56 Import sentences of modules of the merged
   ck/ files (for example Import C7_1.ABase); 47 release sentences with some of their names only; 14 Requires of
   lib/Symbols.v; 29 others (for example From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes)),
   in place of 21 of theirs; in the 29 modules made from release files, against the release texts, leaving out changes
   only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; Proof
   using lines; pin_clear steps; Local redefinitions of tactics; and Section CANSEC, Context and End CANSEC lines): 44
   new or changed proofs, in the modules F_aalloc_s, F_acache4, F_aunwind, F_aunwind2, F_extenddftf2, F_memset and
   F_apoison; 28 new or changed lemma statements, in the modules F_aalloc_s, F_acache4, F_aunwind, F_aunwind2,
   F_extenddftf2, F_memset and F_apoison; 20 other new or changed sentences, in the modules ABase, F_aalloc_s,
   F_acache3, F_acache4, F_aunwind, F_aunwind2, F_extenddftf2, F_memset and F_apoison; besides the cited lines, the
   modules with cited lines copy word for word these lines of the same release files (each release line counted once):
   274 lines of Require and Import sentences; 224 lines of Section, Variable, Variables, Hypothesis and End sentences; 9
   lines of Let definitions; 28 lines of Unset sentences; 32 lines of Open Scope sentences; 165 lines of Ltac
   definitions and Ltac redefinitions; and 5 lines of Arguments, Opaque and Transparent sentences; outside the cited
   lines, the modules with cited lines hold 40 release lines whose only change is white space (line breaks or
   indentation). *)
(* Modified by Theorem Labs, 2026-12: 46 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 27 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the tactic kind starts with kpre_free of that file, through
   the new tactic kpre, in place of its own first step; the lemmas KF_ctx, KF_t, KF_res and KF_obj start with kpre and
   name, for each written range, the hypothesis that keeps it apart (for the list's block and the global list's word,
   one for each of their two cases), with the tactics kws, kw, klst and kgl of that file. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are new. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_1.v, SHA-256
   30ae8a5501a230d57daafb3a0d141210d7573a66726440059e7f38fff8c1bb05; addresses, sizes and names are this target's;
   without its lists of instruction words, which have a file of their own; one more argument where a lemma over the
   image's end is used; modules that other files load for their statements stand in ck/C7_Iface.v now; names the joined
   files without a walk for the modules that stand there now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; tactics called by another name. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C7_1.v, SHA-256
   bd3b8888296ea188beba6d6444ea6cb86397c57a58eda10b35c8f603052e83c3; with the module paths and addresses of this target.
   *)
Set Warnings "-require-in-module".

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C8_13_generalAnd2More BothRuntimeState_general C7_1_general C78_general3And7More C7_Iface_general C8_1_general
  SymShadowAnd2More C8_Iface_general KitCore_general KitCore_general2 SFModel_generalAndF_memset_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_1_facts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Bytes_data.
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
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Module Defaults_ShadowTac.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import AFreeModelAnd4More.ShadowTac.
Ltac acc_facts_default B := assert (B : True) by exact I.
End Defaults_ShadowTac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac.
From Stdlib Require ZArith NArith List Lia Bool.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells
  RegsEquivAnd2More Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes AGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require ABase.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AsanRuntimeState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  HexScanFastAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA.
Module AKitQ.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA.
Import StepFAndExecF.StepF ITreeA.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import C8_1_general.AKitQ.
Export AsanW.KitCore.AKitQ.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma rw_hdr_to_C4 : forall m A (b0 b1 : Z) cs, 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  rw_cells asegs m A (C1 (Z_to_bv 8 b0) :: C1 (Z_to_bv 8 b1) :: C2 (Z_to_bv 64 0) :: cs) ->
  rw_cells asegs m A (C4 (Z_to_bv 64 (b0 + 256 * b1)) :: cs).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A b0 b1 cs H0 H1 H. pose proof H as [[Hwf _] _]. cbn in Hwf.
  eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes app]. rewrite le4_two_bytes by lia. reflexivity.
Qed.
Lemma rw_C4_to_hdr : forall m A (b0 b1 : Z) cs, 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  rw_cells asegs m A (C4 (Z_to_bv 64 (b0 + 256 * b1)) :: cs) ->
  rw_cells asegs m A (C1 (Z_to_bv 8 b0) :: C1 (Z_to_bv 8 b1) :: C2 (Z_to_bv 64 0) :: cs).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A b0 b1 cs H0 H1 H. pose proof H as [[Hwf _] _]. cbn in Hwf.
  eapply rw_cells_recast; [exact H| cbn; tauto| | reflexivity].
  cbn [cells_bytes cbytes app]. rewrite le4_two_bytes by lia. reflexivity.
Qed.
Lemma u64arr_snoc : forall m A ws (w : word),
  u64arr asegs m A ws -> rw_cells asegs m (A + 8 * Z.of_nat (length ws)) [C8 w] ->
  u64arr asegs m A (ws ++ [w]).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A ws w [HB HW] [[_ HB2] HW2]. cbn [cells_bytes cbytes app cells_size csize Nat.add] in HB2, HW2.
  rewrite app_nil_r in HB2. split.
  - rewrite u64s_app. cbn [u64s app]. rewrite app_nil_r. apply bytes_at_app. split; [exact HB|].
    rewrite u64s_length. replace (A + Z.of_nat (8 * length ws)) with (A + 8 * Z.of_nat (length ws)) by lia. exact HB2.
  - rewrite length_app. cbn [length]. destruct HW as (H0 & H1 & HW). destruct HW2 as (_ & H3 & HW2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_le_dec i (8 * Z.of_nat (length ws))); [apply HW; lia|].
    replace (A + i) with (A + 8 * Z.of_nat (length ws) + (i - 8 * Z.of_nat (length ws))) by lia. apply HW2. lia.
Qed.
Lemma u64arr_nil : forall m A, 0 <= A -> A <= 2^64 -> u64arr asegs m A [].
Proof using . ltac2:(PinC.pin_clear []).
  intros m A H0 H1. split.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.
Definition afree_unw (RNG : footprint) (lo : Z) (m : amem) (top : Z) (sp s0 ra : word) (trt : list Z) : Prop :=
  (exists tr, trt = bv_unsigned ra :: tr /\ uchain m top AFREE_PC (bv_unsigned sp) (bv_unsigned s0) 28%nat tr
              /\ (length tr <= 28)%nat /\ bv_unsigned sp + 16 < top /\ rng RNG lo (top - lo))
  \/ (trt = [] /\ top <= bv_unsigned sp + 16 /\ bv_unsigned sp < 2^47).
Lemma afree_unw_length : forall RNG lo m top sp s0 ra trt, afree_unw RNG lo m top sp s0 ra trt -> (length trt <= 29)%nat.
Proof using . ltac2:(PinC.pin_clear []). intros RNG lo m top sp s0 ra trt [(tr & -> & _ & L & _)|(-> & _)]; cbn; lia.
  Qed.
Lemma afree_unw_sp47 : forall RNG lo m top sp s0 ra trt, afree_unw RNG lo m top sp s0 ra trt -> top <= 2^47 -> bv_unsigned sp < 2^47.
Proof using . ltac2:(PinC.pin_clear []). intros RNG lo m top sp s0 ra trt [(tr & _ & _ & _ & B & _)|(_ & _ & B)] T; lia.
  Qed.
End CANSEC1.
End AKitQ.
Module AFrameD.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import C7_Iface.ABase.
Import AsanRuntimeState.ARep.
Import C7_Iface.ARep.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_1_general.AFrameD.
Section CANSEC1.
Context {rc : runConstT}.
Lemma junk_frameD : forall W m m' A n, junk_at m A n -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> junk_at m' A n.
Proof using . ltac2:(PinC.pin_clear []).
  intros W m m' A n [bs H] MU D. exists bs.
  pose proof H as H0. destruct H0 as [[[L _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in L, B1, W1.
  destruct (Z.lt_ge_cases 0 n).
  - eapply rw_cells_transportD; [exact H | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - assert (bs = []) as -> by (destruct bs; [reflexivity| cbn in L; lia]).
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
Lemma fill_frameD : forall W m m' A n v, fill_at m A n v -> munch W m m' ->
  (0 < n -> disjoint_from W A n) -> fill_at m' A n v.
Proof using . ltac2:(PinC.pin_clear []).
  intros W m m' A n v H MU D. unfold fill_at in *.
  destruct (Z.lt_ge_cases 0 n).
  - eapply rw_cells_transportD; [exact H | exact MU |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - pose proof H as HH. destruct HH as [[[L _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in L, B1, W1.
    replace (Z.to_nat n) with 0%nat in * by lia. cbn [repeat] in *.
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
Lemma cells_frameD : forall W m m' A cs, rw_cells asegs m A cs -> munch W m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells asegs m' A cs.
Proof using . ltac2:(PinC.pin_clear []). intros. eapply rw_cells_transportD; eauto. Qed.
End CANSEC1.
End AFrameD.
From Stdlib Require Permutation.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  MonadFAndAProto.
Module ARefill_iface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr ITree
  Nodes
  Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
  C8_13_generalAnd2More.AsanRuntimeState_general.ARep AsanRuntimeState.ARep.
Import KitCore_general2.ARep C7_Iface.ARep.
Import AsanRuntimeState.ALayout AsanRuntimeState.AHeapP.
Import C7_Iface.AHeapP.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Export AsanW.KitCore.ARefill_iface.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import C8_1_general.ARefill_iface.
Notation AREFILL_STACK := 1536 (only parsing).
Notation arefill_W L st c sp :=
  ([(sp - AREFILL_STACK, sp);
    (al_t L + 208, al_t L + 3168);
    (AINSTANCE, AINSTANCE + 728);
    (aregion_info L c, aregion_info L c + 128);
    (aregion L c + c_mapped_user (get_cls st c), aregion L c + K_REGION);
    (shad (aregion L c + c_mapped_user (get_cls st c)), shad (aregion L c) + shlen K_REGION)]%Z) (only parsing).
Section CANSEC2.
Context {rc : runConstT}.
Definition refill_ret (H : aholes) (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (st : astate) (X : aconc) (c lo : Z) (m : amem)
    (st_r : astate) (X' : aconc) (RNG' : footprint) (ms' : machine_state) : Prop :=
  fp_le RNG RNG' /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch (arefill_W L st c (bv_unsigned sp)) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ AREP H L st_r X' m' /\ arng L RNG' st_r
    /\ a_cinit st_r = true /\ c_count (get_cls st_r c) = max_count st_r c / 2 /\ 0 < max_count st_r c / 2
    /\ x_busy X' = x_busy X /\ (forall c', c' <> c -> x_cls X' c' = x_cls X c')
    /\ a_live st_r = a_live st /\ a_next st_r = a_next st /\ a_qloc st_r = a_qloc st /\ a_qloc_bytes st_r = a_qloc_bytes st
    /\ a_qglob st_r = a_qglob st /\ a_qglob_bytes st_r = a_qglob_bytes st /\ a_nsec st_r = a_nsec st /\ a_nres st_r = a_nres st
    /\ (forall c', c' <> c -> get_cls st_r c' = get_cls st c').
Definition refill_stmt (H : aholes) : Prop :=
  forall {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
         (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (X : aconc) (c lo : Z),
  alayout_ok L -> arng L RNG st -> AREP H L st X m ->
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - AREFILL_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 (al_t L + 208) -> a1 = Z_to_bv 64 (acache_addr L c) -> a2 = Z_to_bv 64 AINSTANCE -> a3 = Z_to_bv 64 c ->
  1 <= c < K_NUM_CLASSES -> c_count (get_cls st c) = 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  (forall st_r X' RNG' ms', refill_ret H L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st X c lo m st_r X' RNG' ms' ->
     implS asegs RNG' (aembed ATOP (k (apop c st_r) true)) (epostF Q) ms') ->
  implS asegs RNG (aembed ATOP (cache_refill_tree st c k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64
              Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m)
              fc None m (seg_rom asegs)).
End CANSEC2.
End ARefill_iface.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.

Module AFreeGeo.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr ITree
  Nodes
  Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import C7_Iface.ABase.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
  C8_13_generalAnd2More.AsanRuntimeState_general.ARep AsanRuntimeState.ARep.
Import KitCore_general2.ARep C7_Iface.ARep.
Import AsanRuntimeState.ARepQ.
Import C7_Iface.AQConst C7_Iface.ARepQ.
Import KitCore_general.ARepFrame C8_13_generalAnd2More.AsanRuntimeState_general.ARepFrame
  AsanRuntimeState.ARepFrame AsanRuntimeState.ALayout AsanRuntimeState.AHeapP.
Import C7_Iface.AHeapP.
Import AFreeModelAnd4More.AModelFacts.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Section Slot.
Variables (L : alayout) (st : astate) (X : aconc) (c k : Z).
Hypothesis ALO : alayout_ok L.
Hypothesis WF : awf L st X.
Hypothesis HC : 1 <= c < K_NUM_CLASSES.
Hypothesis KR : 0 <= k < ndist st c.
Let S := size_of_class c.
Let AB := aslot_addr L c k.
Local Abbreviation slot_geo := (ltac:(let T := type of (C7_1_facts.AFreeGeo.slot_geo (rc:=rc) L st X c k ALO WF HC KR)
  in let T := eval fold S AB in T in exact (C7_1_facts.AFreeGeo.slot_geo (rc:=rc) L st X c k ALO WF HC KR : T))).
Lemma slot_rng : forall RNG, arng L RNG st -> rng RNG AB S /\ rng RNG (shad AB) (shlen S).
Proof using rc L st X c k ALO WF HC KR. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @c; @k; @ALO; @WF; @HC; @KR]).
  intros RNG (_ & _ & _ & _ & _ & _ & _ & _ & _ & RC & _). destruct (RC c HC) as (R1 & R2 & _).
  pose proof slot_geo as (S1 & S2 & AL & G1 & G2 & G3 & G4 & _ & _ & _ & _ & R8 & M8).
  split.
  - eapply rng_sub; [exact R1| lia| lia].
  - eapply rng_sub; [exact R2| |].
    + rewrite !shad_div. generalize G1 R8. clear. intros. Z.div_mod_to_equations. lia.
    + rewrite !shad_div, !shlen_div. generalize G1 G2 G3 R8 M8 S1. clear. intros. Z.div_mod_to_equations. lia.
Qed.
End Slot.
Local Abbreviation slot_geo := (C7_1_facts.AFreeGeo.slot_geo (rc:=rc)).
Lemma slots_sep_any : forall L st X c1 k1 c2 k2,
  alayout_ok L -> awf L st X -> 1 <= c1 < K_NUM_CLASSES -> 1 <= c2 < K_NUM_CLASSES ->
  0 <= k1 < ndist st c1 -> 0 <= k2 < ndist st c2 -> (c1 <> c2 \/ k1 <> k2) ->
  aslot_addr L c1 k1 + size_of_class c1 <= aslot_addr L c2 k2 \/ aslot_addr L c2 k2 + size_of_class c2 <= aslot_addr L c1 k1.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @ALO; @WF]).
  intros L st X c1 k1 c2 k2 ALO WF H1 H2 K1 K2 NE.
  pose proof (slot_geo L st X c1 k1 ALO WF H1 K1) as (S1 & _ & _ & G1 & G2 & G3 & G4 & _).
  pose proof (slot_geo L st X c2 k2 ALO WF H2 K2) as (T1 & _ & _ & F1 & F2 & F3 & F4 & _).
  destruct (Z.eq_dec c1 c2) as [<-|NC].
  - apply (slots_disjoint L c1 k1 k2); lia.
  - generalize S1 G1 G2 G3 G4 T1 F1 F2 F3 F4 NC. clear. unfold aregion, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296.
    intros. destruct (Z.lt_ge_cases c1 c2); [left| right]; lia.
Qed.
Section Chunk.
Variables (L : alayout) (st : astate) (X : aconc) (c k n : Z).
Hypothesis ALO : alayout_ok L.
Hypothesis WF : awf L st X.
Hypothesis HC : 1 <= c < K_NUM_CLASSES.
Hypothesis KR : 0 <= k < ndist st c.
Hypothesis N0 : 0 <= n.
Hypothesis FIT : rounded_size n + rz_size n <= size_of_class c.
Let S := size_of_class c.
Let AB := aslot_addr L c k.
Let UB := AB + rz_size n.
Let hm := UB - 16.
End Chunk.
End CANSEC1.
End AFreeGeo.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AKit.
Module ARepQP.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr ITree
  Nodes
  Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import C8_13_generalAnd2More.AsanRuntimeState_general.ARep AsanRuntimeState.ARep.
Import C7_Iface.ARep.
Import BothRuntimeState_general.ARepQ AsanRuntimeState.ARepQ.
Import C7_Iface.AQConst C8_Iface_general.AQConst C8_Iface_general.ARepQ C7_Iface_general.AQConst C7_Iface_general.ARepQ
  C7_Iface.ARepQ.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame AsanRuntimeState.ARepFrame
  BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP
  AsanRuntimeState.AHeapP.
Import C7_Iface.AHeapP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_1_general.ARepQP C7_1_general.ARepQP.
Section CANSEC1.
Context {rc : runConstT}.
Lemma abatches_to_app : forall L m bs1 qs1 bs2 qs2 nxt, length qs1 = length bs1 ->
  abatches_to L m (bs1 ++ bs2) (qs1 ++ qs2) nxt <-> abatches_to L m bs1 qs1 (hd nxt (qaddrs L qs2)) /\ abatches_to L m bs2 qs2 nxt.
Proof using . ltac2:(PinC.pin_clear [@L]).
  induction bs1 as [|b bs1 IH]; intros [|q qs1] bs2 qs2 nxt LEN; cbn in *; try lia; [tauto|].
  rewrite IH by lia. rewrite qaddrs_app.
  assert (E : hd nxt (qaddrs L qs1 ++ qaddrs L qs2) = hd (hd nxt (qaddrs L qs2)) (qaddrs L qs1)).
  { destruct qs1; cbn; reflexivity. }
  rewrite E. tauto.
Qed.
Section Frames.
Variables (L : alayout) (W : list (Z * Z)) (m m' : amem).
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono asegs m m'.
Lemma abatch_cells_frame : forall b q nx,
  abatch_cells L m b q nx -> disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES -> abatch_cells L m' b q nx.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros b q nx (H1 & H2 & H3 & H4 & H5 & H6) D. unfold abatch_cells. cbv zeta. unfold Q_BATCH_BYTES, Q_BATCH in *.
  split; [| split; [| split; [| split; [exact H4| split; [exact H5| exact H6]]]]].
  - eapply cells_frame; [exact H1 | exact MU | exact WM |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D| lia| lia| lia].
  - eapply u64arr_frame; [exact H2 | exact MU | exact WM |]. rewrite length_map, qhdrs_length by exact H5. rewrite <- H4.
    eapply disjoint_from_sub; [exact D| lia| lia| lia].
  - eapply junk_frame; [exact H3 | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D| lia| lia| lia].
Qed.
Lemma abatches_to_frame : forall bs qs nxt,
  abatches_to L m bs qs nxt -> (forall q, In q qs -> disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) -> abatches_to L m' bs qs nxt.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  induction bs as [|b bs IH]; intros [|q qs] nxt AB D; cbn in *; try tauto.
  destruct AB as [AC AB]. split.
  - eapply abatch_cells_frame; [exact AC| apply D; left; reflexivity].
  - apply IH; [exact AB|]. intros q' Hq'. apply D. right. exact Hq'.
Qed.
Lemma abatches_frame : forall bs qs,
  abatches L m bs qs -> (forall q, In q qs -> disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) -> abatches L m' bs qs.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]). intros. eapply abatches_to_frame;
  eassumption. Qed.
Lemma aqcache_frame : forall C bs qs bytes,
  aqcache L m C bs qs bytes -> disjoint_from W C 32 ->
  (forall q, In q qs -> disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) -> aqcache L m' C bs qs bytes.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros C bs qs bytes [QC AB] D DB. split.
  - eapply cells_frame; [exact QC | exact MU | exact WM | exact D].
  - eapply abatches_frame; [exact AB | exact DB].
Qed.
Lemma aintal_frame : forall ia,
  aintal ia m -> disjoint_from W AIA_FLAG 4 -> disjoint_from W AIA_BASE AIA_SIZE -> aintal ia m'.
Proof using W m m' MU WM. ltac2:(PinC.pin_clear [@W; @m; @m'; @MU; @WM]).
  intros ia (F & S & Z0) DF DB. unfold AIA_FLAG, AIA_BASE, AIA_SIZE, AIA_MAP1, AIA_MAP1_LEN in *. split; [| split].
  - eapply cells_frame; [exact F | exact MU | exact WM | exact DF].
  - eapply stk_transport_disjoint; [exact S | exact MU | exact WM |]. exact DB.
  - intros Hia j Hj. eapply bytes_at_agree; [exact (Z0 Hia j Hj)|].
    intros i Hi. apply MU. rewrite length_le8 in Hi. unfold AIA_MAP1, AIA_MAP1_LEN in *. cbn in Hj.
    rewrite wa_unsigned by lia.
    eapply disjoint_outside; [exact DB| lia].
Qed.
Lemma aquar_glob_const_frame :
  aquar_glob_const m -> disjoint_from W AQ_MAX 24 -> disjoint_from W AQ_MUTEX 4 -> aquar_glob_const m'.
Proof using W m m' MU WM. ltac2:(PinC.pin_clear [@W; @m; @m'; @MU; @WM]).
  intros [A B] D1 D2. split.
  - eapply cells_frame; [exact A | exact MU | exact WM | exact D1].
  - eapply cells_frame; [exact B | exact MU | exact WM | exact D2].
Qed.
End Frames.
Theorem AQUAR_frame_at : forall L st st' X X' Q m m' W,
  AQUAR_at L st X Q m -> munch W m m' -> wmono asegs m m' -> quar_untouched L X W -> quar_same st st' X X' ->
  AQUAR_at L st' X' Q m'.
Proof using . ltac2:(PinC.pin_clear [@L; @m; @m'; @W; @MU; @WM]).
  intros L st st' X X' Q m m' W (GC & TC & GL & IA & CP & NUM) MU WM UT (E1 & E2 & E3 & E4 & E5 & FW & BW).
  unfold AQUAR_at. rewrite E1, E2, E3, E4.
  assert (DT : disjoint_from W (aq_tcache L) 32).
  { apply disjoint_from_Forall. eapply Forall_impl; [| exact UT]. intros iv (A & _). unfold aq_tcache. cbn in A |- *. lia. }
  assert (DG : disjoint_from W AQ_MAX 24 /\ disjoint_from W AQ_MUTEX 4 /\ disjoint_from W AQ_GCACHE 32).
  { unfold AQ_MAX, AQ_MUTEX, AQ_GCACHE, AINSTANCE in *.
    repeat split; apply disjoint_from_Forall; eapply Forall_impl; try exact UT; intros iv (_ & A & _); unfold AINSTANCE in A; cbn in A |- *; lia. }
  destruct DG as (DG1 & DG2 & DG3).
  assert (DI1 : disjoint_from W AIA_FLAG 4 /\ disjoint_from W AIA_BASE AIA_SIZE).
  { unfold AIA_FLAG, AIA_BASE, AIA_SIZE in *.
    split; apply disjoint_from_Forall; eapply Forall_impl; try exact UT; intros iv (_ & _ & A & B & _); cbn in A, B |- *; lia. }
  destruct DI1 as [DF DB].
  assert (DQ : forall q, In q (q_loc Q ++ q_glob Q) -> disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES).
  { intros q Hq. destruct (qcoupled_bslot_busy L st X Q q CP Hq) as (b & Hb & Sb & Cb & Kb).
    apply disjoint_from_Forall. eapply Forall_impl; [| exact UT]. intros iv (_ & _ & _ & _ & A).
    specialize (A b Hb). rewrite Sb in A. unfold xb_alloc in A. rewrite Cb, Kb, size_of_class_24 in A.
    unfold abatch_addr, Q_BATCH_BYTES. cbn. exact A. }
  split; [| split; [| split; [| split; [| split]]]].
  - eapply aquar_glob_const_frame; eassumption.
  - eapply aqcache_frame; [exact MU | exact WM | exact TC | exact DT |]. intros q Hq. apply DQ. apply in_app_iff. left. exact Hq.
  - eapply aqcache_frame; [exact MU | exact WM | exact GL | exact DG3 |]. intros q Hq. apply DQ. apply in_app_iff. right. exact Hq.
  - eapply aintal_frame; eassumption.
  -
    destruct CP as (LN1 & LN2 & OK & ND1 & ND2 & BS & PS & NN).
    unfold qcoupled. cbv zeta. rewrite E1, E3.
    split; [exact LN1|]. split; [exact LN2|]. split.
    { eapply Forall_impl; [| exact OK]. intros [ch k] HOK. unfold qentry_ok in *. cbn [fst snd] in *.
      destruct ch as [c n | mb ms n]; [| exact I]. destruct HOK as (b1 & ctx & Hin). exists b1, ctx.
      specialize (FW _ Hin). cbn in FW. exact FW. }
    split; [exact ND1|]. split; [exact ND2|]. split.
    { intros k. rewrite (BS k). split; intros (b & Hb & Sb & R); exists b; (split; [| split; [exact Sb| exact R]]).
      - specialize (FW b Hb). rewrite Sb in FW. exact FW.
      - specialize (BW b Hb). rewrite Sb in BW. exact BW. }
    split; [| exact NN].
    intros c k. rewrite (PS c k). split; intros (b & Hb & Sb & R); exists b; (split; [| split; [exact Sb| exact R]]).
    + specialize (FW b Hb). rewrite Sb in FW. exact FW.
    + specialize (BW b Hb). rewrite Sb in BW. exact BW.
  - unfold qnum in *. rewrite E1, E2, E3, E4. exact NUM.
Qed.
Theorem AQUAR_frame : forall L st st' X X' m m' W,
  AQUAR L st X m -> munch W m m' -> wmono asegs m m' -> quar_untouched L X W -> quar_same st st' X X' ->
  AQUAR L st' X' m'.
Proof using . ltac2:(PinC.pin_clear [@L; @m; @m'; @W; @MU; @WM]). intros L st st' X X' m m' W [Q AQ] MU WM UT QS. exists
  Q. exact (AQUAR_frame_at L st st' X X' Q m m' W AQ MU WM UT QS). Qed.
End CANSEC1.
End ARepQP.
From Stdlib Require Sorting.Permutation.

Module AFreeRep.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr ITree
  Nodes
  Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import C7_Iface.ABase.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
  C8_13_generalAnd2More.AsanRuntimeState_general.ARep AsanRuntimeState.ARep.
Import C7_Iface.ARep.
Import BothRuntimeState_general.ARepQ AsanRuntimeState.ARepQ.
Import C7_Iface.AQConst C8_Iface_general.ARepQ C7_Iface.ARepQ.
Import AsanRuntimeState.ARepFrame AsanRuntimeState.ARepKit AsanRuntimeState.AHeapP.
Import C7_Iface.AHeapP.
Import AFreeModelAnd4More.AFreeModel.
Import C7_1.ARepQP.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_1_general.AFreeRep C8_1_general.AFreeRep_2.
Section CANSEC1.
Context {rc : runConstT}.
Section BusyG.
Variables (L : alayout) (st : astate) (X : aconc) (s0 : bstate) (c k n b1 ctx : Z) (l1 l2 : list xbusy).
  Definition bany := C8_1_general.AFreeRep.bany s0 c k n b1 ctx.
Hypothesis XB : x_busy X = l1 ++ bany :: l2.
Hypothesis WF : awf L st X.
End BusyG.
Section Quar.
Variables (L : alayout) (st : astate) (X : aconc) (p : aptr) (c k n b1 ctx : Z) (l1 l2 : list xbusy).
  Definition bfreed := C8_1_general.AFreeRep.bfreed p c k n b1 ctx.
Hypothesis XB : x_busy X = l1 ++ bfreed :: l2.
Hypothesis WF : awf L st X.
End Quar.
Section Batch.
Variables (L : alayout) (st : astate) (X : aconc) (k24 cnt : Z).
Local Abbreviation xbatch := (C8_1_general.AFreeRep.xbatch X k24).
Hypothesis WF : awf L st X.
Hypothesis CNT : c_count (get_cls st K_BATCH_CLASS) = cnt.
Hypothesis POS : 0 < cnt.
Hypothesis NK : nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (cnt - 1)) = Some k24.
Local Abbreviation cache24_split := (C7_1_general.AFreeRep.cache24_split (rc:=rc) L st X k24 cnt WF CNT POS NK).
Local Abbreviation k24_not_busy := (C7_1_general.AFreeRep.k24_not_busy (rc:=rc) L st X k24 cnt WF CNT POS NK).
Local Abbreviation busy_slots_xbatch := (C7_1_general.AFreeRep.busy_slots_xbatch (rc:=rc) L st X k24 cnt WF NK).
Local Abbreviation In_xbatch := (C8_1_general.AFreeRep.In_xbatch X k24).
Lemma awf_xbatch : forall s,
  a_space_beg s = a_space_beg st -> a_ptr_array s = a_ptr_array st -> a_cinit s = a_cinit st ->
  a_live s = a_live st -> a_next s = a_next st ->
  (forall c', c' <> K_BATCH_CLASS -> get_cls s c' = get_cls st c') ->
  get_cls s K_BATCH_CLASS = cls_set_count (cnt - 1) (get_cls st K_BATCH_CLASS) ->
  awf L s xbatch.
Proof using rc L st X k24 cnt WF CNT POS NK. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @k24; @cnt; @WF; @CNT; @POS;
  @NK]).
  intros s E1 E2 E3 E5 E6 GC G24.
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  destruct cache24_split as [C LRL]. destruct k24_not_busy as (NB & KR & NF & NC).
  assert (MC : forall c', max_count s c' = max_count st c') by (intros c'; unfold max_count; rewrite E3; reflexivity).
  assert (ND24 : ndist s K_BATCH_CLASS = ndist st K_BATCH_CLASS) by (unfold ndist; rewrite G24; reflexivity).
  assert (NDo : forall c', c' <> K_BATCH_CLASS -> ndist s c' = ndist st c') by (intros c' NE; unfold ndist; rewrite (GC c' NE); reflexivity).
  unfold awf. rewrite E1, E2, E5, E6.
  split; [exact SBE|]. split; [exact PAE|]. split; [exact SAL|]. split; [exact SLO|]. split; [exact SHI|].
  split.
  { intros c' HC'. rewrite MC, busy_slots_xbatch. unfold xbatch. cbn [x_cls].
    destruct (Z.eqb_spec c' K_BATCH_CLASS) as [->|NE].
    - rewrite Z.eqb_refl, G24, ND24. cbn [xc_free xc_cache c_allocated_user c_mapped_user c_num_freed c_mapped_free_array c_count cls_set_count app].
      destruct (PERC K_BATCH_CLASS K24) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & LENF & LENC & CNTB & ND & RANGE).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|].
      split; [exact LENF|]. split; [exact LRL|]. split; [rewrite CNT in CNTB; lia|].
      rewrite C in ND, RANGE. split.
      + eapply Permutation_NoDup'; [| exact ND]. rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_head.
        cbn [app]. apply Permutation_refl.
      + intros k0 Hk. apply RANGE. rewrite <- ?app_assoc. rewrite <- ?app_assoc in Hk. cbn [app] in *. exact Hk.
    - destruct (Z.eqb_spec K_BATCH_CLASS c') as [E|_]; [congruence|]. cbn [app]. rewrite (GC c' NE), (NDo c' NE). exact (PERC c' HC'). }
  split.
  { intros c' HC'. rewrite GC; [exact (OUTC c' HC')|]. intros ->. exact (HC' K24). }
  split.
  { intros y Hy. apply In_xbatch in Hy. destruct Hy as [-> | Hy].
    - cbn. split; [exact K24| reflexivity].
    - exact (BUSY y Hy). }
  split.
  { intros p' c' n' H. destruct (LIVE p' c' n' H) as (y & Hy & R). exists y. split; [apply In_xbatch; right; exact Hy| exact R]. }
  split; [exact FRESH|].
  intros y1 y2 H1 H2 EQ [p' S1]. apply In_xbatch in H1. apply In_xbatch in H2.
  destruct H1 as [-> |H1]; destruct H2 as [-> |H2]; try reflexivity.
  - exfalso. cbn in S1. discriminate.
  - exfalso. rewrite S1 in EQ. cbn in EQ. discriminate.
  - apply UNIQ; [exact H1| exact H2| exact EQ| exists p'; exact S1].
Qed.
End Batch.
Section QUpdates.
Variables (L : alayout) (st : astate) (X : aconc) (Q : qconc) (p : aptr) (c k n b1 ctx : Z) (l1 l2 : list xbusy).
Let ch := CPrim c n.
Let X1 := xquar X c k n b1 ctx l1 l2.
Hypothesis XB : x_busy X = l1 ++ bfreed p c k n b1 ctx :: l2.
Hypothesis WF : awf L st X.
Hypothesis CP : qcoupled L st X Q.
End QUpdates.
Section Blocks.
Variables (L : alayout) (st : astate) (X : aconc) (p : aptr) (c k n b1 ctx : Z) (l1 l2 : list xbusy).
Let X1 := xquar X c k n b1 ctx l1 l2.
Hypothesis XB : x_busy X = l1 ++ bfreed p c k n b1 ctx :: l2.
Hypothesis WF : awf L st X.
Lemma ablocks_free : forall LB st' X', (forall y, In y (l1 ++ l2) -> In y (x_busy X')) ->
  a_live st' = delete p (a_live st) ->
  ablocks L st X LB -> ablocks L st' X' (lb_remove p LB).
Proof using rc L st X p c k n b1 ctx l1 l2 XB. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx; @l1;
  @l2; @XB]).
  intros LB st' X' INCL EL (BH & BF & NDI & NDL). split; [| split; [| split]].
  - intros p' A n' Hin. apply In_lb_remove in Hin. destruct Hin as [Hin NE]. cbn in NE.
    destruct (BH p' A n' Hin) as [(y & Hy & Sy & R)|(mb & ms & Lp & R)].
    + apply (In_X X p c k n b1 ctx l1 l2 XB) in Hy.
      destruct Hy as [Hy| ->]; [| cbn in Sy; exfalso; apply NE; congruence].
      left. exists y. split; [apply INCL; exact Hy|]. split; [exact Sy| exact R].
    + right. exists mb, ms. split; [| exact R]. rewrite EL, lookup_delete_ne; [exact Lp| congruence].
  - intros cls A n' Hin. apply In_lb_remove in Hin. destruct Hin as [Hin _]. exact (BF cls A n' Hin).
  - rewrite hb_ids_lb_remove. apply List.NoDup_filter. exact NDI.
  - apply NoDup_lb_remove. exact NDL.
Qed.
Lemma ablocks_xquar : forall LB st', a_live st' = delete p (a_live st) -> ablocks L st X LB -> ablocks L st' X1 (lb_remove p LB).
Proof using rc L st X p c k n b1 ctx l1 l2 XB. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx; @l1;
  @l2; @XB; @X1]). intros LB st' EL. apply ablocks_free; [| exact EL]. intros y Hy. subst X1. apply In_xquar. left.
  exact Hy. Qed.
Lemma ablocks_xbatch : forall LB st' k24, a_live st' = delete p (a_live st) -> ablocks L st X LB -> ablocks L st' (xbatch X1 k24) (lb_remove p LB).
Proof using rc L st X p c k n b1 ctx l1 l2 XB. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx; @l1;
  @l2; @XB; @k24; @X1]). intros LB st' k24 EL. apply ablocks_free; [| exact EL]. intros y Hy. apply In_xbatch. right.
  subst X1. apply In_xquar. left. exact Hy. Qed.
End Blocks.
End CANSEC1.
End AFreeRep.
Module AFreeStoreK.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr Tac
  ITree
  Nodes Decode InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA.
Import StepFAndExecF.ExecF ITreeA StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import AsanRuntimeState.ADepot_iface BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
  C8_13_generalAnd2More.AsanRuntimeState_general.ARep
  AsanRuntimeState.ARep.
Import KitCore_general2.ARep C7_Iface.ARep.
Import AsanRuntimeState.ARepQ.
Import C7_Iface.AQConst C7_Iface.ARepQ.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame AsanRuntimeState.ARepFrame
  AsanRuntimeState.ARepKit.
Import C8_1_general.AFreeRep C7_1.AFreeRep C8_Iface_general.AQConst C7_Iface.AQConst.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require Import CellLia.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation Wf sp t UB gq nodes store lst eb gl :=
  ([(sp - 4096, sp); (Symbols.Asan.s__ZN6__asanL8instanceE_p370, Symbols.Asan.s__ZN6__asanL8instanceE_p398);
    (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE, 0x15abb0);
    (Symbols.Asan.s__ZN11__sanitizerL30internal_allocator_initializedE, Symbols.Asan.Sec.s_bss_p9314c); (ADEPOT_LO,
    ADEPOT_HI);
    (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792); (t + 2800, t + 3169);
    (UB - 16, UB + 8); (shad UB, shad UB + gq);
    (nodes, nodes + 1048576); (store, store + 8388608);
    (lst, lst + qsz lst); (eb, eb + 8192); (gl, gl + 8)]%Z) (only parsing).
Import C78_general3And7More.C7_4_general3.F_afree_front.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= 65536 + k * 18446744073709551616 /\ 6807552 * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma ablk_int {rc : runConstT} : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ 6807552 <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Ltac band_int H :=
  let k := fresh "k" H in let A := fresh "KA" H in let B := fresh "KB" H in let C := fresh "KC" H in let D := fresh "KD" H in
  let G1 := fresh "G" in let G2 := fresh "G" in
  lazymatch type of H with
  | sclr ?a ?n =>
      assert (G1 : 0 <= a) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia); assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (sclr_int a n H G1 G2) as (k & A & B & C); clear G1 G2
  | iclr ?a ?n =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | 4096 <= ?a /\ (?a + ?n <= _ \/ _ <= ?a) =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | ablk ?lo ?hi => let E := fresh "KE" H in destruct (ablk_int lo hi H) as (k & A & B & E & C & D)
  end.
Import C8_1_general.AFreeStoreK.
Section CANSEC1.
Context {rc : runConstT}.
Section Kinds.
Variables (sp t AB S UB gq nodes store res ctx lo grz ssz lst eb gl : Z).
Definition kfactsF : Prop :=
     (ATOP <= lo /\ lo <= sp - 4096)
  /\ (sclr t 4096 /\ iclr t 4096 /\ 4096 <= t /\ t + 4096 <= ATOP)
  /\ (17594333495296 <= res /\ res + 137439023104 <= ATOP)
  /\ (res + 4096 <= AB /\ AB + S <= res + 137439023104 /\ AB + 16 <= UB /\ UB + 8 <= AB + S)
  /\ (2201439137792 <= shad AB /\ shad UB = shad AB + grz /\ 2 <= grz /\ 1 <= gq /\ shad UB + gq <= shad AB + ssz
      /\ shad AB + ssz <= 17594333495296)
  /\ (sclr nodes 1048576 /\ 6807552 <= nodes /\ nodes + 1048576 <= ATOP /\ sclr store 8388608 /\ 6807552 <= store /\ store + 8388608 <= ATOP)
  /\ (sclr ctx 65536 /\ 6807552 <= ctx /\ ctx + 65536 <= ATOP)
  /\ ((lst = 0 /\ qsz lst = 8) \/ (res + 4096 <= lst /\ lst + 8192 <= res + 137439023104 /\ qsz lst = 8192))
  /\ (res + 4096 <= eb /\ eb + 8192 <= res + 137439023104)
  /\ (gl = 0 \/ (res + 4096 <= gl /\ gl + 8192 <= res + 137439023104)).
Hypothesis KF : kfactsF.
Ltac kpre := kpre_free KF kfactsF AIMG_HI ltac:(fun H => band_int H).
Ltac kind := kpre; repeat (split; [klia|]); first [klia | exact I].
Lemma KF_img : forall A k, 0x10000 <= A -> 0 <= k ->
  (A + k <= ADEPOT_LO /\ (A + k <= Symbols.Asan.s__ZN6__asanL8instanceE_p370 \/
    Symbols.Asan.s__ZN6__asanL8instanceE_p398 <= A) /\ (A + k <=
    Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE \/ 0x15abb0 <= A) /\ (A + k <=
    Symbols.Asan.s__ZN11__sanitizerL30internal_allocator_initializedE \/ Symbols.Asan.Sec.s_bss_p9314c <= A))
  \/ (ADEPOT_HI <= A /\ A + k <= AIMG_HI) ->
  disjoint_from (Wf sp t UB gq nodes store lst eb gl) A k.
Proof using rc sp t AB S UB gq nodes store res ctx lo grz ssz lst eb gl KF. ltac2:(PinC.pin_clear [@rc; @sp; @t; @AB;
  @S; @UB; @gq; @nodes; @store; @res; @ctx; @lo; @grz; @ssz; @lst; @eb; @gl; @KF]). intros. kind. Qed.
Lemma KF_low : forall A k, 2147450880 <= A -> A + k <= 2148301824 -> 0 <= k ->
  disjoint_from (Wf sp t UB gq nodes store lst eb gl) A k.
Proof using rc sp t AB S UB gq nodes store res ctx lo grz ssz lst eb gl KF. ltac2:(PinC.pin_clear [@rc; @sp; @t; @AB;
  @S; @UB; @gq; @nodes; @store; @res; @ctx; @lo; @grz; @ssz; @lst; @eb; @gl; @KF]). intros. kind. Qed.
Lemma KF_hi : forall A k, sp <= A -> 0 <= k ->
  disjoint_from (Wf sp t UB gq nodes store lst eb gl) A k.
Proof using rc sp t AB S UB gq nodes store res ctx lo grz ssz lst eb gl KF. ltac2:(PinC.pin_clear [@rc; @sp; @t; @AB;
  @S; @UB; @gq; @nodes; @store; @res; @ctx; @lo; @grz; @ssz; @lst; @eb; @gl; @KF]). intros. kind. Qed.
Lemma KF_shad : forall A k, 2147446784 <= A -> A + k <= 17594333495296 -> 0 <= k ->
  (A + k <= shad UB \/ shad UB + gq <= A) ->
  disjoint_from (Wf sp t UB gq nodes store lst eb gl) A k.
Proof using rc sp t AB S UB gq nodes store res ctx lo grz ssz lst eb gl KF. ltac2:(PinC.pin_clear [@rc; @sp; @t; @AB;
  @S; @UB; @gq; @nodes; @store; @res; @ctx; @lo; @grz; @ssz; @lst; @eb; @gl; @KF]). intros. kind. Qed.
Lemma KF_ctx :
  (ctx + 65536 <= t \/ t + 4096 <= ctx) -> (ctx + 65536 <= res \/ res + 137439023104 <= ctx) ->
  (ctx + 65536 <= nodes \/ nodes + 1048576 <= ctx) -> (ctx + 65536 <= store \/ store + 8388608 <= ctx) ->
  forall A k, ctx <= A -> A + k <= ctx + 65536 -> 0 <= k ->
  disjoint_from (Wf sp t UB gq nodes store lst eb gl) A k.
Proof using rc sp t AB S UB gq nodes store res ctx lo grz ssz lst eb gl KF. ltac2:(PinC.pin_clear [@rc; @sp; @t; @AB;
  @S; @UB; @gq; @nodes; @store; @res; @ctx; @lo; @grz; @ssz; @lst; @eb; @gl; @KF]).
  (* Wf: stack; 4 in the image's data; 4 in the thread; UB - 16 to UB + 8; UB's shadow; nodes; store *)
  intros D1 D2 D3 D4 A k H1 H2 H3. kpre. kws (H1, H1, H1, H1, H1, D1, D1, D1, D1, D2, H1, D3, D4).
  split; [klst F_lst H1 D2|]. split; [kw D2|]. split; [kgl F_gl H1 D2|]. exact I.
Qed.
Lemma KF_t :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (t + 4096 <= nodes \/ nodes + 1048576 <= t) -> (t + 4096 <= store \/ store + 8388608 <= t) ->
  forall A k, t <= A -> A + k <= t + 4096 -> 0 <= k ->
  (A + k <= t + 80 \/ t + 112 <= A) -> (A + k <= t + 2128 \/ t + 2132 <= A) -> (A + k <= t + 2784 \/ t + 2792 <= A) -> (A + k <= t + 2800 \/ t + 3169 <= A) ->
  disjoint_from (Wf sp t UB gq nodes store lst eb gl) A k.
Proof using rc sp t AB S UB gq nodes store res ctx lo grz ssz lst eb gl KF. ltac2:(PinC.pin_clear [@rc; @sp; @t; @AB;
  @S; @UB; @gq; @nodes; @store; @res; @ctx; @lo; @grz; @ssz; @lst; @eb; @gl; @KF]).
  (* Wf: stack; 4 in the image's data; 4 in the thread; UB - 16 to UB + 8; UB's shadow; nodes; store *)
  intros D1 D2 D3 A k H1 H2 H3 D4 D5 D6 D7. kpre. kws (H1, H1, H1, H1, H1, D4, D5, D6, D7, D1, H1, D2, D3).
  split; [klst F_lst H1 D1|]. split; [kw D1|]. split; [kgl F_gl H1 D1|]. exact I.
Qed.
Lemma KF_res :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (nodes + 1048576 <= res \/ res + 137439023104 <= nodes) ->
  (store + 8388608 <= res \/ res + 137439023104 <= store) ->
  forall A k, res <= A -> A + k <= res + 137439023104 -> 0 <= k ->
  (A + k <= UB - 16 \/ UB + 8 <= A) ->
  (A + k <= lst \/ lst + 8192 <= A) -> (A + k <= eb \/ eb + 8192 <= A) -> (A + k <= gl \/ gl + 8 <= A) ->
  disjoint_from (Wf sp t UB gq nodes store lst eb gl) A k.
Proof using rc sp t AB S UB gq nodes store res ctx lo grz ssz lst eb gl KF. ltac2:(PinC.pin_clear [@rc; @sp; @t; @AB;
  @S; @UB; @gq; @nodes; @store; @res; @ctx; @lo; @grz; @ssz; @lst; @eb; @gl; @KF]).
  (* Wf: stack; 4 in the image's data; 4 in the thread; UB - 16 to UB + 8; UB's shadow; nodes; store *)
  intros D1 D2 D3 A k H1 H2 H3 D4 D5 D6 D7. kpre. kws (H1, H1, H1, H1, H1, D1, D1, D1, D1, D4, H1, D2, D3).
  (* the rest of Wf: lst; then eb and gl *)
  split; [klst F_lst H1 D5|]. kws (D6, D7). exact I.
Qed.
Lemma KF_obj : forall A k, ((6807552 <= A /\ A + k <= 2147446784) \/ 17594333495296 <= A) -> A + k <= ATOP -> 0 <= k ->
  (A + k <= t \/ t + 4096 <= A) -> (A + k <= res \/ res + 137439023104 <= A) ->
  (A + k <= nodes \/ nodes + 1048576 <= A) -> (A + k <= store \/ store + 8388608 <= A) ->
  disjoint_from (Wf sp t UB gq nodes store lst eb gl) A k.
Proof using rc sp t AB S UB gq nodes store res ctx lo grz ssz lst eb gl KF. ltac2:(PinC.pin_clear [@rc; @sp; @t; @AB;
  @S; @UB; @gq; @nodes; @store; @res; @ctx; @lo; @grz; @ssz; @lst; @eb; @gl; @KF]).
  (* Wf: stack; 4 in the image's data; 4 in the thread; UB - 16 to UB + 8; UB's shadow; nodes; store *)
  intros A k D0 H1 H2 D1 D2 D3 D4. kpre. kws (H1, D0, D0, D0, D0, D1, D1, D1, D1, D2, D0, D3, D4).
  split; [klst F_lst D0 D2|]. split; [kw D2|]. split; [kgl F_gl D0 D2|]. exact I.
Qed.
End Kinds.
Section Frames.
Variables (L : alayout) (W : list (Z * Z)) (m m' : amem).
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono asegs m m'.
Lemma aslots_update_gen : forall st st' X X' c,
  aslots L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c ->
       (busy_of X' c k = busy_of X c k /\ disjoint_from W (aslot_addr L c k) (size_of_class c)
          /\ (forall b, busy_of X c k = Some b -> xb_class b = c /\ xb_slot b = k /\ xb_fits b))
    \/ match busy_of X' c k with None => junk_at m' (aslot_addr L c k) (size_of_class c) | Some b => aslot_busy L m' b end) ->
  (0 < c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c) ->
   disjoint_from W (aregion L c + c_allocated_user (get_cls st c)) (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c))) ->
  aslots L st' X' m' c.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM; @lo; @KF]).
  intros st st' X X' c [SL UND] E0 E1 E2 OTH DU. unfold aslots. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. destruct (OTH k Hk) as [(EB & D & WFB)|NEW]; [| exact NEW].
    rewrite EB. specialize (SL k Hk). destruct (busy_of X c k) as [b|].
    + destruct (WFB b eq_refl) as (C1' & K1 & FIT1).
      eapply aslot_busy_frame; [exact MU| exact WM| exact SL | exact FIT1 |]. unfold xb_alloc. rewrite C1', K1. exact D.
    + eapply junk_frame; [exact SL | exact MU | exact WM | intros _; exact D].
  - eapply junk_frame; [exact UND | exact MU | exact WM | exact DU].
Qed.
Lemma aslot_shadow_update_gen : forall st st' X X' c,
  aslot_shadow L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c ->
       (slot_shadow_bytes (size_of_class c) (busy_of X' c k) = slot_shadow_bytes (size_of_class c) (busy_of X c k)
          /\ disjoint_from W (shad (aslot_addr L c k)) (shlen (size_of_class c)))
    \/ rw_cells asegs m' (shad (aslot_addr L c k)) [CB (Z.to_nat (shlen (size_of_class c))) (slot_shadow_bytes (size_of_class c) (busy_of X' c k))]) ->
  (0 < shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)) ->
   disjoint_from W (shad (aregion L c + c_allocated_user (get_cls st c))) (shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)))) ->
  0 <= shlen (size_of_class c) ->
  aslot_shadow L st' X' m' c.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM; @lo; @KF]).
  intros st st' X X' c [SL UND] E0 E1 E2 OTH DU POS. unfold aslot_shadow. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. destruct (OTH k Hk) as [[EB D]|NEW]; [| exact NEW].
    rewrite EB. specialize (SL k Hk).
    eapply cells_frame; [exact SL| exact MU| exact WM |]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by exact POS. exact D.
  - eapply fill_frame; [exact UND | exact MU | exact WM | exact DU].
Qed.
End Frames.
Lemma slot_shadow_bbatch : forall S k24,
  2 <= shlen S -> slot_shadow_bytes S (Some (bbatch k24)) = repeat (Z_to_bv 8 0xfa) (Z.to_nat (shlen S)).
Proof using . ltac2:(PinC.pin_clear [@S; @lo; @KF]).
  intros S k24 H. unfold slot_shadow_bytes, bbatch. cbn [xb_n xb_st].
  replace (rz_size 0) with 16 by reflexivity. replace (shlen 16) with 2 by reflexivity. replace (granules 0) with 0 by reflexivity.
  rewrite <- !repeat_app. f_equal. lia.
Qed.
End CANSEC1.
End AFreeStoreK.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More AalsPShared.
Module F_aalloc_s.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AalsPShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN6__asanL10RZSize2LogEj_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN6__asanL10RZSize2LogEj
  (P3CodeAnd17More.AalsPSharedCode._ZN6__asanL10RZSize2LogEj_items 0x103d8
    0x10548
  Symbols.Asan.Sec.s_rodata_p5388 Symbols.Asan.Sec.s_rodata_pa415 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
  0x1f3dc Symbols.Asan.Sec.s_rodata_pab33 Symbols.Asan.Sec.s_rodata_p7517 Symbols.Asan.Sec.s_rodata_pb355).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma rss_limit_exceeded_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN11__sanitizer18IsRssLimitExceededEv
  (P3CodeAnd17More.AalsPSharedCode.rss_limit_exceeded_items
  Symbols.Asan.s__ZN11__sanitizerL18rss_limit_exceededE).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN6__asan15CanPoisonMemoryEv_code_A : OffsetPairAnd3More.CodeAt.code_ok
  asegs
  Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv
  (P3CodeAnd17More.AalsPSharedCode._ZN6__asan15CanPoisonMemoryEv_items
  Symbols.Asan.s__ZN6__asanL17can_poison_memoryE).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN6__lsan20DisabledInThisThreadEv_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN6__lsan20DisabledInThisThreadEv
  (P3CodeAnd17More.AalsPSharedCode._ZN6__lsan20DisabledInThisThreadEv_items
    0xd0de8).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN11__sanitizer14RunMallocHooksEPvm_code_A :
  OffsetPairAnd3More.CodeAt.code_ok
  asegs Symbols.Asan.s__ZN11__sanitizer14RunMallocHooksEPvm
  (P3CodeAnd17More.AalsPSharedCode._ZN11__sanitizer14RunMallocHooksEPvm_items
  Symbols.Asan.s___sanitizer_malloc_hook Symbols.Asan.s__ZN11__sanitizerL7MFHooksE).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma malloc_hook_stub_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s___sanitizer_malloc_hook
  P3CodeAnd17More.AalsPSharedCode.malloc_hook_stub_items.
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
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
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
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
Definition rz2log_post (res : Z) (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3 a4 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).
Lemma rz2log16_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 16 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (rz2log_post 0 ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN6__asanL10RZSize2LogEj) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.AalsPShared.rz2log16_spec _ asegs
    Symbols.Asan.s__ZN6__asanL10RZSize2LogEj Symbols.Asan.s__ZN11__sanitizer18IsRssLimitExceededEv
    Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv Symbols.Asan.s__ZN6__lsan20DisabledInThisThreadEv
    Symbols.Asan.s__ZN11__sanitizer14RunMallocHooksEPvm Symbols.Asan.s___sanitizer_malloc_hook 0x103d8 0x10548
    Symbols.Asan.Sec.s_rodata_p5388 Symbols.Asan.Sec.s_rodata_pa415
    Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy 0x1f3dc Symbols.Asan.Sec.s_rodata_pab33
    Symbols.Asan.Sec.s_rodata_p7517 Symbols.Asan.Sec.s_rodata_pb355 0xd0de8
    Symbols.Asan.s__ZN6__asanL17can_poison_memoryE Symbols.Asan.s__ZN11__sanitizerL18rss_limit_exceededE
    Symbols.Asan.s__ZN11__sanitizerL7MFHooksE 0x65bb38 (proj1 _ZN6__asanL10RZSize2LogEj_code_A) (proj2
    _ZN6__asanL10RZSize2LogEj_code_A) (proj1 rss_limit_exceeded_code_A) (proj2 rss_limit_exceeded_code_A) (proj1
    _ZN6__asan15CanPoisonMemoryEv_code_A) (proj2 _ZN6__asan15CanPoisonMemoryEv_code_A) (proj1
    _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj2 _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj1
    _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj2 _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj1
    malloc_hook_stub_code_A) (proj2 malloc_hook_stub_code_A)) as LT.
  link_fill LT.
Qed.
Lemma rz2log2048_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 2048 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (rz2log_post 7 ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN6__asanL10RZSize2LogEj) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.AalsPShared.rz2log2048_spec _ asegs
    Symbols.Asan.s__ZN6__asanL10RZSize2LogEj Symbols.Asan.s__ZN11__sanitizer18IsRssLimitExceededEv
    Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv Symbols.Asan.s__ZN6__lsan20DisabledInThisThreadEv
    Symbols.Asan.s__ZN11__sanitizer14RunMallocHooksEPvm Symbols.Asan.s___sanitizer_malloc_hook 0x103d8 0x10548
    Symbols.Asan.Sec.s_rodata_p5388 Symbols.Asan.Sec.s_rodata_pa415
    Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy 0x1f3dc Symbols.Asan.Sec.s_rodata_pab33
    Symbols.Asan.Sec.s_rodata_p7517 Symbols.Asan.Sec.s_rodata_pb355 0xd0de8
    Symbols.Asan.s__ZN6__asanL17can_poison_memoryE Symbols.Asan.s__ZN11__sanitizerL18rss_limit_exceededE
    Symbols.Asan.s__ZN11__sanitizerL7MFHooksE 0x65bb38 (proj1 _ZN6__asanL10RZSize2LogEj_code_A) (proj2
    _ZN6__asanL10RZSize2LogEj_code_A) (proj1 rss_limit_exceeded_code_A) (proj2 rss_limit_exceeded_code_A) (proj1
    _ZN6__asan15CanPoisonMemoryEv_code_A) (proj2 _ZN6__asan15CanPoisonMemoryEv_code_A) (proj1
    _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj2 _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj1
    _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj2 _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj1
    malloc_hook_stub_code_A) (proj2 malloc_hook_stub_code_A)) as LT.
  link_fill LT.
Qed.
Definition ARSSLIM : Z := Symbols.Asan.s__ZN11__sanitizerL18rss_limit_exceededE.
Lemma rss_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells asegs m ARSSLIM [C1 (Z_to_bv 8 0)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer18IsRssLimitExceededEv) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.AalsPShared.rss_spec _ asegs
    Symbols.Asan.s__ZN6__asanL10RZSize2LogEj Symbols.Asan.s__ZN11__sanitizer18IsRssLimitExceededEv
    Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv Symbols.Asan.s__ZN6__lsan20DisabledInThisThreadEv
    Symbols.Asan.s__ZN11__sanitizer14RunMallocHooksEPvm Symbols.Asan.s___sanitizer_malloc_hook 0x103d8 0x10548
    Symbols.Asan.Sec.s_rodata_p5388 Symbols.Asan.Sec.s_rodata_pa415
    Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy 0x1f3dc Symbols.Asan.Sec.s_rodata_pab33
    Symbols.Asan.Sec.s_rodata_p7517 Symbols.Asan.Sec.s_rodata_pb355 0xd0de8
    Symbols.Asan.s__ZN6__asanL17can_poison_memoryE Symbols.Asan.s__ZN11__sanitizerL18rss_limit_exceededE
    Symbols.Asan.s__ZN11__sanitizerL7MFHooksE 0x65bb38 (proj1 _ZN6__asanL10RZSize2LogEj_code_A) (proj2
    _ZN6__asanL10RZSize2LogEj_code_A) (proj1 rss_limit_exceeded_code_A) (proj2 rss_limit_exceeded_code_A) (proj1
    _ZN6__asan15CanPoisonMemoryEv_code_A) (proj2 _ZN6__asan15CanPoisonMemoryEv_code_A) (proj1
    _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj2 _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj1
    _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj2 _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj1
    malloc_hook_stub_code_A) (proj2 malloc_hook_stub_code_A)) as LT.
  link_fill LT.
Qed.
Lemma can_poison_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells asegs m ACANPOISON [C1 (Z_to_bv 8 1)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.AalsPShared.can_poison_spec _ asegs
    Symbols.Asan.s__ZN6__asanL10RZSize2LogEj Symbols.Asan.s__ZN11__sanitizer18IsRssLimitExceededEv
    Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv Symbols.Asan.s__ZN6__lsan20DisabledInThisThreadEv
    Symbols.Asan.s__ZN11__sanitizer14RunMallocHooksEPvm Symbols.Asan.s___sanitizer_malloc_hook 0x103d8 0x10548
    Symbols.Asan.Sec.s_rodata_p5388 Symbols.Asan.Sec.s_rodata_pa415
    Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy 0x1f3dc Symbols.Asan.Sec.s_rodata_pab33
    Symbols.Asan.Sec.s_rodata_p7517 Symbols.Asan.Sec.s_rodata_pb355 0xd0de8
    Symbols.Asan.s__ZN6__asanL17can_poison_memoryE Symbols.Asan.s__ZN11__sanitizerL18rss_limit_exceededE
    Symbols.Asan.s__ZN11__sanitizerL7MFHooksE 0x65bb38 (proj1 _ZN6__asanL10RZSize2LogEj_code_A) (proj2
    _ZN6__asanL10RZSize2LogEj_code_A) (proj1 rss_limit_exceeded_code_A) (proj2 rss_limit_exceeded_code_A) (proj1
    _ZN6__asan15CanPoisonMemoryEv_code_A) (proj2 _ZN6__asan15CanPoisonMemoryEv_code_A) (proj1
    _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj2 _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj1
    _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj2 _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj1
    malloc_hook_stub_code_A) (proj2 malloc_hook_stub_code_A)) as LT.
  link_fill LT.
Qed.
Definition ALSAN_TLSOFF : Z := 0xd0de8.
Definition ALSAN_CNT : Z := 0x65bb48.
Lemma lsan_disabled_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  tp = Z_to_bv 64 ATP ->
  rw_cells asegs m ALSAN_TLSOFF [C8 (Z_to_bv 64 0x10)] ->
  rw_cells asegs m ALSAN_CNT [C4 (Z_to_bv 64 0)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN6__lsan20DisabledInThisThreadEv) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.AalsPShared.lsan_disabled_spec _ asegs
    Symbols.Asan.s__ZN6__asanL10RZSize2LogEj Symbols.Asan.s__ZN11__sanitizer18IsRssLimitExceededEv
    Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv Symbols.Asan.s__ZN6__lsan20DisabledInThisThreadEv
    Symbols.Asan.s__ZN11__sanitizer14RunMallocHooksEPvm Symbols.Asan.s___sanitizer_malloc_hook 0x103d8 0x10548
    Symbols.Asan.Sec.s_rodata_p5388 Symbols.Asan.Sec.s_rodata_pa415
    Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy 0x1f3dc Symbols.Asan.Sec.s_rodata_pab33
    Symbols.Asan.Sec.s_rodata_p7517 Symbols.Asan.Sec.s_rodata_pb355 0xd0de8
    Symbols.Asan.s__ZN6__asanL17can_poison_memoryE Symbols.Asan.s__ZN11__sanitizerL18rss_limit_exceededE
    Symbols.Asan.s__ZN11__sanitizerL7MFHooksE 0x65bb38 (proj1 _ZN6__asanL10RZSize2LogEj_code_A) (proj2
    _ZN6__asanL10RZSize2LogEj_code_A) (proj1 rss_limit_exceeded_code_A) (proj2 rss_limit_exceeded_code_A) (proj1
    _ZN6__asan15CanPoisonMemoryEv_code_A) (proj2 _ZN6__asan15CanPoisonMemoryEv_code_A) (proj1
    _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj2 _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj1
    _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj2 _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj1
    malloc_hook_stub_code_A) (proj2 malloc_hook_stub_code_A)) as LT.
  link_fill LT.
Qed.
Definition AMHOOKS : Z := Symbols.Asan.s__ZN11__sanitizerL7MFHooksE.
Lemma run_malloc_hooks_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv asegs m ->
  rw_cells asegs m AMHOOKS [C8 (Z_to_bv 64 0)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (fun ms' => exists a0' a2' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer14RunMallocHooksEPvm) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.AalsPShared.run_malloc_hooks_spec _
    asegs
    Symbols.Asan.s__ZN6__asanL10RZSize2LogEj Symbols.Asan.s__ZN11__sanitizer18IsRssLimitExceededEv
    Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv Symbols.Asan.s__ZN6__lsan20DisabledInThisThreadEv
    Symbols.Asan.s__ZN11__sanitizer14RunMallocHooksEPvm Symbols.Asan.s___sanitizer_malloc_hook 0x103d8 0x10548
    Symbols.Asan.Sec.s_rodata_p5388 Symbols.Asan.Sec.s_rodata_pa415
    Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy 0x1f3dc Symbols.Asan.Sec.s_rodata_pab33
    Symbols.Asan.Sec.s_rodata_p7517 Symbols.Asan.Sec.s_rodata_pb355 0xd0de8
    Symbols.Asan.s__ZN6__asanL17can_poison_memoryE Symbols.Asan.s__ZN11__sanitizerL18rss_limit_exceededE
    Symbols.Asan.s__ZN11__sanitizerL7MFHooksE 0x65bb38 (proj1 _ZN6__asanL10RZSize2LogEj_code_A) (proj2
    _ZN6__asanL10RZSize2LogEj_code_A) (proj1 rss_limit_exceeded_code_A) (proj2 rss_limit_exceeded_code_A) (proj1
    _ZN6__asan15CanPoisonMemoryEv_code_A) (proj2 _ZN6__asan15CanPoisonMemoryEv_code_A) (proj1
    _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj2 _ZN6__lsan20DisabledInThisThreadEv_code_A) (proj1
    _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj2 _ZN11__sanitizer14RunMallocHooksEPvm_code_A) (proj1
    malloc_hook_stub_code_A) (proj2 malloc_hook_stub_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_aalloc_s.
Module F_acache.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Notation acache_rec t c := (t + 208 + c * 80) (only parsing).
Notation acache_stats t := (t + 2784) (only parsing).
Section CANSEC2.
Context {rc : runConstT}.
Definition cache_hit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t c cnt idx spacebeg lo : Z) (maxc csz : word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (spacebeg + c * 2^32 + 16 * idx)) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (acache_rec t c, acache_rec t c + 4); (acache_stats t, acache_stats t + 8)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (acache_rec t c) [C4 (Z_to_bv 64 (cnt - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells asegs m' (acache_stats t) [C8 stj']).
End CANSEC2.
End F_acache.
Module F_acache2.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_1.F_acache.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Notation acache_rec t c := (t + 208 + c * 80) (only parsing).
Notation acache_stats t := (t + 2784) (only parsing).
Section CANSEC1.
Context {rc : runConstT}.
Definition calloc_pre_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t c lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64
      Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_p2b0)
      (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                  (Z_to_bv 64 c) (Z_to_bv 64 (acache_rec t c))
                  (Z_to_bv 64 (t + 208)) (Z_to_bv 64 (acache_rec t c)) (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 c) a4 a5 a6 a7
                  (Z_to_bv 64 8) (Z_to_bv 64 (t + 208)) (Z_to_bv 64 AINSTANCE) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64
               Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m)
               fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp - 48)
    /\ rw_cells asegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
End CANSEC1.
End F_acache2.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require Acache4PShared.
Module F_acache3.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import C7_Iface.ABase.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AKit
  AFreeModelAnd4More.AModelFacts AFreeModelAnd4More.APrimFacts.
Import C7_1.F_acache C7_1.F_acache2.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require Acache4PShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Import KitCore_general.F_acache3.
Export AsanW.KitCore.F_acache3.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation acache_rec t c := (t + 208 + c * 80) (only parsing).
Notation acache_stats t := (t + 2784) (only parsing).
Section CANSEC3.
Context {rc : runConstT}.
Definition cb_fin (s : Z) : Z :=
  let k := cb_clz (cb_sm s) in let sh := (bv_swrap 32 (62 - k)) mod 18446744073709551616 in
  Z.lor (Z.lxor ((Z.shiftl k 1) mod 18446744073709551616) 126) (Z.land (Z.shiftr s (sh mod 64)) 1)
  + Z.b2z (0 <? Z.land s (Z.lxor ((bv_swrap 32 (Z.shiftl 18446744073709551615 (sh mod 32))) mod 18446744073709551616) 18446744073709551615))
  + -2.
End CANSEC3.
Arguments cb_fin : simpl never.
Import C7_1_general.F_acache3.
Section CANSEC4.
Context {rc : runConstT}.
Definition cb_finF (s : Z) : Z :=
  let k := cb_clzF (cb_sm s) in let sh := m64 (sw32 (62 - k)) in
  Z.lor (Z.lxor (m64 (Z.shiftl k 1)) 126) (Z.land (Z.shiftr s (sh mod 64)) 1)
  + Z.b2z (0 <? Z.land s (Z.lxor (m64 (sw32 (Z.shiftl 18446744073709551615 (sh mod 32)))) 18446744073709551615))
  + -2.
Lemma cb_finF_eq : forall s, cb_finF s = cb_fin s.
Proof using . ltac2:(PinC.pin_clear []). intros s. unfold cb_finF, cb_fin. cbv zeta. rewrite !cb_clzF_eq, !m64_eq,
  !sw32_eq. reflexivity. Qed.
Definition clzT (l : Z) : bool :=
  let y := smtbl l in let k := cb_clzF y in ((0 <=? y) && (y <? 18446744073709551616) && (47 <=? k) && (k <=? 54))%bool.
Lemma clzT_all : forallb_range clzT 9 (Z.to_nat (16 - 9 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear []). vm_cast_no_check (eq_refl true). Qed.
Definition finT (t : Z) : bool := Z.eqb (cb_finF (8 * t)) (class_id (8 * t)).
Lemma finT_all : forallb_range finT 65 (Z.to_nat (8192 - 65 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear []). vm_cast_no_check (eq_refl true). Qed.
Local Opaque cb_sm cb_clz cb_clzF cb_finF cb_fin.
Lemma cb_sm_range : forall s, 513 <= s <= 65536 -> s mod 8 = 0 -> 0 <= cb_sm s < 2^64 /\ 47 <= cb_clz (cb_sm s) <= 54.
Proof using . ltac2:(PinC.pin_clear []).
  intros s R M. destruct (size8_t s R M) as [E T].
  pose proof (forallb_range_spec smT _ 65 smT_all (s / 8) ltac:(lia)) as H1. unfold smT in H1. rewrite <- E in H1. apply Z.eqb_eq in H1.
  pose proof (log2_size s R) as L.
  pose proof (forallb_range_spec clzT _ 9 clzT_all (Z.log2 s) ltac:(lia)) as H2. unfold clzT in H2. cbv zeta in H2.
  rewrite !Bool.andb_true_iff in H2. destruct H2 as [[[A B] C] D].
  apply Z.leb_le in A. apply Z.ltb_lt in B. apply Z.leb_le in C. apply Z.leb_le in D.
  rewrite cb_clzF_eq in C, D. rewrite H1. change (2 ^ 64) with 18446744073709551616. repeat split; assumption.
Qed.
Lemma cb_fin_class_id : forall s, 513 <= s <= 65536 -> s mod 8 = 0 -> Z_to_bv 64 (cb_fin s) = Z_to_bv 64 (class_id s).
Proof using . ltac2:(PinC.pin_clear []).
  intros s R M. destruct (size8_t s R M) as [E T].
  pose proof (forallb_range_spec finT _ 65 finT_all (s / 8) ltac:(lia)) as H. unfold finT in H. rewrite <- E in H. apply Z.eqb_eq in H.
  rewrite <- cb_finF_eq, H. reflexivity.
Qed.
Local Transparent cb_sm cb_clz cb_clzF cb_finF cb_fin.
End CANSEC4.
End F_acache3.
Module F_acache4.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AKit
  AFreeModelAnd4More.AModelFacts AFreeModelAnd4More.APrimFacts.
Import C7_1.F_acache C7_1.F_acache2 C7_1.F_acache3.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require Acache4PShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation acache_rec t c := (t + 208 + c * 80) (only parsing).
Notation acache_stats t := (t + 2784) (only parsing).
Section CANSEC1.
Context {rc : runConstT}.
Lemma
  _ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_code_A
  : OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm
  (P3CodeAnd17More.Acache4PSharedCode._ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_items
  Symbols.Asan.Sec.s_got_p98 0x210de Symbols.Asan.s__ZN11__sanitizer6ReportEPKcz
  Symbols.Asan.s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
  Symbols.Asan.Sec.s_rodata_p244c Symbols.Asan.s__ZN11__sanitizer8RawWriteEPKc Symbols.Asan.s__ZN11__sanitizer3DieEv
  0x1f32f Symbols.Asan.Sec.s_rodata_pd080 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
  Symbols.Asan.Sec.s_rodata_p1b9d Symbols.Asan.Sec.s_rodata_p7e3d Symbols.Asan.Sec.s_rodata_p2dc
  Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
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
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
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
Lemma calloc_hit_gen : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (t size c cnt spacebeg lo : Z) (maxc csz stj : word) (chunks : list word) (idxw : word),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 (t + 208) -> a2 = Z_to_bv 64 size -> a3 = Z_to_bv 64 8 ->
  16 <= size <= 65536 -> size mod 8 = 0 -> class_id size = c ->
  rw_cells asegs m Symbols.Asan.s__ZN6__asanL8instanceE_p20 [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells asegs m (acache_rec t c) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr asegs m (acache_rec t c + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells asegs m (acache_stats t) [C8 stj] ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 <= spacebeg < 2^47 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF asegs RNG (cache_hit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t c cnt (bv_unsigned idxw) spacebeg lo maxc csz m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
          Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm)
          fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.Acache4PShared.calloc_hit_gen _ asegs
    Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm
    Symbols.Asan.Sec.s_got_p98 0x210de Symbols.Asan.s__ZN11__sanitizer6ReportEPKcz
    Symbols.Asan.s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
    Symbols.Asan.Sec.s_rodata_p244c Symbols.Asan.s__ZN11__sanitizer8RawWriteEPKc Symbols.Asan.s__ZN11__sanitizer3DieEv
    0x1f32f Symbols.Asan.Sec.s_rodata_pd080 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    Symbols.Asan.Sec.s_rodata_p1b9d Symbols.Asan.Sec.s_rodata_p7e3d Symbols.Asan.Sec.s_rodata_p2dc
    Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
    Symbols.Asan.s__ZN6__asanL8instanceE (proj1
    _ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_code_A)
    (proj2
    _ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_code_A))
    as LT.
  link_fill LT.
Qed.
Lemma calloc_pre_gen : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (t size c lo : Z) (maxc csz : word),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 (t + 208) -> a2 = Z_to_bv 64 size -> a3 = Z_to_bv 64 8 ->
  16 <= size <= 65536 -> size mod 8 = 0 -> class_id size = c ->
  rw_cells asegs m (acache_rec t c) [C4 (Z_to_bv 64 0); C4 maxc; C8 csz] ->
  iclr t 4096 -> t + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF asegs RNG (calloc_pre_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t c lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
          Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm)
          fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.Acache4PShared.calloc_pre_gen _ asegs
    Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm
    Symbols.Asan.Sec.s_got_p98 0x210de Symbols.Asan.s__ZN11__sanitizer6ReportEPKcz
    Symbols.Asan.s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
    Symbols.Asan.Sec.s_rodata_p244c Symbols.Asan.s__ZN11__sanitizer8RawWriteEPKc Symbols.Asan.s__ZN11__sanitizer3DieEv
    0x1f32f Symbols.Asan.Sec.s_rodata_pd080 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    Symbols.Asan.Sec.s_rodata_p1b9d Symbols.Asan.Sec.s_rodata_p7e3d Symbols.Asan.Sec.s_rodata_p2dc
    Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
    Symbols.Asan.s__ZN6__asanL8instanceE (proj1
    _ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_code_A)
    (proj2
    _ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_code_A))
    as LT.
  link_fill LT.
Qed.
Lemma calloc_popj_gen : forall RNG sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (rav s0v s1v s2v s3v s4v rv : word)
    (F : bvmap 5 word) fc (m : amem) (t c cnt spacebeg lo : Z) (maxc csz stj : word) (chunks : list word) (idxw : word),
  stk asegs m lo (bv_unsigned sp - 48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv asegs m ->
  bv_unsigned rv <> 0 ->
  1 <= c <= 30 ->
  rw_cells asegs m (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  rw_cells asegs m Symbols.Asan.s__ZN6__asanL8instanceE_p20 [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells asegs m (acache_rec t c) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr asegs m (acache_rec t c + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells asegs m (acache_stats t) [C8 stj] ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 <= spacebeg < 2^47 ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF asegs RNG (cache_hit_post rav sp gp tp s0v s1v s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 F fc t c cnt (bv_unsigned idxw) spacebeg lo maxc csz m)
    (MS (mkR (Z_to_bv 64
      Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_p2b0)
      (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
             (Z_to_bv 64 c) (Z_to_bv 64 (acache_rec t c))
             rv a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 8) (Z_to_bv 64 (t + 208)) (Z_to_bv 64 AINSTANCE) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
          Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_p2b0)
          fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.Acache4PShared.calloc_popj_gen _ asegs
    Symbols.Asan.s__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm
    Symbols.Asan.Sec.s_got_p98 0x210de Symbols.Asan.s__ZN11__sanitizer6ReportEPKcz
    Symbols.Asan.s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm
    Symbols.Asan.Sec.s_rodata_p244c Symbols.Asan.s__ZN11__sanitizer8RawWriteEPKc Symbols.Asan.s__ZN11__sanitizer3DieEv
    0x1f32f Symbols.Asan.Sec.s_rodata_pd080 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    Symbols.Asan.Sec.s_rodata_p1b9d Symbols.Asan.Sec.s_rodata_p7e3d Symbols.Asan.Sec.s_rodata_p2dc
    Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
    Symbols.Asan.s__ZN6__asanL8instanceE (proj1
    _ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_code_A)
    (proj2
    _ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_code_A))
    as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_acache4.
Module F_aclass2.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AKit
  AFreeModelAnd4More.AModelFacts AFreeModelAnd4More.APrimFacts.
Import KitCore_general.F_acache3 C7_1.F_acache3.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma classblock2_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (size : Z),
  513 <= size <= 65536 -> size mod 8 = 0 ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => exists a2' a3' a4' a5' a6',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (class_id size)) a2' a3' a4' a5' a6' a7 s2 (Z_to_bv 64 size) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x3d824) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 size) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3d748) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until size. intros SZ M8 RIMG. pose proof (cb_sm_range size SZ M8) as [CBR CLZ].
  do 29 zstep. setreg 11 (Z_to_bv 64 (cb_sm size)) ltac:(reflexivity).
  do 14 zstep. setreg 11 (Z_to_bv 64 (cb_clz (cb_sm size))) ltac:(reflexivity).
  do 12 zstep. setreg 11 (Z_to_bv 64 (cb_fin size)) ltac:(reflexivity).
  setreg 11 (Z_to_bv 64 (class_id size)) ltac:(symmetry; exact (cb_fin_class_id size SZ M8)).
  apply evtF_done. do 5 eexists. reflexivity.
Qed.
End CANSEC1.
End F_aclass2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require ADepotKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  WalkAndLiaTier0U.
Module F_adepot1.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AKit.
Import C8_1_general.AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AKit
    AFreeModelAnd4More.ShadowTac
  AsanRuntimeState.ADepot_iface AsanRuntimeState.ADepot.
Import C8_Iface_general.ADepot C7_Iface.ADepot.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  ADepotKit.
Import STRW_memsetAndRunDraw.RunDraw.
Import WalkAndLiaTier0U.LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::=
  tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::=
  lia3_u.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition imemcpy_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a5 a6 a7 t3 t4 t5 t6 : word) (D : Z) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3 a4 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(D, D + Z.of_nat (length src))]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' D [CB (length src) src].
Section Memcpy.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (S : Z) (src rest junk : list byte).
  Notation D := (bv_unsigned a0).
  Notation n := (Z.of_nat (length src)).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis SRC : bytes_at asegs m S (src ++ rest).
  Hypothesis DST : rw_cells asegs m D [CB (length src) junk].
  Hypothesis A1 : a1 = Z_to_bv 64 S.
  Hypothesis A2 : a2 = Z_to_bv 64 n.
  Hypothesis SEP : (S + Z.of_nat (length (src ++ rest)) <= D \/ D + n <= S)%Z.
  Hypothesis DSMALL : (D + n < 2^63)%Z.
  Hypothesis SSMALL : (S + Z.of_nat (length (src ++ rest)) < 2^63)%Z.
  Hypothesis RS : rng RNG S n.
  Hypothesis RD : rng RNG D n.
  Notation POST := (imemcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a0 a5 a6 a7 t3 t4 t5 t6 D src m).
  Lemma imemcpy_loop : forall (k : nat) (i : Z) (mc : word -> option byte) (bs : list byte) x14,
    Z.to_nat (n - i) = k -> (0 <= i < n)%Z ->
    u8arr asegs mc D bs -> length bs = length src -> (forall j, (j < Z.to_nat i)%nat -> nth_error bs j = nth_error src j) ->
    munch [(D, D + n)]%Z m mc -> wmono asegs m mc -> mem_inv asegs mc ->
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (S + i)) (Z_to_bv 64 (D + n)) (Z_to_bv 64 (D + i)) x14 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x6ff7c) fc None mc (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S src rest
    junk SRC DST SEP DSMALL RS RD. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a5;
    @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @S; @src; @rest;
    @junk; @SRC; @DST; @SEP; @DSMALL; @RS; @RD; @NB; @sz]).
    pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB. rewrite length_app in SB.
    induction k as [|k IH]; intros i mc bs x14 Hk Hi ARR LBS DONE MU WM MI1; [exfalso; lia|].
    destruct (nth_error src (Z.to_nat i)) as [b|] eqn:NB. 2:{ exfalso. apply nth_error_None in NB. lia. }
    assert (SRC1 : bytes_at asegs mc S (src ++ rest)).
    { eapply bytes_at_transport; [exact SRC | exact MU |]. cbn [disjoint_from]. clear - SEP Hi SB DB. lia. }
    pose proof (u8ro_read asegs mc S (src ++ rest) i b (wa (S + i)) SRC1 ltac:(rewrite nth_error_app1 by lia; exact NB) ltac:(lia) eq_refl) as RDb.
    zstep. cbv beta.
    pose proof (u8arr_store_ok asegs mc D bs i (wa (D + i)) ARR ltac:(rewrite LBS; lia) eq_refl) as SOK.
    zstep.
    pose proof (u8arr_write asegs mc D bs i b ARR ltac:(rewrite LBS; lia)) as ARR'.
    change (le1 (Z_to_bv 64 (bv_unsigned b))) with (le1 (zxb b)). rewrite le1_zxb.
    store_done.
    zstep. zstep. zstep. if_cases K; zify_cond K.
    - replace (D + i + 1)%Z with (D + (i + 1))%Z by lia. replace (S + i + 1)%Z with (S + (i + 1))%Z by lia.
      eapply (IH (i + 1)%Z); [lia | lia | exact ARR' | rewrite Arr.upd_length; exact LBS | | assumption | assumption | assumption].
      + intros j Hj. destruct (Nat.eq_dec j (Z.to_nat i)).
        * subst j. rewrite Arr.nth_error_upd_same by (rewrite LBS; lia). symmetry; exact NB.
        * rewrite Arr.nth_error_upd_other by lia. apply DONE. lia.
    - zstep.
      assert (E : upd bs (Z.to_nat i) b = src).
      { apply nth_error_ext. intros j. destruct (Nat.eq_dec j (Z.to_nat i)).
        * subst j. rewrite Arr.nth_error_upd_same by (rewrite LBS; lia). symmetry; exact NB.
        * rewrite Arr.nth_error_upd_other by lia. destruct (Nat.lt_ge_cases j (Z.to_nat i)); [apply DONE; lia|].
          rewrite (proj2 (nth_error_None _ _)) by (rewrite LBS; lia). rewrite (proj2 (nth_error_None _ _)) by lia. reflexivity. }
      rewrite E in ARR'. apply rw_cells_of_u8arr in ARR'. finish.
  Qed.
  Lemma imemcpy_body : (1 <= n < 2^64)%Z ->
    evtF asegs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 Symbols.Asan.s___sanitizer_internal_memcpy) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    S src rest junk MI SRC DST A1 A2 SEP DSMALL RS RD. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2;
    @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5;
    @t6; @F; @fc; @m; @S; @src; @rest; @junk; @MI; @SRC; @DST; @A1; @A2; @SEP; @DSMALL; @RS; @RD; @sz]).
    intros N1. pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB. rewrite length_app in SB.
    pose proof (munch_refl [(D, D + n)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM. subst a1 a2.
    zstep. if_cases K; zify_cond K. { exfalso. revert K N1 DB. clear. intros K N1 DB. Z.div_mod_to_equations. lia. }
    zstep. zstep.
    replace a0 with (Z_to_bv 64 (D + 0)) at 3 by (rewrite Z.add_0_r; apply Z_to_bv_bv_unsigned).
    replace (Z_to_bv 64 S) with (Z_to_bv 64 (S + 0)) by (f_equal; lia).
    eapply (imemcpy_loop (Z.to_nat n) 0 m junk); try assumption; try lia.
    - eapply u8arr_of_rw_cells. exact DST.
    - pose proof DST as [[WF _] _]. cbn in WF. destruct WF as [WF _]. exact WF.
  Qed.
End Memcpy.
Definition imemcpy_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 : word) (D : Z) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3 a4 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(D, D + Z.of_nat (length src))]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' D [CB (length src) src].
Lemma imemcpy_specZ : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (D S n : Z) (src rest junk : list byte),
  mem_inv asegs m -> bytes_at asegs m S (src ++ rest) -> rw_cells asegs m D [CB (length src) junk] ->
  n = Z.of_nat (length src) ->
  (S + Z.of_nat (length (src ++ rest)) <= D \/ D + n <= S)%Z ->
  (D + n < 2^63)%Z -> (S + Z.of_nat (length (src ++ rest)) < 2^63)%Z -> (1 <= n)%Z ->
  rng RNG S n -> rng RNG D n ->
  evtF asegs RNG (imemcpy_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 D src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s___sanitizer_internal_memcpy) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@junk; @MI; @SRC; @DST; @SEP; @RS; @RD; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2;
  @s0; @s1; @S; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F;
  @fc; @m; @src; @rest; @sz]).
  intros until junk. intros MI SRC DST -> SEP DS SS N1 RS RD.
  pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
  assert (U : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; lia).
  eapply evtF_mono.
  { eapply (imemcpy_body RNG ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) _ a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S src rest junk);
      rewrite ?U; try eassumption; try reflexivity; lia. }
  intros ms' P. unfold imemcpy_post in P. rewrite !U in P. exact P.
Qed.
Lemma amo_add_w_le4 : forall tf cnt, (0 <= tf)%Z -> (0 <= cnt)%Z -> (tf + cnt < 2^32)%Z ->
  Z_to_le_bytes 4 (bv_unsigned (amo_val AMO_ADD (bv_extract 0 32 (le_bytes_to_word (le4 (Z_to_bv 64 tf)))) (low32 (Z_to_bv 64 cnt))))
  = le4 (Z_to_bv 64 (tf + cnt)).
Proof using . ltac2:(PinC.pin_clear [@tf; @m; @RNG; @F; @fc; @sz]).
  intros tf cnt H0 H1 H2. unfold le4 at 2. rewrite unsigned_lit by lia. f_equal.
  cbn [amo_val]. rewrite bv_add_unsigned.
  assert (E1 : bv_unsigned (bv_extract 0 32 (le_bytes_to_word (le4 (Z_to_bv 64 tf)))) = tf).
  { rewrite bv_extract_unsigned. rewrite le_bytes_to_word_le4. rewrite unsigned_lit by lia.
    rewrite Z.shiftr_0_r. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with (2^32)%Z. rewrite !Z.mod_small by lia. reflexivity. }
  assert (E2 : bv_unsigned (low32 (Z_to_bv 64 cnt)) = cnt).
  { unfold low32. rewrite bv_extract_unsigned. rewrite unsigned_lit by lia. rewrite Z.shiftr_0_r.
    unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with (2^32)%Z. rewrite Z.mod_small by lia. reflexivity. }
  rewrite E1, E2. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with (2^32)%Z. rewrite Z.mod_small by lia. reflexivity.
Qed.
End CANSEC1.
Ltac amo_stepW4 :=
  lazymatch goal with
  | |- evtF ?segs ?RNG ?Q (MS ?R ?F (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) =>
    let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
    lazymatch fw with Some ?w =>
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with Some (?i, ?sz) =>
      eapply (evtF_step_acc segs RNG);
      [ reflexivity
      | rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro w i sz) by (vm_compute; reflexivity);
        exec_cbv; amo_decide; exec_cbv; simp_is_x0; simp_regs; vnorm_for i;
        try solve_load; try solve_store; reflexivity
      | solve_accs
      | simp_regs; vnorm_for i; rewrite amo_add_w_le4 by lia; mem_after_store_opt ]
    end end
  end.
Section CANSEC2.
Context {rc : runConstT}.
Section Lock.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo B v : Z).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 48)%Z.
  Hypothesis ALO : (AIMG_HI <= lo)%Z.
  Hypothesis A0 : a0 = Z_to_bv 64 B.
  Hypothesis CELL : rw_cells asegs m B [C4 (Z_to_bv 64 v)].
  Hypothesis BV : (0 <= v < 2^31)%Z.
  Hypothesis BA : (B mod 4 = 0 /\ TAB <= B /\ B + 4 <= NUNIQ)%Z.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RB : rng RNG B 4.
  Definition lock_post : machine_state -> Prop :=
    fun ms' => exists x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 m' lw,
      ms' = MS (mkR ra sp gp tp x5 x6 x7 s0 s1 (Z_to_bv 64 v) x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (B, B + 4)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ rw_cells asegs m' B [C4 lw].
  Lemma lock_body : evtF asegs RNG lock_post
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64
            Symbols.Asan.s__ZN11__sanitizer14StackDepotBaseINS_14StackDepotNodeELi1ELi20EE4lockEPNS_15atomic_uint32_tE)
            fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    lo B v MI ST LO ALO A0 CELL BV BA RSTK RB. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1;
    @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F;
    @fc; @m; @lo; @B; @v; @MI; @ST; @LO; @ALO; @A0; @CELL; @BV; @BA; @RSTK; @RB; @sz]).
    pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp); (B, B + 4)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption). unfold AIMG_HI, TAB, NUNIQ in *.
    assert (RSTK' : rng RNG (bv_unsigned sp + -48) 48) by (eapply rng_sub'; [exact RSTK| lia]).
    subst a0. carve_frame 48%nat ST.
    do 10 zstep. zstep. rewrite sx32_lit by lia.
    zstep. if_cases K1; zify_cond K1. 2:{ exfalso. clear - BV K1. lia. }
    zstep.
    assert (AMO : amo_aligned AW (Z_to_bv 64 B) = true) by (apply amo_alignedW_intro; [lia| lia]).
    amo_stepA AMO. rewrite sx32_lit by lia.
    zstep. if_cases K2; zify_cond K2. { exfalso. clear -K2. lia. }
    amo_stepA AMO.
    zstep. if_cases K3; zify_cond K3. { exfalso. clear -K3. cbv in K3. lia. }
    zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. lia. }
    do 7 zstep.
    release_frame FR ST (bv_unsigned sp).
    apply evtF_done. unfold lock_post.
    replace (bv_unsigned sp - 48)%Z with (bv_unsigned sp + -48)%Z by lia.
    do 16 eexists. split; [reflexivity|]. repeat match goal with |- _ /\ _ => split end; try assumption. all: match goal with H : rw_cells asegs _ B ?c |- _ => idtac c; exact H end.
  Qed.
End Lock.
End CANSEC2.
Import C8_1_general.F_adepot1.
Section CANSEC3.
Context {rc : runConstT}.
Section NStoreFile.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= C8_1_general.F_adepot1.solve_load_of_F_adepot1.
Local Ltac solve_store ::= solve_store_guarded.
Section NStore.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
            (lo NDp AR T sz tf STORE : Z) (HW : word) (tb : list word) (jn jl js jh jf : list byte).
  Hypothesis MI : mem_inv asegs m.
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 112)%Z.
  Hypothesis ALO : (ATOP <= lo)%Z.
  Hypothesis A0 : a0 = Z_to_bv 64 NDp.
  Hypothesis A2 : a2 = Z_to_bv 64 AR.
  Hypothesis A3 : a3 = HW.
  Hypothesis ARGS : rw_cells asegs m AR [C8 (Z_to_bv 64 T); C4 (Z_to_bv 64 sz); C4 (Z_to_bv 64 0)].
  Hypothesis ARB : (bv_unsigned sp <= AR /\ AR + 16 <= 2^47)%Z.
  Hypothesis NODE : rw_cells asegs m NDp [CB 8 jn; CB 4 jl; CB 4 js].
  Hypothesis CTF : rw_cells asegs m SSTF [C8 (Z_to_bv 64 tf)].
  Hypothesis CPTR : rw_cells asegs m SSPTR [C8 (Z_to_bv 64 STORE)].
  Hypothesis CST : rw_cells asegs m SSST [C4 (Z_to_bv 64 tf)].
  Hypothesis FRAMES : rw_cells asegs m (STORE + 8 * tf) [CB 8 jh; CB (Z.to_nat (8 * sz)) jf].
  Hypothesis TB : u64arr asegs m T tb.
  Hypothesis LTB : length tb = 255%nat.
  Hypothesis SZ : (1 <= sz <= 255)%Z.
  Hypothesis TF : (0 <= tf /\ tf + sz + 1 < 1048576)%Z.
  Hypothesis TBB : (bv_unsigned sp <= T /\ T + 2040 <= 2^47)%Z.
  Hypothesis NDB : (AIMG_HI <= NDp /\ NDp + 16 <= ATOP /\ NDp mod 16 = 0)%Z.
  Hypothesis STOB : (AIMG_HI <= STORE /\ STORE + 8388608 <= ATOP /\ STORE mod 4096 = 0)%Z.
  Hypothesis SEPNS : (NDp + 16 <= STORE + 8 * tf \/ STORE + 8 * (tf + sz + 1) <= NDp)%Z.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RAR : rng RNG AR 16.
  Hypothesis RND : rng RNG NDp 16.
  Hypothesis RFR : rng RNG (STORE + 8 * tf) (8 * (sz + 1)).
  Hypothesis RT : rng RNG T 2040.
  Definition nstore_post : machine_state -> Prop :=
    fun ms' => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 m',
      ms' = MS (mkR ra sp gp tp x5 x6 x7 s0 s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (NDp, NDp + 16); (SSTF, SSTF + 8); (SSST, SSST + 4); (STORE + 8 * tf, STORE + 8 * tf + 8 * (sz + 1))]%Z m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ rw_cells asegs m' NDp [C8 HW; CB 4 jl; C4 (Z_to_bv 64 (tf + 1))]
      /\ rw_cells asegs m' SSTF [C8 (Z_to_bv 64 (tf + sz + 1))]
      /\ rw_cells asegs m' SSST [C4 (Z_to_bv 64 (tf + sz + 1))]
      /\ rw_cells asegs m' (STORE + 8 * tf) [C8 (Z_to_bv 64 sz); CB (Z.to_nat (8 * sz)) (firstn (Z.to_nat (8 * sz)) (u64s tb))]
      /\ rw_cells asegs m' AR [C8 (Z_to_bv 64 T); C4 (Z_to_bv 64 sz); C4 (Z_to_bv 64 0)].
  Lemma nstore_body : evtF asegs RNG nstore_post
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer14StackDepotNode5storeEjRKNS_10StackTraceEy)
            fc None m (seg_rom asegs)).
  Proof using rc RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m lo NDp AR T sz tf STORE HW tb jn jl js jh jf MI ST LO ALO A0 A2 A3 ARGS ARB NODE CTF CPTR CST FRAMES TB LTB SZ TF
    TBB NDB STOB SEPNS RI RSTK RAR RND RFR RT. ltac2:(PinC.pin_clear [@rc; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0;
    @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6;
    @F; @fc; @m; @lo; @NDp; @AR; @T; @sz; @tf; @STORE; @HW; @tb; @jn; @jl; @js; @jh; @jf; @MI; @ST; @LO; @ALO; @A0; @A2;
    @A3; @ARGS; @ARB; @NODE; @CTF; @CPTR; @CST; @FRAMES; @TB; @LTB; @SZ; @TF; @TBB; @NDB; @STOB; @SEPNS; @RI; @RSTK;
    @RAR; @RND; @RFR; @RT; @SRC; @src; @rest; @junk]).
    pose proof (munch_refl [(bv_unsigned sp + -112, bv_unsigned sp); (NDp, NDp + 16); (SSTF, SSTF + 8); (SSST, SSST + 4); (STORE + 8 * tf, STORE + 8 * tf + 8 * (sz + 1))]%Z m) as MU.
    pose proof (wmono_refl asegs m) as WM.
    assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption). unfold AIMG_HI, SSTF, SSPTR, SSST in *.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    assert (RSTK' : rng RNG (bv_unsigned sp + -112) 112) by (eapply rng_sub'; [exact RSTK| lia]).
    subst a0 a2 a3.
    change (?P) with (sf_hide P) in SEPNS.
    pose proof FRAMES as FRM. change (?P) with (sf_hide P) in FRAMES. pose proof NODE as NDC. change (?P) with (sf_hide P) in NODE.
    pose proof ARGS as ARGC. change (?P) with (sf_hide P) in ARGS.
    carve_frame 32%nat ST.
    do 10 zstep. zstep.
    carve_frame 64%nat ST.
    do 9 zstep. zstep. rewrite sx32_lit by lia. zstep. change (sx32 (Z_to_bv 64 0)) with (Z_to_bv 64 0). zstep. fold_lits.
    rewrite Z.lor_0_r. zstep. if_cases K1; zify_cond K1. 2:{ exfalso. clear -K1 SZ. lia. }
    zstep. zstep. zstep. if_cases K2; zify_cond K2. { exfalso. clear -K2. lia. }
    zstep. zstep.
    let x1 := reg_val 1%Z in let x2 := reg_val 2%Z in let x5 := reg_val 5%Z in let x6 := reg_val 6%Z in let x7 := reg_val 7%Z in
    let x8 := reg_val 8%Z in let x9 := reg_val 9%Z in let x11 := reg_val 11%Z in let x12 := reg_val 12%Z in let x13 := reg_val 13%Z in
    let x14 := reg_val 14%Z in let x15 := reg_val 15%Z in let x16 := reg_val 16%Z in let x17 := reg_val 17%Z in let x18 := reg_val 18%Z in
    let x19 := reg_val 19%Z in let x20 := reg_val 20%Z in let x21 := reg_val 21%Z in let x28 := reg_val 28%Z in let x29 := reg_val 29%Z in
    let x30 := reg_val 30%Z in let x31 := reg_val 31%Z in
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (REST : forall x10, evtF asegs RNG nstore_post (MS (mkR x1 x2 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                 F (Z_to_bv 64 0x7c590) fc None mc (seg_rom asegs)))
    end.
    2:{ zstep. if_cases K3; zify_cond K3; [apply REST|]. zstep. replace (Z_to_bv 64 255) with (Z_to_bv 64 sz) by (f_equal; clear -K3 SZ; lia). apply REST. }
    intros x10.
    zstep. zstep. zstep. do 4 zstep. zstep.
    carve_frame 16%nat ST.
    do 5 zstep. amo_step.
    zstep. zstep. shr0. zstep. zstep. shr0.
    zstep. if_cases K4; zify_cond K4. { exfalso. clear -K4. lia. }
    zstep. shr0.
    zstep. if_cases K5; zify_cond K5. 2:{ exfalso. clear -K5. lia. }
    zstep. zstep. zstep. zstep. zstep. if_cases K6; zify_cond K6. { exfalso. clear -K6 STOB. unfold AIMG_HI in STOB. lia. }
    zstep. zstep. zstep.
    match goal with |- context [Z.shiftr ?e 41] =>
      replace (Z.shiftr e 41) with (8 * tf)%Z
        by (rewrite Z.shiftl_mul_pow2 by lia;
            first [ change 18446744073709551615%Z with (Z.ones 64); rewrite Z.land_ones by lia
                  | change 18446744073709551616%Z with (2^64)%Z ];
            rewrite Z.mod_small by lia; rewrite Z.shiftr_div_pow2 by lia;
            change (2^44)%Z with (8 * 2^41)%Z; rewrite Z.mul_assoc, Z.div_mul by lia; lia)
    end.
    do 3 zstep. zstep.
    zstep. if_cases K7; zify_cond K7. { exfalso. clear -K7 STOB TF. unfold AIMG_HI in STOB. lia. }
    zstep. zstep. zstep. rewrite Z.lor_0_l.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FRM. destruct FRM as [FRM FR2]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FR2.
    remember (STORE + 8 * tf)%Z as FA eqn:EFA.
    zstep. zstep. zstep.
    set (SRC := firstn (Z.to_nat (8 * sz)) (u64s tb)).
    assert (LSRC : length SRC = Z.to_nat (8 * sz)) by (subst SRC; rewrite firstn_length, u64s_length, LTB; lia).
    replace (Z.shiftl sz 3) with (Z.of_nat (length SRC)) by (rewrite LSRC, Z.shiftl_mul_pow2 by lia; lia).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (TBc : bytes_at asegs mc T (SRC ++ skipn (Z.to_nat (8 * sz)) (u64s tb)))
        by (subst SRC; rewrite firstn_skipn; match goal with H : u64arr asegs mc T tb |- _ => exact (proj1 H) end);
      assert (DSTc : rw_cells asegs mc (FA + 8) [CB (length SRC) jf]) by (rewrite LSRC; assumption)
    end.
    zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      eapply evtF_cut;
      [ eapply (imemcpy_specZ RNG) with (src := SRC) (rest := skipn (Z.to_nat (8 * sz)) (u64s tb)) (junk := jf);
        [ eassumption | exact TBc | exact DSTc | reflexivity
        | rewrite length_app, skipn_length, u64s_length, LTB, LSRC; unfold sf_hide in *; lia
        | rewrite LSRC; lia | rewrite length_app, skipn_length, u64s_length, LTB, LSRC; lia | rewrite LSRC; lia
        | rewrite LSRC; eapply rng_sub'; [exact RT | lia] | rewrite LSRC; eapply rng_sub'; [exact RFR | lia] ]
      | post_call asegs mc ]
    end.
    zstep. zstep. zstep.
    replace (Z.land (Z.shiftr tf 16) 18446744073709551600) with 0%Z.
    2:{ change 18446744073709551600%Z with (2^64 - 2^4)%Z. rewrite land_align_down by (shr0; try lia; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
        rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
    zstep. zstep. fold_lits. amo_stepW4. rewrite sx32_lit by lia.
    zstep. zstep. zstep. shr0.
    zstep. zstep. zstep.
    match goal with H : rw_cells asegs _ (bv_unsigned sp + -96) (C8 (Z_to_bv 64 tf) :: ?rest) |- _ =>
      apply (rw_cells_C8_C4C4 asegs _ _ [] rest tf) in H; [cbn [app] in H | lia] end.
    zstep. rewrite sx32_lit by lia. zstep.
    setreg 10%Z (Z_to_bv 64 0)
      ltac:(f_equal; symmetry;
            match goal with |- Z.b2z (Z.lxor ?y 1048576 <? 1)%Z = 0%Z =>
              replace y with (sz + 1 + tf)%Z
                by (try change 4294967295%Z with (Z.ones 32); try change 18446744073709551615%Z with (Z.ones 64);
                    rewrite ?Z.land_ones by lia; try change (2^32)%Z with 4294967296%Z; try change (2^64)%Z with 18446744073709551616%Z;
                    symmetry; Z.div_mod_to_equations; lia) end;
            change 1048576%Z with (2^20)%Z; rewrite zb_lxor_pow2_small by lia;
            replace (_ <? 1) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    zstep. zstep. zstep. try rewrite sx32_lit by lia.
    do 9 zstep.
    zstep. zstep. zstep. if_cases K8; zify_cond K8. { exfalso. clear -K8. lia. }
    do 4 zstep.
    match goal with FR1 : rw_cells asegs _ (bv_unsigned sp + -112) _, ST : stk asegs _ lo _ |- _ => release_frame FR1 ST (bv_unsigned sp + -96)%Z end.
    match goal with FR0 : rw_cells asegs _ (bv_unsigned sp + -96) _, ST : stk asegs _ lo _ |- _ => release_frame FR0 ST (bv_unsigned sp + -32)%Z end.
    match goal with FR : rw_cells asegs _ (bv_unsigned sp + -32) _, ST : stk asegs _ lo _ |- _ => release_frame FR ST (bv_unsigned sp) end.
    match goal with CTF : rw_cells asegs _ Symbols.Asan.s__ZN11__sanitizerL10stackStoreE _ |- _ => cbn [amo_val] in CTF;
      rewrite lit_add_lit in CTF end.
    apply evtF_done. unfold nstore_post. subst FA. unfold sf_hide in *.
    replace (bv_unsigned sp - 112)%Z with (bv_unsigned sp + -112)%Z by lia.
    replace (tf + (sz + 1))%Z with (tf + sz + 1)%Z in * by lia.
    do 16 eexists. split; [reflexivity|].
    repeat match goal with |- _ /\ _ => split end; try assumption.
    - match goal with H : rw_cells asegs _ NDp _ |- _ =>
        rewrite bv_swrap_small in H by (change (bv_half_modulus 32) with 2147483648%Z; lia); exact H end.
    - fold SRC. apply (proj2 (rw_cells_app asegs _ _ [_] _)). split; [assumption|].
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. rewrite <- LSRC. assumption.
  Qed.
End NStore.
End NStoreFile.
Section HashLoop.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a3 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (T sz : Z) (tb : list word).
  Hypothesis TB : u64arr asegs m T tb.
  Hypothesis LTB : length tb = 255%nat.
  Hypothesis SZ : (1 <= sz <= 255)%Z.
  Hypothesis TBB : (0 <= T /\ T + 2040 <= 2^47)%Z.
  Hypothesis RT : rng RNG T 2040.
  Lemma hash_loop : forall (k : nat) (i h : Z) x15 x16 (Q : machine_state -> Prop),
    Z.to_nat (sz - i) = k -> (0 <= i < sz)%Z -> (0 <= h < 2^64)%Z ->
    (forall x15' x16',
       evtF asegs RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 14313749767032793493) (Z_to_bv 64 (T + 8 * sz))
                  (Z_to_bv 64 (mz_adds h (map bv_unsigned (firstn (Z.to_nat (sz - i)) (skipn (Z.to_nat i) tb)))))
                  a3 (Z_to_bv 64 (T + 8 * sz)) x15' x16' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x7ec08) fc None m (seg_rom asegs))) ->
    evtF asegs RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 14313749767032793493) (Z_to_bv 64 (T + 8 * i)) (Z_to_bv 64 h)
               a3 (Z_to_bv 64 (T + 8 * sz)) x15 x16 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x7ebe4) fc None m (seg_rom asegs)).
  Proof using RNG ra sp gp tp t0 t1 t2 s0 s1 a3 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m T sz tb TB LTB SZ
    TBB RT. ltac2:(PinC.pin_clear [@RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a3; @a7; @s2; @s3; @s4; @s5; @s6;
    @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @T; @sz; @tb; @TB; @LTB; @SZ; @TBB; @RT; @Hh; @RD; @S]).
    induction k as [|k IH]; intros i h x15 x16 Q Hk Hi Hh K; [exfalso; lia|].
    destruct (nth_error tb (Z.to_nat i)) as [w|] eqn:NTH. 2:{ exfalso. apply nth_error_None in NTH. rewrite LTB in NTH. lia. }
    pose proof (u64arr_read asegs m T tb i w (wa (T + 8 * i)) TB NTH ltac:(lia) eq_refl) as RD.
    do 8 zstep.
    lazymatch goal with |- context [Z_to_bv 64 (Z.lxor ?a h * ?M)%Z] =>
      replace (Z_to_bv 64 (Z.lxor a h * M)%Z) with (Z_to_bv 64 (mz_add h (bv_unsigned w)))
        by (unfold mz_add, mz_mix; apply Z_to_bv_mod64) end.
    pose proof (mz_add_range h (bv_unsigned w)) as Hh'.
    assert (SK : skipn (Z.to_nat i) tb = w :: skipn (Z.to_nat (i + 1)) tb).
    { replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      clear - NTH. revert NTH. generalize (Z.to_nat i) as n. intros n NTH.
      revert tb NTH. induction n as [|n IHn]; intros [|x l] NTH; cbn in *; try discriminate.
      - injection NTH as ->. reflexivity.
      - apply IHn. exact NTH. }
    zstep. if_cases KB; zify_cond KB.
    - replace (T + 8 * i + 8)%Z with (T + 8 * (i + 1))%Z by lia.
      eapply (IH (i + 1)%Z); [lia | lia | exact Hh' |].
      intros x15' x16'.
      replace (mz_adds (mz_add h (bv_unsigned w)) (map bv_unsigned (firstn (Z.to_nat (sz - (i + 1))) (skipn (Z.to_nat (i + 1)) tb))))
        with (mz_adds h (map bv_unsigned (firstn (Z.to_nat (sz - i)) (skipn (Z.to_nat i) tb)))); [apply K|].
      rewrite SK. replace (Z.to_nat (sz - i)) with (S (Z.to_nat (sz - (i + 1)))) by lia. cbn [firstn map mz_adds fold_left]. reflexivity.
    - replace (T + 8 * i + 8)%Z with (T + 8 * sz)%Z by lia.
      replace (mz_add h (bv_unsigned w)) with (mz_adds h (map bv_unsigned (firstn (Z.to_nat (sz - i)) (skipn (Z.to_nat i) tb)))); [apply K|].
      rewrite SK. replace (Z.to_nat (sz - i)) with 1%nat by lia. cbn. reflexivity.
  Qed.
End HashLoop.
Section FindFile.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Section FindLoop.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s4 s5 s7 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (hsh NODES N : Z) (hs lk sid : Z -> Z).
  Hypothesis Hh : (0 <= hsh < 2^64)%Z.
  Hypothesis HN : (1 <= N < 65536)%Z.
  Hypothesis MI : mem_inv asegs m.
  Hypothesis CMAP : rw_cells asegs m MAP1 [C8 (Z_to_bv 64 NODES)].
  Hypothesis CN : forall i, (1 <= i <= N)%Z ->
    rw_cells asegs m (NODES + 16 * i) [C8 (Z_to_bv 64 (hs i)); C4 (Z_to_bv 64 (lk i)); C4 (Z_to_bv 64 (sid i))].
  Hypothesis NB : (AIMG_HI <= NODES /\ NODES + 1048576 <= ATOP /\ NODES mod 4096 = 0)%Z.
  Hypothesis LK : lk_ok lk N.
  Hypothesis HS : forall i, (1 <= i <= N)%Z -> (0 <= hs i < 2^64)%Z.
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RNODES : rng RNG NODES 1048576.
  #[warnings="-notation-for-abbreviation"] Notation ST_AT pc x10 x11 x12 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 x10 x11 x12 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 hsh) s4 s5 (Z_to_bv 64 0xffff) s7 (Z_to_bv 64 MAP1) s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom asegs)).
  Lemma find_loop : forall (k : nat) (j : Z) x10 x12 (Q : machine_state -> Prop),
    (Z.to_nat j <= k)%nat -> (0 <= j <= N)%Z ->
    (forall j' x11 x12', (1 <= j' <= N)%Z -> hs j' = hsh -> In j' (chain lk j) ->
       evtF asegs RNG Q (ST_AT 0x7ed78 (Z_to_bv 64 j') x11 x12')) ->
    (forall x10' x12', Forall (fun j' => hs j' <> hsh) (chain lk j) ->
       evtF asegs RNG Q (ST_AT 0x7eccc x10' (Z_to_bv 64 0) x12')) ->
    evtF asegs RNG Q (ST_AT 0x7ec74 x10 (Z_to_bv 64 j) x12).
  Proof using rc RNG ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s4 s5 s7 s9 s10 s11 t3 t4 t5 t6 F fc m hsh NODES N hs
    lk sid Hh HN CMAP CN NB LK HS RI RNODES. ltac2:(PinC.pin_clear [@rc; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0;
    @s1; @a3; @a4; @a5; @a6; @a7; @s2; @s4; @s5; @s7; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @hsh; @NODES;
    @N; @hs; @lk; @sid; @Hh; @HN; @CMAP; @CN; @NB; @LK; @HS; @RI; @RNODES; @NODE; @sz]).
    unfold AIMG_HI, MAP1 in *.
    induction k as [|k IH]; intros j x10 x12 Q Hk Hj FOUND ABSENT.
    - assert (j = 0%Z) by lia. subst j.
      zstep. if_cases K0; zify_cond K0. 2:{ exfalso. clear -K0. lia. }
      apply ABSENT. rewrite chain_0. constructor.
    - destruct (Z.eq_dec j 0) as [->|NZ].
      { zstep. if_cases K0; zify_cond K0. 2:{ exfalso. clear -K0. lia. } apply ABSENT. rewrite chain_0. constructor. }
      pose proof (CN j ltac:(lia)) as NODE. pose proof (LK j ltac:(lia)) as LKj. pose proof (HS j ltac:(lia)) as HSj.
      pose proof (chain_cons lk N j LK ltac:(lia)) as CC.
      zstep. if_cases K0; zify_cond K0. { exfalso; lia. }
      zstep. zstep.
      replace (bv_swrap 32 (Z.shiftr (bv_wrap 32 j) 16)) with 0%Z
        by (rewrite bv_wrap_small by (change (bv_modulus 32) with 4294967296%Z; lia); rewrite Z.shiftr_div_pow2, Z.div_small by lia; reflexivity).
      do 3 zstep.
      zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
      do 5 zstep.
      setreg 11%Z (Z_to_bv 64 (NODES + 16 * j))
        ltac:(f_equal; rewrite Z.mod_small by lia; change 65535%Z with (Z.ones 16); rewrite Z.land_ones by lia;
              rewrite Z.mod_small by lia; rewrite Z.shiftl_mul_pow2 by lia; lia).
      remember (NODES + 16 * j)%Z as NA eqn:ENA.
      zstep. zstep. rewrite sx32_lit by lia.
      subst NA.
      zstep. if_cases K2; zify_cond K2.
      +
        eapply (IH (lk j)); [lia | lia | |].
        * intros j' x11 x12' H1 H2 H3. apply FOUND; [exact H1 | exact H2 |]. rewrite CC. right. exact H3.
        * intros x10' x12' FA. apply ABSENT. rewrite CC. constructor; [| exact FA]. clear -K2. intros E. apply K2. rewrite E. reflexivity.
      +
        zstep. apply FOUND; [lia | | rewrite CC; left; reflexivity]. clear -K2 Hh HSj. first [exact K2 | symmetry; exact K2 | lia].
  Qed.
End FindLoop.
End FindFile.
End CANSEC3.
End F_adepot1.
Module F_adepot.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import MachineStepsAndNumberGoals.ZBridge.
Import Bytes_data.Bytes.
Import StepFAndExecF.StepF.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AKit.
Import C8_1_general.AKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AKit
    AFreeModelAnd4More.ShadowTac
  AsanRuntimeState.ADepot_iface BothRuntimeState_general.ADepot AsanRuntimeState.ADepot.
Import C8_Iface_general.ADepot C7_Iface.ADepot.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  ADepotKit.
Import C8_1_general.F_adepot1 C7_1.F_adepot1.
Import STRW_memsetAndRunDraw.RunDraw.
Import WalkAndLiaTier0U.LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::=
  tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::=
  lia3_u.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= C8_1_general.F_adepot1.solve_load_of_F_adepot1.
Local Ltac solve_store ::= solve_store_guarded.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma bkt_offset : forall h, (0 <= h)%Z ->
  Z.shiftr ((Z.shiftl h 44) mod 18446744073709551616) 42 = (4 * bkt h)%Z.
Proof using . ltac2:(PinC.pin_clear [@m; @RNG; @F; @pc; @fc; @sz]).
  intros h Hh. unfold bkt. rewrite Z.shiftl_mul_pow2 by lia.
  change 18446744073709551616%Z with (2^20 * 2^44)%Z.
  rewrite Zmult_mod_distr_r. rewrite Z.shiftr_div_pow2 by lia.
  change (2^44)%Z with (4 * 2^42)%Z. rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.
Lemma bkt_offset_land : forall h, (0 <= h)%Z ->
  Z.shiftr (Z.land (Z.shiftl h 44) 18446744073709551615) 42 = (4 * bkt h)%Z.
Proof using . ltac2:(PinC.pin_clear [@m; @RNG; @F; @pc; @fc; @sz]).
  intros h Hh. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2^64)%Z with 18446744073709551616%Z. apply bkt_offset. exact Hh.
Qed.
Lemma amo_add_w_le4_gen : forall tf (c : bv 32), (0 <= tf)%Z -> (tf + bv_unsigned c < 2^32)%Z ->
  Z_to_le_bytes 4 (bv_unsigned (amo_val AMO_ADD (bv_extract 0 32 (le_bytes_to_word (le4 (Z_to_bv 64 tf)))) c))
  = le4 (Z_to_bv 64 (tf + bv_unsigned c)).
Proof using . ltac2:(PinC.pin_clear [@m; @RNG; @F; @pc; @fc; @sz]).
  intros tf c H0 H2. pose proof (bv_unsigned_in_range 32 c) as HC. unfold bv_modulus in HC. change (2 ^ Z.of_N 32)%Z with (2^32)%Z in HC.
  unfold le4 at 2. rewrite unsigned_lit by lia. f_equal.
  cbn [amo_val]. rewrite bv_add_unsigned.
  assert (E1 : bv_unsigned (bv_extract 0 32 (le_bytes_to_word (le4 (Z_to_bv 64 tf)))) = tf).
  { rewrite bv_extract_unsigned. rewrite le_bytes_to_word_le4. rewrite unsigned_lit by lia.
    rewrite Z.shiftr_0_r. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with (2^32)%Z. rewrite !Z.mod_small by lia. reflexivity. }
  rewrite E1. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with (2^32)%Z. rewrite Z.mod_small by lia. reflexivity.
Qed.
End CANSEC1.
Ltac amo_stepW4c :=
  lazymatch goal with
  | |- evtF ?segs ?RNG ?Q (MS ?R ?F (Z_to_bv 64 ?pc) ?fc ?rv ?m ?ro) =>
    let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
    lazymatch fw with Some ?w =>
    let d := eval vm_compute in (decode_any w) in
    lazymatch d with Some (?i, ?sz) =>
      eapply (evtF_step_acc segs RNG);
      [ reflexivity
      | rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro w i sz) by (vm_compute; reflexivity);
        exec_cbv; amo_decide; exec_cbv; simp_is_x0; simp_regs; vnorm_for i;
        try solve_load; try solve_store; reflexivity
      | solve_accs
      | simp_regs; vnorm_for i;
        erewrite amo_add_w_le4_gen;
        [ match goal with |- context [le4 (Z_to_bv 64 (_ + bv_unsigned ?c))] =>
            let v := eval vm_compute in (bv_unsigned c) in change (bv_unsigned c) with v end;
          mem_after_store_opt
        | lia
        | match goal with |- context [bv_unsigned ?c] =>
            let v := eval vm_compute in (bv_unsigned c) in change (bv_unsigned c) with v end; lia ] ]
    end end
  end.
Notation WFINE sp BA NDp FA sz :=
  ([(sp + -1024, sp); (BA, BA + 4); (6006872, 6006872 + 4); (NDp, NDp + 16);
    (Symbols.Asan.s__ZN11__sanitizerL10stackStoreE, Symbols.Asan.s__ZN11__sanitizerL10stackStoreE + 8); (1747040,
      1747040 + 4); (FA, FA + 8 * (sz + 1))]%Z) (only parsing).
Section CANSEC2.
Context {rc : runConstT}.
Lemma dcells_ins : forall L D m m' (sp h v sid : Z) (u : list Z) csF,
  let N := dN D in let tf := dtf D in let b0 := bkt h in
  let BA := (TAB + 4 * b0)%Z in let NDp := (al_nodes L + 16 * (N + 1))%Z in let FA := (al_store L + 8 * tf)%Z in
  let sz := Z.of_nat (length u) in
  dcells L D m -> dlayout L -> (ATOP <= sp - 1024)%Z -> (sp <= 2^64)%Z -> (0 <= h)%Z ->
  (1 <= N)%Z -> (16 * (N + 2) <= 1048576)%Z -> (0 <= tf)%Z -> (8 * (tf + sz + 1) <= 8388608)%Z ->
  munch (WFINE sp BA NDp FA sz) m m' -> wmono asegs m m' ->
  rw_cells asegs m' BA [C4 (Z_to_bv 64 (N + 1))] ->
  rw_cells asegs m' NUNIQ [C4 (Z_to_bv 64 (N + 1))] ->
  rw_cells asegs m' NDp [C8 (Z_to_bv 64 h); C4 (Z_to_bv 64 v); C4 (Z_to_bv 64 sid)] ->
  rw_cells asegs m' SSTF [C8 (Z_to_bv 64 (tf + sz + 1))] ->
  rw_cells asegs m' SSST [C4 (Z_to_bv 64 (tf + sz + 1))] ->
  rw_cells asegs m' SSPTR [C8 (Z_to_bv 64 (al_store L))] ->
  rw_cells asegs m' MAP1 [C8 (Z_to_bv 64 (al_nodes L))] ->
  rw_cells asegs m' FA csF -> Z.of_nat (cells_size csF) = (8 * (sz + 1))%Z ->
  dcells L (dins D b0 h v sid sz) m'.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @L; @m; @sp; @sz; @LN0; @LN1; @LS0; @LS1; @RNG; @F; @pc; @fc]).
  intros L D m m' sp h v sid u csF N tf b0 BA NDp FA sz DC LY SPL SPH Hh N1 NR TF0 TFR MU WM CBA CNU CND CTF CST CPTR CMAP CFA SF.
  assert (HB : (0 <= b0 < 1048576)%Z) by (subst b0; unfold bkt; apply Z.mod_pos_bound; lia).
  destruct DC as (_ & _ & _ & _ & _ & CT & CN & SKN & SKS).
  pose proof LY as (_ & _ & LN0 & LN1 & LS0 & LS1 & DISJ). unfold AIMG_HI, TAB, NUNIQ, MAP1, SSTF, SSPTR, SSST in *.
  subst N tf BA NDp FA.
  assert (OUT : forall x,
    ((Symbols.Asan.s__ZN11__sanitizerL8theDepotE <= x < Symbols.Asan.s__ZN11__sanitizerL8theDepotE + 4 * 1048576
      /\ ~ (Symbols.Asan.s__ZN11__sanitizerL8theDepotE + 4 * b0 <= x < Symbols.Asan.s__ZN11__sanitizerL8theDepotE + 4 *
      b0 + 4))
     \/ (al_nodes L + 16 <= x < al_nodes L + 1048576 /\ ~ (al_nodes L + 16 * (dN D + 1) <= x < al_nodes L + 16 * (dN D + 1) + 16))
     \/ (al_store L <= x < al_store L + 8388608 /\ ~ (al_store L + 8 * dtf D <= x < al_store L + 8 * dtf D + 8 * (sz + 1))))%Z ->
    m' (wa x) = m (wa x)).
  { intros x Hx. apply (munch_point _ m m' x MU); [lia|]. cbn [outside]. lia. }
  clear MU.
  split; [exact CTF|]. split; [exact CPTR|]. split; [exact CST|]. split; [exact CNU|]. split; [exact CMAP|].
  split.
  { intros b Hb. cbn [dhd dins]. destruct (Z.eqb_spec b b0) as [->|NE]; [exact CBA|].
    eapply rw_cells_agree; [exact (CT b Hb) | | exact WM]. intros x Hx. apply OUT. unfold TAB in Hx. cbn in Hx. left. lia. }
  split.
  { intros i Hi. cbn [dN dhs dlk dsid dins] in Hi |- *. destruct (Z.eqb_spec i (dN D + 1)) as [->|NE]; [exact CND|].
    eapply rw_cells_agree; [exact (CN i ltac:(lia)) | | exact WM]. intros x Hx. apply OUT. cbn in Hx. right; left. lia. }
  split.
  { cbn [dN dins]. destruct (stk_split asegs m _ (al_nodes L + 16 * (dN D + 1 + 1)) _ SKN ltac:(lia)) as [_ SK2].
    eapply stk_agree; [exact SK2 | | exact WM]. intros x Hx. apply OUT. right; left. lia. }
  { destruct (stk_split asegs m _ (al_store L + 8 * dtf D) _ SKS ltac:(lia)) as [SK1 SK23].
    destruct (stk_split asegs m _ (al_store L + 8 * dtf D + 8 * (sz + 1)) _ SK23 ltac:(lia)) as [_ SK3].
    apply (stk_merge asegs m' _ (al_store L + 8 * dtf D)); [| | lia].
    - eapply stk_agree; [exact SK1 | | exact WM]. intros x Hx. apply OUT. right; right. lia.
    - apply (stk_merge asegs m' _ (al_store L + 8 * dtf D + 8 * (sz + 1))); [| | lia].
      + pose proof (stk_of_rw_cells asegs m' _ _ CFA) as SKF. rewrite SF in SKF. exact SKF.
      + eapply stk_agree; [exact SK3 | | exact WM]. intros x Hx. apply OUT. right; right. lia. }
Qed.
Section PUT.
  Variables (L : alayout) (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo T sz pc : Z) (tb : list word) (tr : list Z).
  Hypothesis ST : stk asegs m lo (bv_unsigned sp).
  Hypothesis ALO : (ATOP <= lo)%Z.
  Hypothesis LO : (lo <= bv_unsigned sp - 1024)%Z.
  Hypothesis MI : mem_inv asegs m.
  Hypothesis TP : tp = Z_to_bv 64 ATP.
  Hypothesis A0 : a0 = Z_to_bv 64 T.
  Hypothesis A1 : a1 = Z_to_bv 64 sz.
  Hypothesis SZ1 : sz = (1 + Z.of_nat (length tr))%Z.
  Hypothesis SZ2 : (sz <= 255)%Z.
  Hypothesis TB : u64arr asegs m T tb.
  Hypothesis LTB : length tb = 255%nat.
  Hypothesis TR : map bv_unsigned (firstn (S (length tr)) tb) = pc :: tr.
  Hypothesis INU : In (pc :: tr) (al_U L).
  Hypothesis SPT : (bv_unsigned sp <= T)%Z.
  Hypothesis T47 : (T + 2040 <= 2^47)%Z.
  Hypothesis AD : ADEPOTi L m.
  Hypothesis LN0 : (AIMG_HI <= al_nodes L)%Z.
  Hypothesis LN1 : (al_nodes L + 1048576 <= ATOP)%Z.
  Hypothesis LS0 : (AIMG_HI <= al_store L)%Z.
  Hypothesis LS1 : (al_store L + 8388608 <= ATOP)%Z.
  Hypothesis RI : rng RNG 0x10000 0x66e000.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RT : rng RNG T 2040.
  Hypothesis RNODES : rng RNG (al_nodes L) 1048576.
  Hypothesis RSTORE : rng RNG (al_store L) 8388608.
  Notation POST := (depot_put_post L ADEPOTi ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).
  Lemma put_body :
    evtF asegs RNG POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE) fc None m (seg_rom asegs)).
  Proof using rc L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
    fc m lo T sz pc tb tr ST ALO LO MI A0 A1 SZ1 SZ2 TB LTB TR INU SPT T47 AD LN0 LN1 LS0 LS1 RI RSTK RT RNODES RSTORE.
    ltac2:(PinC.pin_clear [@rc; @L; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5;
    @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @lo; @T; @sz; @pc;
    @tb; @tr; @ST; @ALO; @LO; @MI; @A0; @A1; @SZ1; @SZ2; @TB; @LTB; @TR; @INU; @SPT; @T47; @AD; @LN0; @LN1; @LS0; @LS1;
    @RI; @RSTK; @RT; @RNODES; @RSTORE]).
    assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    unfold AIMG_HI in *.
    assert (RSTK' : rng RNG (bv_unsigned sp + -1024) 1024) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (SZ : (1 <= sz <= 255)%Z) by lia.
    assert (LU : Z.of_nat (length (pc :: tr)) = sz) by (cbn [length]; lia).
    destruct AD as (D & WF & DC & LY). pose proof DC as DC0. pose proof LY as LY0.
    pose proof WF as (N1 & LK & HD & ND & CMP & TF0 & TFB & NB).
    destruct DC as (CTF & CPTR & CST & CNU & CMAP & CT & CN & SKN & SKS).
    unfold TAB, NUNIQ, MAP1, SSTF, SSPTR, SSST in *.
    remember (al_nodes L) as NODES eqn:ENODES. remember (al_store L) as STORE eqn:ESTORE.
    pose proof (CNT_nonneg (al_U L) (dhs D) (Z.to_nat (dN D))) as CNT0.
    pose proof (BUD_nonneg (al_U L) (dhs D) (Z.to_nat (dN D))) as BUD0.
    remember (dN D) as N eqn:EN. remember (dtf D) as tf eqn:ETF.
    assert (BN : (1 <= N < 65536 /\ 0 <= tf < 1048576)%Z) by lia.
    clear TFB NB CNT0 BUD0.
    destruct LY as (AN & AS & _ & _ & _ & _ & DISJ). rewrite <- ENODES in AN. rewrite <- ESTORE in AS, DISJ. box DISJ.
    pose proof (mz_init_range sz) as HR0.
    remember (mz_adds (mz_init sz) (pc :: tr)) as HA eqn:EHA.
    pose proof (mz_adds_range (pc :: tr) (mz_init sz) HR0) as HRA. rewrite <- EHA in HRA.
    pose proof (mz_fin_range HA) as HRH. remember (mz_fin HA) as HSH eqn:EHSH.
    assert (HU : hashU (pc :: tr) = HSH).
    { rewrite EHSH, EHA. unfold hashU. rewrite LU. reflexivity. }
    assert (HB : (0 <= bkt HSH < 1048576)%Z) by (unfold bkt; apply Z.mod_pos_bound; lia).
    remember (bkt HSH) as b0 eqn:EB0.
    pose proof (CT b0 HB) as CB0. destruct (HD b0 HB) as [VR VB]. remember (dhd D b0) as v eqn:EV.
    remember (Symbols.Asan.s__ZN11__sanitizerL8theDepotE + 4 * b0)%Z as BA eqn:EBA.
    remember (NODES + 16 * (N + 1))%Z as NDp eqn:ENDp.
    remember (STORE + 8 * tf)%Z as FA eqn:EFA.
    pose proof (munch_refl [(bv_unsigned sp + -1024, bv_unsigned sp)]%Z m) as MU1.
    pose proof (munch_refl (WFINE (bv_unsigned sp) BA NDp FA sz) m) as MU2.
    pose proof (wmono_refl asegs m) as WM.
    subst a0 a1.
    do 8 zstep.
    carve_frame 112%nat ST.
    do 16 zstep. zstep. change (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true; cbv iota.
    zstep. zstep. zstep. if_cases K1; zify_cond K1.
    { exfalso. clear -K1 SZ. rewrite Z.add_0_r in K1. rewrite bv_swrap_small in K1 by (change (bv_half_modulus 32) with 2147483648%Z; lia).
      rewrite Z.mod_small in K1 by lia. lia. }
    zstep. if_cases K2; zify_cond K2. { exfalso. clear -K2 SPT LO LO0. lia. }
    do 14 zstep.
    setreg 12%Z (Z_to_bv 64 (mz_init sz))
      ltac:(f_equal; unfold mz_init;
            first [ replace (Z.land sz 4294967295) with sz by (change 4294967295%Z with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity)
                  | rewrite (Z.mod_small sz 4294967296) by lia
                  | idtac ];
            reflexivity).
    setreg 13%Z (Z_to_bv 64 0) ltac:(f_equal; rewrite Z.shiftr_div_pow2, Z.div_small by lia; reflexivity).
    setreg 14%Z (Z_to_bv 64 (T + 8 * sz))
      ltac:(f_equal;
            first [ replace (Z.land sz 4294967295) with sz by (change 4294967295%Z with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity)
                  | rewrite (Z.mod_small sz 4294967296) by lia
                  | idtac ];
            rewrite Z.shiftl_mul_pow2 by lia; lia).
    setreg 11%Z (Z_to_bv 64 (T + 8 * 0)) ltac:(f_equal; lia).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      eapply (hash_loop RNG) with (m := mc) (tb := tb) (k := Z.to_nat sz) (i := 0%Z);
      [ eassumption | exact LTB | exact SZ | lia | exact RT | lia | lia | exact HR0 | ]
    end.
    intros x15' x16'.
    replace (map bv_unsigned (firstn (Z.to_nat (sz - 0)) (skipn (Z.to_nat 0) tb))) with (pc :: tr)
      by (rewrite <- TR, Z.sub_0_r; replace (Z.to_nat sz) with (S (length tr)) by lia; reflexivity).
    rewrite <- EHA.
    do 16 zstep.
    setreg 19%Z (Z_to_bv 64 (mz_fin HA)) ltac:(reflexivity). rewrite <- EHSH.
    do 3 zstep.
    match goal with |- context [Z.shiftr ?e 42] =>
      replace (Z.shiftr e 42) with (4 * bkt HSH)%Z by (symmetry; first [apply bkt_offset | apply bkt_offset_land]; lia) end.
    rewrite <- EB0. rewrite <- EBA.
    zstep. rewrite sx32_lit by lia.
    zstep. zstep. fold_lits. zstep.
    zstep. setreg 25%Z (Z_to_bv 64 v) ltac:(f_equal; change 2147483647%Z with (Z.ones 31); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    zstep. zstep. fold_lits. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (CN1 : forall i, (1 <= i <= N)%Z ->
        rw_cells asegs mc (NODES + 16 * i) [C8 (Z_to_bv 64 (dhs D i)); C4 (Z_to_bv 64 (dlk D i)); C4 (Z_to_bv 64 (dsid D i))])
        by (intros i Hi; apply (rw_cells_transport asegs [(bv_unsigned sp + -1024, bv_unsigned sp)]%Z m mc);
            [apply CN; exact Hi | exact MU1 | exact WM | cbn [disjoint_from fst snd cells_size csize Nat.add]; lia])
    end.
    eapply (find_loop RNG) with (N := N) (hs := dhs D) (lk := dlk D) (sid := dsid D) (k := Z.to_nat v) (j := v);
      [ exact HRH | lia | exact CMAP | exact CN1 | unfold AIMG_HI; lia | exact LK
      | intros i Hi; exact (proj1 (ND i Hi)) | exact RI | exact RNODES | lia | lia | |].
    {
      intros j' x11 x12' Hj' Hhs Hin.
      do 13 zstep.
      release_frame FR ST (bv_unsigned sp).
      apply evtF_done. unfold depot_put_post. exists j'. do 15 eexists. split; [reflexivity|].
      split. { eapply munch_weaken; [| exact MU1]. unfold sub_fp. cbn [outside]. intros x Hx. lia. }
      split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [lia|].
      eapply (adepot_frame L m _ [(bv_unsigned sp + -1024, bv_unsigned sp)]%Z); [exact AD | exact MU1 | assumption |].
      constructor; [| constructor]. cbn [fst snd]. intros a Ha. subst NODES STORE. lia. }
    intros x10' x12' FA0. cbv delta [MAP1].
    assert (FA1 : Forall (fun j => dhs D j <> HSH) (chain (dlk D) (dhd D (bkt HSH)))) by (rewrite <- EB0, <- EV; exact FA0).
    pose proof (dwf_absent_budget (al_U L) D (pc :: tr) HSH WF INU HU FA1) as BUDG.
    rewrite LU, <- ETF, <- EN in BUDG. destruct BUDG as [BTF BNN].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      destruct (stk_split asegs mc _ (NDp + 16) _ SKN ltac:(lia)) as [SKa SKN'];
      destruct (stk_carve asegs mc _ _ 16 SKa ltac:(lia)) as [_ [jn NODEC]];
      replace (NDp + 16 - Z.of_nat 16)%Z with NDp in NODEC by lia;
      apply (rw_cells_split_CB asegs mc NDp [] 16 jn [] [8;4;4]%nat) in NODEC; [| reflexivity]; cbn [mk_CB_cells app] in NODEC;
      destruct (stk_split asegs mc _ FA _ SKS ltac:(lia)) as [SKS1 SKS23];
      destruct (stk_split asegs mc _ (FA + 8 * (sz + 1)) _ SKS23 ltac:(lia)) as [SKSm SKS3];
      destruct (stk_carve asegs mc _ _ (Z.to_nat (8 * (sz + 1))) SKSm ltac:(lia)) as [_ [jf FRC]];
      replace (FA + 8 * (sz + 1) - Z.of_nat (Z.to_nat (8 * (sz + 1))))%Z with FA in FRC by lia;
      apply (rw_cells_split_CB asegs mc FA [] _ jf [] [8; Z.to_nat (8 * sz)]%nat) in FRC; [| cbn [sum_nat]; lia]; cbn [mk_CB_cells app] in FRC
    end.
    clear SKa SKSm MU1 CN1.
    zstep. zstep.
    name_sp sp (-112)%Z.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      eapply evtF_cut;
      [ eapply (lock_body RNG) with (lo := lo) (B := BA) (v := v);
        [ eassumption | rewrite Hsp; exact ST | rewrite Hsp; lia | unfold AIMG_HI; lia | reflexivity | exact CB0 | lia
        | unfold TAB, NUNIQ; lia | rewrite Hsp; eapply rng_sub'; [exact RSTK | lia] | eapply rng_sub'; [exact RI | lia] ]
      | post_call asegs mc ]
    end.
    unname_sp.
    zstep. zstep. if_cases K3; zify_cond K3. 2:{ exfalso. clear -K3. lia. }
    zstep. zstep. fold_lits. zstep.
    amo_stepW4c. rewrite sx32_lit by lia.
    zstep. rewrite bv_swrap_small by (change (bv_half_modulus 32) with 2147483648%Z; lia).
    zstep. zstep.
    setreg 9%Z (Z_to_bv 64 (N + 1))
      ltac:(f_equal; first [ rewrite Z.mod_small by lia; reflexivity
                           | change 4294967295%Z with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity ]).
    zstep. if_cases K4; zify_cond K4. { exfalso. clear -K4 BN. lia. }
    zstep. zstep. shr0.
    zstep. zstep. fold_lits. zstep. zstep. if_cases K5; zify_cond K5. { exfalso. clear -K5 LN0. lia. }
    zstep. setreg 11%Z (Z_to_bv 64 (N + 1)) ltac:(f_equal; change 65535%Z with (Z.ones 16); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    zstep. zstep. setreg 9%Z (Z_to_bv 64 NDp) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    zstep. zstep. zstep. zstep. zstep.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FR. destruct FR as [FRa FRbc].
    cbn [cells_size csize Nat.add] in FRbc. change (Z.of_nat 8) with 8%Z in FRbc.
    replace (bv_unsigned sp + -112 + 8)%Z with (bv_unsigned sp + -104)%Z in FRbc by lia.
    apply (proj1 (rw_cells_app asegs _ _ [_; _] _)) in FRbc. destruct FRbc as [FRb FRc].
    cbn [cells_size csize Nat.add] in FRc. change (Z.of_nat 16) with 16%Z in FRc.
    replace (bv_unsigned sp + -104 + 16)%Z with (bv_unsigned sp + -88)%Z in FRc by lia.
    apply (rw_cells_C8_C4C4 asegs _ _ [_] [] sz) in FRb; [cbn [app] in FRb | lia].
    unbox DISJ.
    name_sp sp (-112)%Z.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      eapply evtF_cut;
      [ eapply (nstore_body RNG) with (lo := lo) (NDp := NDp) (AR := (bv_unsigned sp + -104)%Z) (T := T) (sz := sz) (tf := tf)
                                      (STORE := STORE) (HW := Z_to_bv 64 HSH) (tb := tb);
        [ eassumption | rewrite Hsp; eassumption | rewrite Hsp; lia | atop_facts; lia | reflexivity | reflexivity | reflexivity
        | exact FRb | rewrite Hsp; lia | exact NODEC | exact CTF | exact CPTR | exact CST | rewrite EFA in FRC; exact FRC | eassumption | exact LTB | exact SZ
        | lia | lia | unfold AIMG_HI; lia | unfold AIMG_HI; lia | lia
        | exact RI | rewrite Hsp; eapply rng_sub'; [exact RSTK | lia] | eapply rng_sub'; [exact RSTK' | lia]
        | eapply rng_sub'; [exact RNODES | lia] | eapply rng_sub'; [exact RSTORE | lia] | exact RT ]
      | let ms' := fresh "ms'" in let PO := fresh "PO" in
        intros ms' PO; cbv beta delta [nstore_post SSTF SSST] in PO; revert ms' PO; post_call asegs mc ]
    end.
    unname_sp.
    zstep. zstep. zstep. zstep.
    zstep. change (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true; cbv iota.
    do 13 zstep.
    match goal with H : stk asegs _ lo _ |- _ => rename H into STK end.
    release_frame FRa STK (bv_unsigned sp + -104)%Z.
    release_frame FRb STK (bv_unsigned sp + -88)%Z.
    release_frame FRc STK (bv_unsigned sp).
    apply evtF_done. unfold depot_put_post. exists (N + 1)%Z. do 15 eexists. split; [reflexivity|].
    split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn [outside]. intros ax Hax. subst NODES STORE. lia. }
    split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [lia|].
    exists (dins D b0 HSH v (tf + 1) (Z.of_nat (length (pc :: tr)))). split; [| split; [| exact LY0]].
    - rewrite EB0, EV, EB0. eapply dwf_insert; [exact WF | exact INU | exact HU | reflexivity | rewrite <- EB0, <- EV; exact FA0 | lia].
    - rewrite EB0.
      lazymatch goal with |- dcells _ _ ?mf => eapply (dcells_ins L D m mf (bv_unsigned sp) HSH v (tf + 1)%Z (pc :: tr)) end.
      all: cbv zeta; unfold TAB, NUNIQ, MAP1, SSTF, SSPTR, SSST.
      all: rewrite <- ?ENODES, <- ?ESTORE, <- ?EN, <- ?ETF, ?LU, <- ?EB0.
      all: rewrite <- ?EBA, <- ?ENDp, <- ?EFA.
      all: try assumption. all: try lia.
      { rewrite EFA. eassumption. }
      cbn [cells_size csize Nat.add]. lia.
  Qed.
End PUT.
Theorem adepot_put : depot_put_stmt ADEPOTi.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @m; @RNG; @F; @pc; @fc; @sz]). unfold depot_put_stmt. intros. eapply
  put_body; eassumption. Qed.
Definition adepot_iface : ADepotIface := mkADepotIface ADEPOTi adepot_put adepot_frame.
End CANSEC2.
End F_adepot.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require UnwQShared.
Module F_aunwind.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require UnwQShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN6__asan10AsanInitedEv_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN6__asan10AsanInitedEv
  (P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanInitedEv_items
  Symbols.Asan.s__ZN6__asanL11asan_initedE).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN6__asan16GetCurrentThreadEv_code_A : OffsetPairAnd3More.CodeAt.code_ok
  asegs
  Symbols.Asan.s__ZN6__asan16GetCurrentThreadEv
  (P3CodeAnd17More.UnwQSharedCode._ZN6__asan16GetCurrentThreadEv_items
  Symbols.Asan.s__ZN6__asan10AsanTSDGetEv).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN6__asan10AsanThread9stack_topEv_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN6__asan10AsanThread9stack_topEv
  P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanThread9stack_topEv_items.
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN6__asan10AsanThread12stack_bottomEv_code_A :
  OffsetPairAnd3More.CodeAt.code_ok
  asegs Symbols.Asan.s__ZN6__asan10AsanThread12stack_bottomEv
  P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanThread12stack_bottomEv_items.
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj
  (P3CodeAnd17More.UnwQSharedCode._ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_items
  Symbols.Asan.Sec.s_got_p40 Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv Symbols.Asan.Sec.s_rodata_pe6f2
  Symbols.Asan.Sec.s_rodata_pbb32 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy 0x1400d).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  (P3CodeAnd17More.UnwQSharedCode._ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_items
  Symbols.Asan.s__ZN6__asan10AsanInitedEv Symbols.Asan.s__ZN6__asan16GetCurrentThreadEv
  Symbols.Asan.s__ZN6__asan10AsanThread9stack_topEv Symbols.Asan.s__ZN6__asan10AsanThread12stack_bottomEv
  Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb
  (P3CodeAnd17More.UnwQSharedCode._ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_items
  Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj
  Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj
  Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN6__asan10AsanTSDGetEv_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN6__asan10AsanTSDGetEv
  (P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanTSDGetEv_items
  Symbols.Asan.s__ZN6__asanL14tsd_key_initedE Symbols.Asan.s___pthread_getspecific Symbols.Asan.Sec.s_rodata_pb6f4
  Symbols.Asan.Sec.s_rodata_p168b Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma tss_get_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s___pthread_getspecific
    P3CodeAnd17More.UnwQSharedCode.tss_get_items.
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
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
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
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
Lemma asan_inited_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells asegs m Symbols.Asan.s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN6__asan10AsanInitedEv) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.UnwQShared.asan_inited_spec _ asegs
    Symbols.Asan.s__ZN6__asan10AsanInitedEv Symbols.Asan.s__ZN6__asanL11asan_initedE
    (proj1 _ZN6__asan10AsanInitedEv_code_A) (proj2 _ZN6__asan10AsanInitedEv_code_A)) as LT.
  link_fill LT.
Qed.
Lemma get_current_thread_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (ctx t lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  rw_cells asegs m Symbols.Asan.s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m Symbols.Asan.s__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] ->
  rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF asegs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 t) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN6__asan16GetCurrentThreadEv) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.UnwQShared.get_current_thread_spec _
    asegs
    Symbols.Asan.s__ZN6__asan10AsanInitedEv Symbols.Asan.s__ZN6__asan16GetCurrentThreadEv
    Symbols.Asan.s__ZN6__asan10AsanThread9stack_topEv Symbols.Asan.s__ZN6__asan10AsanThread12stack_bottomEv
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb Symbols.Asan.s__ZN6__asan10AsanTSDGetEv
    Symbols.Asan.s___pthread_getspecific Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv Symbols.Asan.Sec.s_rodata_pe6f2
    Symbols.Asan.Sec.s_rodata_pbb32 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy 0x1400d
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj Symbols.Asan.Sec.s_rodata_pb6f4
    Symbols.Asan.Sec.s_rodata_p168b Symbols.Asan.Sec.s_got_p40 Symbols.Asan.s__ZN6__asanL14tsd_key_initedE
    Symbols.Asan.s__ZN6__asanL11asan_initedE Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE 0x65bae0
    Symbols.Asan.s___pthread_tsd_main (proj1 _ZN6__asan10AsanInitedEv_code_A) (proj2 _ZN6__asan10AsanInitedEv_code_A)
    (proj1 _ZN6__asan16GetCurrentThreadEv_code_A) (proj2 _ZN6__asan16GetCurrentThreadEv_code_A) (proj1
    _ZN6__asan10AsanThread9stack_topEv_code_A) (proj2 _ZN6__asan10AsanThread9stack_topEv_code_A) (proj1
    _ZN6__asan10AsanThread12stack_bottomEv_code_A) (proj2 _ZN6__asan10AsanThread12stack_bottomEv_code_A) (proj1
    _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_code_A) (proj2
    _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_code_A) (proj1
    _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_code_A) (proj2
    _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_code_A) (proj1
    _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_code_A) (proj2
    _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_code_A) (proj1 _ZN6__asan10AsanTSDGetEv_code_A) (proj2
    _ZN6__asan10AsanTSDGetEv_code_A) (proj1 tss_get_code_A) (proj2 tss_get_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
Notation unwind_impl_W sp S t :=
  ([(bv_unsigned sp - 160, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056); (S + 2056, S + 2064); (t + 3168, t + 3169)]%Z) (only parsing).
Section CANSEC3.
Context {rc : runConstT}.
Definition unwind_impl_post (S pc bp t : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (tr : list Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' tb',
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch (unwind_impl_W sp S t) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (S + 8) [C4 (Z_to_bv 64 (1 + Z.of_nat (length tr)))]
    /\ u64arr asegs m' (S + 16) tb' /\ length tb' = 255%nat
    /\ map bv_unsigned (firstn (Datatypes.S (length tr)) tb') = pc :: tr
    /\ rw_cells asegs m' (S + 2056) [C8 (Z_to_bv 64 bp)]
    /\ rw_cells asegs m' (t + 3168) [C1 (Z_to_bv 8 0)].
Lemma unwind_impl_spec : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (S pc bp ctx t top bot lo : Z) (tb : list word) (tr : list Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 160 -> bv_unsigned sp <= S ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 0 -> a4 = Z_to_bv 64 1 -> a5 = Z_to_bv 64 30 ->
  rw_cells asegs m AINITED [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells asegs m ATSDK [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  rw_cells asegs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells asegs m APGSZ [C8 (Z_to_bv 64 4096)] ->
  rw_cells asegs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
  rw_cells asegs m (t + 40) [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (t + 3168) [C1 (Z_to_bv 8 0)] ->
  (exists szj, rw_cells asegs m (S + 8) [C4 szj]) -> u64arr asegs m (S + 16) tb -> length tb = 255%nat ->
  (exists bpj, rw_cells asegs m (S + 2056) [C8 bpj]) ->
  uchain m top pc bot bp 29%nat tr ->
  AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  0 <= bot -> bot < bp -> bp < top - 16 -> bp mod 8 = 0 -> top <= 2^47 -> S + 2080 <= bp -> 0 <= pc < 2^64 ->
  rng_aimg RNG -> rng RNG lo (top - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 ->
  evtF asegs RNG (unwind_impl_post S pc bp t ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo tr m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj) fc None m (seg_rom
          asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.UnwQShared.unwind_impl_spec _ asegs
    Symbols.Asan.s__ZN6__asan10AsanInitedEv Symbols.Asan.s__ZN6__asan16GetCurrentThreadEv
    Symbols.Asan.s__ZN6__asan10AsanThread9stack_topEv Symbols.Asan.s__ZN6__asan10AsanThread12stack_bottomEv
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb Symbols.Asan.s__ZN6__asan10AsanTSDGetEv
    Symbols.Asan.s___pthread_getspecific Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv Symbols.Asan.Sec.s_rodata_pe6f2
    Symbols.Asan.Sec.s_rodata_pbb32 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy 0x1400d
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj
    Symbols.Asan.s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj Symbols.Asan.Sec.s_rodata_pb6f4
    Symbols.Asan.Sec.s_rodata_p168b Symbols.Asan.Sec.s_got_p40 Symbols.Asan.s__ZN6__asanL14tsd_key_initedE
    Symbols.Asan.s__ZN6__asanL11asan_initedE Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE 0x65bae0
    Symbols.Asan.s___pthread_tsd_main (proj1 _ZN6__asan10AsanInitedEv_code_A) (proj2 _ZN6__asan10AsanInitedEv_code_A)
    (proj1 _ZN6__asan16GetCurrentThreadEv_code_A) (proj2 _ZN6__asan16GetCurrentThreadEv_code_A) (proj1
    _ZN6__asan10AsanThread9stack_topEv_code_A) (proj2 _ZN6__asan10AsanThread9stack_topEv_code_A) (proj1
    _ZN6__asan10AsanThread12stack_bottomEv_code_A) (proj2 _ZN6__asan10AsanThread12stack_bottomEv_code_A) (proj1
    _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_code_A) (proj2
    _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_code_A) (proj1
    _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_code_A) (proj2
    _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_code_A) (proj1
    _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_code_A) (proj2
    _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_code_A) (proj1 _ZN6__asan10AsanTSDGetEv_code_A) (proj2
    _ZN6__asan10AsanTSDGetEv_code_A) (proj1 tss_get_code_A) (proj2 tss_get_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC3.
End F_aunwind.
Module F_aalloc1.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import StepFAndExecF.StepF.
Import C8_1_general.AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AKit
  AFreeModelAnd4More.AModelFacts.
Import C7_1.F_aunwind C7_1.F_aalloc_s C7_1.F_acache.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition allocate_entry := 0x3d194%Z.
Lemma rz_ladder_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n : Z),
  0 <= n < 2^40 ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => exists a0',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (rz_log n)) s4 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x3d300) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 49) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3d22c) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until n. intros N RIMG. unfold rz_log.
  step. if_cases K0; zify_cond K0.
  2: { replace (n <=? 48) with true by (symmetry; apply Z.leb_le; lia). do 2 step. apply evtF_done. eexists. reflexivity. }
  replace (n <=? 48) with false by (symmetry; apply Z.leb_gt; lia).
  step. step. if_cases K1; zify_cond K1.
  2: { replace (n <=? 96) with true by (symmetry; apply Z.leb_le; lia). do 2 step. apply evtF_done. eexists. reflexivity. }
  replace (n <=? 96) with false by (symmetry; apply Z.leb_gt; lia).
  step. step. if_cases K2; zify_cond K2.
  2: { replace (n <=? 448) with true by (symmetry; apply Z.leb_le; lia). do 2 step. apply evtF_done. eexists. reflexivity. }
  replace (n <=? 448) with false by (symmetry; apply Z.leb_gt; lia).
  step. zstep. step. if_cases K3; zify_cond K3.
  2: { replace (n <=? 3968) with true by (symmetry; apply Z.leb_le; lia). do 2 step. apply evtF_done. eexists. reflexivity. }
  replace (n <=? 3968) with false by (symmetry; apply Z.leb_gt; lia).
  step. zstep. step. if_cases K4; zify_cond K4.
  2: { replace (n <=? 16128) with true by (symmetry; apply Z.leb_le; lia). do 2 step. apply evtF_done. eexists. reflexivity. }
  replace (n <=? 16128) with false by (symmetry; apply Z.leb_gt; lia).
  step. zstep. step. if_cases K5; zify_cond K5.
  2: { replace (n <=? 32256) with true by (symmetry; apply Z.leb_le; lia). do 2 step. apply evtF_done. eexists. reflexivity. }
  replace (n <=? 32256) with false by (symmetry; apply Z.leb_gt; lia).
  step. zstep. zstep. zstep.
  apply evtF_done. destruct (Z.leb_spec n 64512) as [K6|K6]; eexists.
  - replace (n <? 64513) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - replace (n <? 64513) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.
Lemma rz_clamp_spec : forall RNG ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n rz : Z),
  0 <= n < 2^40 -> 0 <= rz <= 7 ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0) (Z_to_bv 64 (Z.max n 8)) (Z_to_bv 64 8) a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 rz) s4 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x3d348) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 0) (Z_to_bv 64 7) a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 rz) s4 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3d32c) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until rz. intros N RZ RIMG.
  step. if_cases K0; zify_cond K0.
  -
    step. if_cases K1; zify_cond K1.
    + step. step. step. if_cases K2; zify_cond K2.
      * replace (Z.max n 8) with n by lia. apply evtF_done. reflexivity.
      * step. replace (Z.max n 8) with 8 by lia. apply evtF_done. reflexivity.
    + step. replace rz with 7 by lia. step. step. step. if_cases K2; zify_cond K2.
      * step. replace (Z.max n 8) with 8 by lia. apply evtF_done. reflexivity.
      * step. replace (Z.max n 8) with n by lia. apply evtF_done. reflexivity.
  - step. replace rz with 0 by lia. step. if_lit. step. step. step. if_cases K2; zify_cond K2.
    + replace (Z.max n 8) with n by lia. apply evtF_done. reflexivity.
    + step. replace (Z.max n 8) with 8 by lia. apply evtF_done. reflexivity.
Qed.
Definition allocA_cells (m : amem) (ctx t : Z) : Prop :=
     rw_cells asegs m AINITED [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m ARSSLIM [C1 (Z_to_bv 8 0)]
  /\ rw_cells asegs m 0xd6138 [C8 (Z_to_bv 64 (2^40)); C2 (Z_to_bv 64 16); C2 (Z_to_bv 64 2048)]
  /\ rw_cells asegs m ATSDI [C1 (Z_to_bv 8 1)] /\ rw_cells asegs m ATSDK [C4 (Z_to_bv 64 0)]
  /\ rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)]
  /\ rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)].
End CANSEC1.
End F_aalloc1.
Module F_aalloc1b.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
Import AsanCtrl_data.AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import StepFAndExecF.StepF.
Import C8_1_general.AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AKit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AKit
  AFreeModelAnd4More.AModelFacts AFreeModelAnd4More.APrimFacts.
Import C7_1.F_aunwind C7_1.F_aalloc_s C7_1.F_acache C7_1.F_aalloc1.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition allocA_pre_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (n S t lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 0x3d434) (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2
                  (Z_to_bv 64 1) (Z_to_bv 64 n)
                  (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 (t + 208)) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 8) a4 a5 a6 a7
                  (Z_to_bv 64 8) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n)
                  (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 S) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 t) (Z_to_bv 64 1)
                  t3 t4 t5 t6)
             F (Z_to_bv 64 0x418ec) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 176, bv_unsigned sp)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp - 128)
    /\ (exists j0, rw_cells asegs m' (bv_unsigned sp - 128)
         [CB 8 j0 ; C8 (Z_to_bv 64 1) ; C8 (Z_to_bv 64 16) ;
          C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
Lemma allocA_pre_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n S ctx t lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 176 ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 8 -> a3 = Z_to_bv 64 S -> a4 = Z_to_bv 64 1 -> a5 = Z_to_bv 64 1 ->
  1 <= n -> is_primary n = true -> 0 < S < 2^64 ->
  allocA_cells m ctx t ->
  AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 ->
  (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 ->
  evtF asegs RNG (allocA_pre_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n S t lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 allocate_entry) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros until lo. intros ST CEIL LO MI TP -> -> -> -> -> -> N PRIM0 HS AC C0 C1 T0 T1 TAL CT2 RIMG RSTK RCTX RT. band_lin.
  destruct AC as (INI & RSS & IMAX & TI & TK & T88 & TSD & CT).
  unfold AIMG_HI, AINSTANCE, AINITED, ATSDI, ATSDK, ATP88, ATSD, ARSSLIM, allocate_entry in *.
  pose proof (prim_facts n N PRIM0) as (NS & RZR & RZE & RZM & RLR0 & RSR & RSM & NSR).
  pose proof (munch_refl [(bv_unsigned sp - 176, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  word_range sp SPR.
  carve_frame 128%nat ST.
  do 14 step.
  do 6 step.
  step. callp asan_inited_spec; [exact INI|]. step. if_lit.
  step. callp rss_spec; [exact RSS|]. step. if_lit.
  step. if_cases KS; zify_cond KS. { exfalso. lia. }
  step. step. if_lit.
  step. step. step. if_lit.
  zstep. zstep. step. if_lit.
  step. step. zstep. zstep. zstep. step. zstep. zstep. zstep.
  lstep. zstep. zstep. zstep.
  step. step. if_lit.
  step. zstep. zstep. step. if_lit.
  step. zstep. step. step.
  callp rz_ladder_spec; [lia|].
  lstep. step. step. zstep. zstep.
  step. call_sp rz2log16_spec; try eassumption; try lia; try reflexivity; try solve_rng.
  rename POST into ST.
  step. lstep. step. zstep.
  step. call_sp rz2log2048_spec; try eassumption; try lia; try reflexivity; try solve_rng.
  rename POST into ST.
  callp rz_clamp_spec; [lia| exact RLR0 |].
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  change ((Z.b2z (8 <? 9) + -1) mod 18446744073709551616) with 0. rewrite Z.land_0_l, Z.add_0_r.
  rewrite land_align8 by lia.
  setreg 10 (Z_to_bv 64 (rounded_size n)) ltac:(f_equal; rewrite rounded_size_align; lia).
  zstep. step. if_cases KA; zify_cond KA. { exfalso. apply KA. change 7 with (2^3 - 1). rewrite zb_land_mask by lia. change (2^3) with 8. exact RSM. }
  step. zstep.
  replace (n <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
  zstep. zstep.
  first [rewrite (sllw_rz_gen2 n) | rewrite (sllw_rz_gen n)].
  step. zstep.
  zstep. replace (8 <? 65537) with true by reflexivity. cbn [Z.b2z].
  zstep.
  rewrite <- NS.
  zstep. zstep. zstep. zstep. step. zstep.
  replace (needed_size n <? 65537) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  change ((Z.land 1 1 + -1) mod 18446744073709551616) with 0. change (Z.land 1 1) with 1. rewrite Z.land_0_l, Z.add_0_l.
  step. if_cases KB; zify_cond KB. { exfalso. lia. }
  step. if_cases KC; zify_cond KC. { exfalso. lia. }
  step. step. if_cases KD; zify_cond KD. 2: { exfalso. lia. }
  box RT.
  step. call_sp get_current_thread_spec; try eassumption; try lia; try reflexivity; try solve_rng.
  unbox RT. rename POST into ST.
  step. step. if_cases KE; zify_cond KE. { exfalso. lia. }
  zstep. step. step. step.
  step.
  apply evtF_done. unfold allocA_pre_post. do 12 eexists. split; [reflexivity|].
  repeat lazymatch goal with |- _ /\ _ => split end.
  all: try assumption. all: eexists; eassumption.
Qed.
End CANSEC1.
End F_aalloc1b.
Module F_aunwind2.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_1.F_aunwind.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require UnwQShared.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Stdlib.micromega.Lia.lia ::= C8_1_general.F_aunwind2.lia_of_F_aunwind2.
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation unwind_impl_W sp S t :=
  ([(bv_unsigned sp - 160, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056); (S + 2056, S + 2064); (t + 3168, t + 3169)]%Z) (only parsing).
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN6__asan10AsanInitedEv_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs
  0x64d60
  (P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanInitedEv_items 0xd9658).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN6__asan16GetCurrentThreadEv_code_A : OffsetPairAnd3More.CodeAt.code_ok
  asegs
  0x68470 (P3CodeAnd17More.UnwQSharedCode._ZN6__asan16GetCurrentThreadEv_items
  0x60d6c).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN6__asan10AsanThread9stack_topEv_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs
  0x68634 P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanThread9stack_topEv_items.
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN6__asan10AsanThread12stack_bottomEv_code_A :
  OffsetPairAnd3More.CodeAt.code_ok
  asegs 0x6868c
  P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanThread12stack_bottomEv_items.
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs 0x7f4c0
  (P3CodeAnd17More.UnwQSharedCode._ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_items
    0xd0170 0x71718 0x1e9d2 0x1be12 0x77cf4 0x1400d).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs 0x66a08
  (P3CodeAnd17More.UnwQSharedCode._ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_items
    0x64d60 0x68470 0x68634 0x6868c 0x7fb1c).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs 0x7fb1c
  (P3CodeAnd17More.UnwQSharedCode._ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_items 0x86018 0x85e84 0x7f4c0).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma _ZN6__asan10AsanTSDGetEv_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs
  0x60d6c
  (P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanTSDGetEv_items 0xd81e0
    0xc8170
  0x1b9d4 0x1196b 0x77cf4).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
Lemma tss_get_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs 0xc8170
  P3CodeAnd17More.UnwQSharedCode.tss_get_items.
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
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
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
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
Lemma unwind_impl_spec0 : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (S pc bp ctx t top bot lo : Z) (tb : list word),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 160 -> bv_unsigned sp <= S ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 0 -> a4 = Z_to_bv 64 1 -> a5 = Z_to_bv 64 30 ->
  rw_cells asegs m AINITED [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells asegs m ATSDK [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  rw_cells asegs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells asegs m APGSZ [C8 (Z_to_bv 64 4096)] ->
  rw_cells asegs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
  rw_cells asegs m (t + 40) [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (t + 3168) [C1 (Z_to_bv 8 0)] ->
  (exists szj, rw_cells asegs m (S + 8) [C4 szj]) -> u64arr asegs m (S + 16) tb -> length tb = 255%nat ->
  (exists bpj, rw_cells asegs m (S + 2056) [C8 bpj]) ->
  AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  0 <= bot -> bot < bp -> top - 16 <= bp -> bot < top -> 4096 <= top <= 2^47 -> bp < 2^47 -> S + 2080 <= bp -> 0 <= pc < 2^64 ->
  rng_aimg RNG -> rng RNG lo (bp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 ->
  evtF asegs RNG (unwind_impl_post S pc bp t ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo [] m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x66a08) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.UnwQShared.unwind_impl_spec0 _ asegs
    0x64d60
    0x68470
    0x68634 0x6868c 0x7f4c0 0x66a08 0x7fb1c 0x60d6c 0xc8170 0x71718 0x1e9d2 0x1be12 0x77cf4 0x1400d 0x86018 0x85e84
    0x1b9d4 0x1196b 0xd0170 0xd81e0 0xd9658 0x168420 0x65bae0 0x67cee0 (proj1 _ZN6__asan10AsanInitedEv_code_A) (proj2
    _ZN6__asan10AsanInitedEv_code_A) (proj1 _ZN6__asan16GetCurrentThreadEv_code_A) (proj2
    _ZN6__asan16GetCurrentThreadEv_code_A) (proj1 _ZN6__asan10AsanThread9stack_topEv_code_A) (proj2
    _ZN6__asan10AsanThread9stack_topEv_code_A) (proj1 _ZN6__asan10AsanThread12stack_bottomEv_code_A) (proj2
    _ZN6__asan10AsanThread12stack_bottomEv_code_A) (proj1 _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_code_A)
    (proj2 _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_code_A) (proj1
    _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_code_A) (proj2
    _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_code_A) (proj1
    _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_code_A) (proj2
    _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_code_A) (proj1 _ZN6__asan10AsanTSDGetEv_code_A) (proj2
    _ZN6__asan10AsanTSDGetEv_code_A) (proj1 tss_get_code_A) (proj2 tss_get_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_aunwind2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require SFModel
  SFW1_lemmasAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require ExtendShared.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Module F_extenddftf2.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
Import SFW1_lemmasAnd2More.SF_buildtac.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require ExtendShared.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac flia ::= flia_fast.
Local Ltac blia ::= blia_fast.
Local Ltac zsimp ::= zsimp_fast.
Local Ltac sf_finish ::= SymShadowAnd2More.C8_1_general2.F_extenddftf2.sf_finish_of_F_extenddftf2 round_even_idiom.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition extenddftf2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (R : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 R)) (Z_to_bv 64 (hi64 R)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [] m m' /\ wmono asegs m m' /\ mem_inv asegs m'.
End CANSEC1.
Section CANSEC1.
Context {rc : runConstT}.
Lemma __extenddftf2_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs 0xbbcb8
  P9CodeAnd13More.ExtendSharedCode.__extenddftf2_items.
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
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
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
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
Lemma extenddftf2_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  mem_inv asegs m ->
  evtF asegs RNG (extenddftf2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (f128_of_d (bv_unsigned (reg_get F 10))) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xbbcb8) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear []).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.ExtendShared.extenddftf2_spec asegs 0xbbcb8 (proj1 __extenddftf2_code_A) (proj2 __extenddftf2_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC2.
End F_extenddftf2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StrwF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MemsetShared.
Module F_memset.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MemsetShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma memset_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s_memset
  P3CodeAnd17More.MemsetSharedCode.memset_items.
Proof using . ltac2:(PinC.pin_clear [@m; @F]). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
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
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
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
Definition memset_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (bv_unsigned a0)
         [CB (Z.to_nat (bv_unsigned a2)) (repeat (Z_to_bv 8 (bv_unsigned a1 mod 256)) (Z.to_nat (bv_unsigned a2)))].
Lemma memset_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  rw_cells asegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  mem_inv asegs m ->
  rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  evtF asegs RNG (memset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s_memset) fc None m (seg_rom asegs)).
Proof using . ltac2:(PinC.pin_clear [@m; @F]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.MemsetShared.memset_spec asegs
    Symbols.Asan.s_memset
    (proj1 memset_code_A) (proj2 memset_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC2.
End F_memset.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PoisonQShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  APoisonR_ifaceAndF_apoison.
Module F_apoison.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase C7_1.F_memset.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PoisonQShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import APoisonR_ifaceAndF_apoison.F_apoison.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma poison_cells_frame : forall m m' W,
  poison_cells m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => AIMG_HI <= fst iv) W -> poison_cells m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' W PC MU WM HW.
  assert (D : forall A n, A + n <= AIMG_HI -> disjoint_from W A n).
  { intros A n HA. clear MU. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact I|]. split; [lia| exact IH]. }
  unfold poison_cells, AIMG_HI in *.
  destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  repeat split; (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply D; cbn; lia]).
Qed.
Definition poison_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (addr size v lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (shad addr) [CB (Z.to_nat (shlen size)) (repeat (Z_to_bv 8 v) (Z.to_nat (shlen size)))].
End CANSEC1.
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN6__asan12PoisonShadowEmmh_code_A : OffsetPairAnd3More.CodeAt.code_ok
  asegs
  Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh
  (P3CodeAnd17More.PoisonQSharedCode._ZN6__asan12PoisonShadowEmmh_items
  Symbols.Asan.s__ZN6__asanL17can_poison_memoryE Symbols.Asan.Sec.s_got_p60 Symbols.Asan.Sec.s_got_p68
  Symbols.Asan.Sec.s_got_p70 Symbols.Asan.Sec.s_got_p78 Symbols.Asan.Sec.s_got_p58 0x20aaf
  Symbols.Asan.Sec.s_rodata_p8147 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy Symbols.Asan.Sec.s_got_p80
  Symbols.Asan.Sec.s_got_p50 Symbols.Asan.Sec.s_got_p40 Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv
  Symbols.Asan.s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb 0x13e5b Symbols.Asan.Sec.s_rodata_pe458
  Symbols.Asan.Sec.s_got_pa0 Symbols.Asan.Sec.s_got_pa8 0x134db Symbols.Asan.Sec.s_rodata_p8b3a
  Symbols.Asan.Sec.s_rodata_p244c Symbols.Asan.s__ZN11__sanitizer8RawWriteEPKc Symbols.Asan.s__ZN11__sanitizer3DieEv
  Symbols.Asan.s__ZN11__sanitizer5AbortEv).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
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
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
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
Lemma poison_shadow_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv asegs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells asegs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF asegs RNG (poison_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc addr size v lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.PoisonQShared.poison_shadow_spec _ asegs
    Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh Symbols.Asan.s__ZN6__asanL17can_poison_memoryE 0x20aaf
    Symbols.Asan.Sec.s_rodata_p8147 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy Symbols.Asan.Sec.s_got_p50
    Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv Symbols.Asan.s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb
    0x13e5b Symbols.Asan.Sec.s_rodata_pe458 0x134db Symbols.Asan.Sec.s_rodata_p8b3a Symbols.Asan.Sec.s_rodata_p244c
    Symbols.Asan.s__ZN11__sanitizer8RawWriteEPKc Symbols.Asan.s__ZN11__sanitizer3DieEv
    Symbols.Asan.s__ZN11__sanitizer5AbortEv Symbols.Asan.s_memcpy Symbols.Asan.s_memset
    Symbols.Asan.s__ZN14__interception11real_memcpyE Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE
    Symbols.Asan.s___asan_shadow_memory_dynamic_address Symbols.Asan.s__ZN6__asan11kHighMemEndE
    Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE (proj1 _ZN6__asan12PoisonShadowEmmh_code_A) (proj2
    _ZN6__asan12PoisonShadowEmmh_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC2.
End F_apoison.
