(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit.v, SHA-256
   3a27be4318169e92a325adf968b28a59da129b972719e1c41b897990acf13b26; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit.v, SHA-256
   8205e4f232d6c39c7ac166549a641c61989107228cc34ee6249e77946855a742; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import
  LiaTuning.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells.
Import MemAnd3More.Mem Cells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More Arr
  InitMem.
Import RegsEquivAnd2More.Frame Arr InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.Spec Require Import AsanHandoffBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
Import AsanMainEntry.MainExport.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  MainFactsBoth MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_IfaceHeap C8_1.
Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothRuntimeState.
Import BothRuntimeState.ALayout.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.ARep.

Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep.
Import BothRuntimeState.AHeapP.
Import C8_Iface.AHeapP.
Import C8_Iface.AQConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general.
Import BothRuntimeState_general.ARepQ BothRuntimeState.ARepQ.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_Iface_general.
Import C8_Iface_general.ARepQ C8_Iface.ARepQ.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  ATsafeProgAndAFake_iface AFake_init.
Import ATsafeProgAndAFake_iface.AFake_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AFake_init.
Import BothRuntimeState.ADepot_iface.
Import BothRuntimeState.ADepot.
Import C8_Iface.ADepot.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_IfaceHeap_data.
Import C8_IfaceHeap_data.ADepot_init C8_IfaceHeap.ADepot_init.
Import C8_1.F_adepot.

Import C8_IfaceHeap.ARepInit_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  ARepInit_AAnd2More ARepInit_B ARepInit_C.
Import ARepInit_AAnd2More.ARepInit_A
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ARepInit_B
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ARepInit_C
  ARepInit_AAnd2More.ARepInit_D ARepInit_AAnd2More.ARepInit_E.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Section Init.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HU : (length U <= Z.to_nat AUMAX)%nat.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Hypothesis SH0 : bshadow0 V m.
  Let L := mkALayout (LV V) w U.

  Theorem AQUAR_init : AQUAR L (ST0 V) X0 m.
  Proof.
    exists qconc0. unfold AQUAR_at. cbn [q_loc q_glob q_ia qconc0 a_qloc a_qglob a_qloc_bytes a_qglob_bytes ST0 ainit].
    split; [exact (aquar_glob_const_init V m HM)|].
    split; [exact (aqcache_loc_init V w U m HM HP HU HAT)|].
    split; [exact (aqcache_glob_init V w U m HM)|].
    split; [exact (aintal_init V m HM)|].
    split; [exact (qcoupled_init L V)| exact (qnum_init V)].
  Qed.

  Variables (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (DEP : alayout -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
  Hypothesis HQ : AQ L (ST0 V) X0 m.
  Hypothesis HS : ASEC L (ST0 V) X0 m.
  Hypothesis HD : DEP L m.
  Let H := mkAHoles AQ ASEC DEP AFK.

  Theorem AREP_init : AREP H L (ST0 V) X0 m.
  Proof.
    unfold AREP. cbn [ah_quar ah_sec ah_depot H].
    split; [exact (awf_init V w U HP HU HAT)|].
    split; [exact (arep_rt_init V w U m HM)|].
    split; [exact (ainstance_init V w U m HM)|].
    split; [exact (athread_init V w U m HM HP HU HAT)|].
    split.
    { intros c Hc. split; [exact (aregion_cells_init V w U m HM HP HU HAT c Hc)|]. split; [exact (afreearray_init V w U m HP HU HAT c Hc)|].
      split; [exact (aslots_init V w U m HP HU HAT c Hc)| exact (aslot_shadow_init V w U m HP HU HAT c Hc)]. }
    split; [exact HQ|]. split; [exact HS|]. split; [exact HD|].
    split; [exact (arelro_init V m HM)|].
    split; [exact (arep_rt2_init V m HM)|].
    split; [intros c Hc; exact (ashadow_avail_init V w U m HP HU HAT SH0 c Hc)|].
    exact (arep_rt3_init V m HM).
  Qed.

  Variables (lz : list (word * word)) (AL : word -> Prop).
  Hypothesis A0I : forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p.
  Hypothesis ASH0 : forall c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
    shad (aregion L c) - 4096 <= bv_unsigned p < shad (aregion L c) + shlen UWIN -> AL p.
  Hypothesis HF : AFK L [] m.

  Theorem AHEAP_P_init : AHEAP_P H L (fp_ok lz AL) (ST0 V) [] m.
  Proof.
    split; [exact (alayout_ok_init V w U HP HU HAT)|].
    split; [exact (arng_init lz AL V w U A0I HP HU HAT ASH0)|].
    split; [exists X0; split; [exact AREP_init| exact (ablocks_init L _)]|].
    exact HF.
  Qed.
End Init.

Corollary AHEAP_P_init_fake :
  forall (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (DEP : alayout -> amem -> Prop)
         (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem) (lz : list (word * word)) (AL : word -> Prop),
    Forall (mfact_ok bsegs V m) both_mem_facts -> Forall (pfact_ok V) both_pure_facts -> (length U <= Z.to_nat AUMAX)%nat ->
    32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP -> bshadow0 V m ->
    AQ (mkALayout (LV V) w U) (ST0 V) X0 m -> ASEC (mkALayout (LV V) w U) (ST0 V) X0 m -> DEP (mkALayout (LV V) w U) m ->
    (forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p) ->
    (forall c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
       shad (aregion (mkALayout (LV V) w U) c) - 4096 <= bv_unsigned p < shad (aregion (mkALayout (LV V) w U) c) + shlen UWIN -> AL p) ->
    AHEAP_P (mkAHoles AQ ASEC DEP AFAKE) (mkALayout (LV V) w U) (fp_ok lz AL) (ST0 V) [] m.
Proof.
  intros AQ ASEC DEP V w U m lz AL HM HP HU HAT SH0 HQ HS HD A0I ASH0.
  apply AHEAP_P_init; try assumption. apply afake_init; assumption.
Qed.

Corollary AHEAP_P_init_quar_fake :
  forall (ASEC : alayout -> astate -> aconc -> amem -> Prop) (DEP : alayout -> amem -> Prop)
         (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem) (lz : list (word * word)) (AL : word -> Prop),
    Forall (mfact_ok bsegs V m) both_mem_facts -> Forall (pfact_ok V) both_pure_facts -> (length U <= Z.to_nat AUMAX)%nat ->
    32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP -> bshadow0 V m ->
    ASEC (mkALayout (LV V) w U) (ST0 V) X0 m -> DEP (mkALayout (LV V) w U) m ->
    (forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p) ->
    (forall c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
       shad (aregion (mkALayout (LV V) w U) c) - 4096 <= bv_unsigned p < shad (aregion (mkALayout (LV V) w U) c) + shlen UWIN -> AL p) ->
    AHEAP_P (mkAHoles AQUAR ASEC DEP AFAKE) (mkALayout (LV V) w U) (fp_ok lz AL) (ST0 V) [] m.
Proof.
  intros ASEC DEP V w U m lz AL HM HP HU HAT SH0 HS HD A0I ASH0.
  apply AHEAP_P_init_fake; try assumption. apply AQUAR_init; assumption.
Qed.

Corollary AHEAP_P_init_qdf :
  forall (ASEC : alayout -> astate -> aconc -> amem -> Prop)
         (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem) (lz : list (word * word)) (AL : word -> Prop),
    Forall (mfact_ok bsegs V m) both_mem_facts -> Forall (mfact_ok bsegs V m) (both_mem_facts_w w) -> Forall (pfact_ok V) both_pure_facts ->
    (length U <= 4096)%nat -> Forall (fun u => (length u <= 254)%nat) U ->
    32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP -> bshadow0 V m ->
    ASEC (mkALayout (LV V) w U) (ST0 V) X0 m ->
    (forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p) ->
    (forall c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
       shad (aregion (mkALayout (LV V) w U) c) - 4096 <= bv_unsigned p < shad (aregion (mkALayout (LV V) w U) c) + shlen UWIN -> AL p) ->
    AHEAP_P (mkAHoles AQUAR ASEC (ADEPOT adepot_iface) AFAKE) (mkALayout (LV V) w U) (fp_ok lz AL) (ST0 V) [] m.
Proof.
  intros ASEC V w U m lz AL HM HMw HP HU HU' HAT SH0 HS A0I ASH0.
  apply AHEAP_P_init_quar_fake; try assumption. cbn [ADEPOT adepot_iface]. apply adepot_init; assumption.
Qed.
End CANSEC1.
