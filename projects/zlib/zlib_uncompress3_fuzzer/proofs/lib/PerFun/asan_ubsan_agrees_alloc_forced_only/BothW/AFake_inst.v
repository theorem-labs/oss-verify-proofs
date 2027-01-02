(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AInstanceF.v, SHA-256
   c834badb7cfc7fe658f3d72a50fa489a6cb95d9ce2779c837bd88838e7358c87; new text: the live fake frames and the driver's
   ranges keep the laws of the general allocator proofs; names the joined files without a walk for the modules that
   stand there now; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AFake_inst.v, SHA-256
   616f91f5f82842ccd75360e60b830f2c80ac76d57d61b68a7c990ea3b8785fa5; with the module paths of this target. *)
(* The record of the live fake frames, AFAKE of ATsafeProgAndAFake_iface.v (module AFake_iface), keeps the laws that the
   copied allocator proofs ask of a record of fake blocks (afake_laws, module AFakeLaws of ck/C8_11.v). The image ranges
   that this target's driver writes, drv_img_ranges, keep the laws of the client ranges (aci_laws, module AInstanceM of
   ck/C8_13_facts.v). So those proofs hold for this target's heap invariant, AHEAP_I. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothRuntimeState BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_11 C8_13.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec. Import MachineSteps_MStateAndPropExec.PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec. Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells.
Import MemAnd3More.Mem Cells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals. Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More Arr
  Tac InitMem.
Import RegsEquivAnd2More.Frame Arr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA.
Import StepFAndExecF.ExecF ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_Iface_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More.
Import C8_Iface.ABase BothRuntimeState.ALayout BothRuntimeState.AHeapP C8_Iface.AHeapP C8_Iface_general.FsKit
  C8_Iface.FsKit
  BothRuntimeState_general2And3More.ABase_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_13_facts.
Import C8_11.AFakeLaws C8_11.AInstance C8_13_facts.AInstanceM C8_13.AInstanceM C8_13.AInstanceF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  FakeCellsAndAFake_iface_data.
Import FakeCellsAndAFake_iface_data.AFake_iface_data2.AFake_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  ATsafeProgAndAFake_iface.
Import ATsafeProgAndAFake_iface.AFake_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  F_tlsgaAnd5More.
Import F_tlsgaAnd5More.ADriver_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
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

Section CANSEC1.
Context {rc : runConstT}.
#[export] Instance AFAKE_laws : afake_laws AFAKE.
Proof using rc. ltac2:(ZArithSel.PinC.pin_clear [@rc]).
  constructor.
  - intros L LB m m' W HFK MU WM DF DD FX.
    unfold fake_fixed, ATP in FX. apply Forall_cons_iff in FX as [F1 FX]. apply Forall_cons_iff in FX as [F2 FX].
    apply Forall_cons_iff in FX as [F3 FX]. apply Forall_cons_iff in FX as [F4 FX].
    apply Forall_cons_iff in FX as [F5 FX]. apply Forall_cons_iff in FX as [F6 _]. cbn [fst snd] in F1, F2, F3, F4, F5,
      F6.
    pose proof HFK as (G & CE & (h0 & h1 & h2 & hs & HS) & LOG & NGC & DC1 & DC2 & FL & LV).
    pose proof G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11). unfold FAKESZ in *.
    pose proof (ablk_lin _ _ G2) as (G2a & G2b & G2c & G2d). unfold AIMG_HI in G2a.
    split; [exact G|].
    split.
    { destruct CE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8). unfold afake_cells.
      split; [eapply rw_cells_transport; [exact C1| exact MU| exact WM| exact F1]|].
      split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM| exact F2]|].
      split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM| exact F3]|].
      split; [eapply rw_cells_transport; [exact C4| exact MU| exact WM| exact F4]|].
      split; [eapply rw_cells_transport; [exact C5| exact MU| exact WM|];
        eapply disjoint_from_sub; [exact DD| clear; lia| cbn; clear; lia| cbn; clear; lia]|].
      split; [eapply rw_cells_transport; [exact C6| exact MU| exact WM| exact F5]|].
      split; [eapply rw_cells_transport; [exact C7| exact MU| exact WM| exact F6]|].
      eapply dc_at_any2; [exact C8| exact WM|].
      destruct G7 as (_ & G7i & _); unfold iclr, AIMG_LO, AIMG_HI in G7i; clear -G7i; lia. }
    split.
    { exists h0, h1, h2, hs. eapply rw_cells_transport; [exact HS| exact MU| exact WM|].
      cbn; eapply disjoint_from_sub; [exact DF| clear; lia| clear; lia| clear; lia]. }
    split.
    { eapply rw_cells_transport; [exact LOG| exact MU| exact WM|].
      cbn; eapply disjoint_from_sub; [exact DF| clear; lia| clear; lia| clear; lia]. }
    split.
    { eapply rw_cells_transport; [exact NGC| exact MU| exact WM|].
      cbn; eapply disjoint_from_sub; [exact DF| clear; lia| clear; lia| clear; lia]. }
    split; [eapply dc_at_any; [exact DC1| exact WM| clear -G2a; lia]|].
    split.
    { eapply dc_at_any; [exact DC2| exact WM|]. unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by (clear; lia).
      change (2^3) with 8. clear -G2a G2b. Z.div_mod_to_equations; lia. }
    split.
    + intros c pos b Hc Hp Hb NZ. pose proof (fk_flag_range L c pos Hc Hp) as FR.
      rewrite (ATsafeProgAndAFake_iface.AFake_iface.munch_outside_range W m m' (al_fake L) 36864) in Hb;
        [eapply FL; eauto| exact MU| exact DF| clear -FR; lia| clear -FR G2a G2c G3; lia].
    + intros c F n Hin. destruct (LV c F n Hin) as (Hc & Hn & pos & Hp & HF & Hb).
      split; [exact Hc|]. split; [exact Hn|]. exists pos. split; [exact Hp|]. split; [exact HF|]. pose proof
        (fk_flag_range L c pos Hc Hp) as FR.
      rewrite (ATsafeProgAndAFake_iface.AFake_iface.munch_outside_range W m m' (al_fake L) 36864);
        [exact Hb| exact MU| exact DF| clear -FR; lia| clear -FR G2a G2c G3; lia].
  - exact afake_blocks.
  - intros L LB m c F n HFK Hin. destruct (afake_lb L LB m c F n HFK Hin) as (_ & _ & K3 & _ & K5 & K6 & _).
    unfold FAKESZ in K6. exact (conj K3 (conj K5 K6)).
  - exact afake_lb_disjoint.
Qed.
#[export] Instance drv_laws : aci_laws drv_img_ranges.
Proof using rc. ltac2:(ZArithSel.PinC.pin_clear [@rc]). aci_laws_tac drv_img_ranges. Qed.
End CANSEC1.
(* what the client side of this target uses of those proofs *)
Export C8_11.AInstance(AH_laws).
Export C8_13.AInstanceF(AI_of, AI_of_E, AI_of_CI_OK, AI_of_DRV_CI).
Definition aci_ok {rc : runConstT} := C8_13_facts.AInstanceM.aci_ok (ACI := drv_img_ranges).
Notation aci_I := drv_img_ranges.
Notation AHEAP_I := (AHEAP_P (AHI AFAKE)).
Theorem AHI_free {rc : runConstT} : afree_stmt aci_I AHEAP_I.
Proof. exact C8_13.AInstanceF.AHI_free. Qed.
