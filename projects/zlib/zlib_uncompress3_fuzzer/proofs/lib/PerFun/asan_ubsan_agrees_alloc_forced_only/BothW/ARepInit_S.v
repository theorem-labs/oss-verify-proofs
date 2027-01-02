(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_S.v, SHA-256
   de22b812d452b83ee3cd7775f5d9880edd030b41afbe48d161ef408a3bd99566; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: one lemma that nothing uses left out; loads and names of other files brought up to
   date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_S.v, SHA-256
   1cd27568207352197e7ea5c1433529481f60125e794be0efb816d429c763ef73; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MainEntryBoth_general.
Import MainEntryBoth_general.MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  MainFactsBoth MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_IfaceHeap.
Import C8_IfaceHeap.PrimaryShadow0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  KitCore_general.
Import KitCore_general.ABase BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.

Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothRuntimeState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general.
Import BothRuntimeState_general.ALayout BothRuntimeState.ALayout.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.ARep.
Import BothRuntimeState.ARep.
Import AsanW.KitCore.ARepFrame.
Import BothRuntimeState.ARepFrame.

Import BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP BothRuntimeState.AHeapP.
Import C8_Iface.AHeapP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  APoisonR_ifaceAndF_apoison.
Import APoisonR_ifaceAndF_apoison.APoisonR_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothRuntimeState_factsAnd2More.
Import BothRuntimeState_factsAnd2More.ACanary.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_11.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C7_11_generalAndAcache4PShared_general.
Import C7_11_generalAndAcache4PShared_general.C7_11_general.ASec C8_11.ASec.

Import C8_IfaceHeap.ARepInit_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  ARepInit_AAnd2More.
Import ARepInit_AAnd2More.ARepInit_A ARepInit_AAnd2More.ARepInit_D.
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
Section S.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HU : (length U <= Z.to_nat AUMAX)%nat.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Hypothesis SH0 : bshadow0 V m.
  Let L := mkALayout (LV V) w U.

  Lemma asec_inst_init : asec_inst L m.
  Proof.
    unfold asec_inst.
    mf V m HM (MCell (ZLit 878760) 8 (ZMul (ZLit 4096) (ZV 226))) F1.
    aimg V m HM 0xd68d8 [C1 (Z_to_bv 8 0)] I2.
    aimg V m HM 0xd68e0 [CB 32 (repeat (Z_to_bv 8 0) 32)] I3.
    aimg V m HM 0xd6900 [CB 512 (repeat (Z_to_bv 8 0) 512)] I4.
    mf V m HM (MZeroC (ZLit 879361) 3) F5.
    assert (F5' : rw_cells bsegs m 879361 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F5.
    aimg V m HM 0xd6b18 [CB 16 (repeat (Z_to_bv 8 0) 16)] I6.
    split; [exact F1|]. split; [exists (Z_to_bv 8 0); exact I2|]. split; [exists (repeat (Z_to_bv 8 0) 32); exact I3|].
    split; [exists (repeat (Z_to_bv 8 0) 512); exact I4|]. split; [exact F5'|]. exists (repeat (Z_to_bv 8 0) 16); exact I6.
  Qed.

  Lemma asec_arr_init : asec_arr L (ST0 V) [] m.
  Proof.
    pose proof (ao_ptr _ (alayout_ok_init V w U HP HU HAT)) as (_ & P1 & P2). atop_facts. change (mkALayout (LV V) w U) with L in P1, P2.
    exists []. split; [apply Permutation_refl|]. cbn [map a_nsec a_nres ST0 ainit].
    split; [apply u64arr_nil; lia|]. split; [| intros i ch Hi; destruct i; discriminate].
    exists []. rewrite Z.add_0_r. change (Z.to_nat (8 * (0 - 0))) with 0%nat. apply rw_cells_CB0; lia.
  Qed.

  Lemma asec_wf_init : asec_wf L (ST0 V) [].
  Proof.
    unfold asec_wf. split; [exact (alayout_ok_init V w U HP HU HAT)|]. cbn. split; [reflexivity|]. split; [split; [reflexivity| lia]|]. split; [reflexivity|]. split; [lia|].
    split; [constructor| exact sec_disjoint_nil].
  Qed.

  Lemma aprim0_init : aprim0 L m.
  Proof.
    unfold aprim0. destruct (primary_shadow0 V m SH0 HP) as [Z0 W0]. rewrite (sb_eq' V w U HU) in Z0, W0. change (mkALayout (LV V) w U) with L in Z0, W0.
    unfold K_REGION. rewrite BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame.shlen_div. change (2
      ^ 32 / 8) with 536870912. change
      (2^34)
      with 17179869184 in Z0, W0.
    split; [intros i Hi; apply Z0; lia|].
    destruct W0 as (W1 & W2 & W3). split; [exact W1|]. split; [lia|]. intros i Hi. apply W3. lia.
  Qed.

  Lemma ashz_init : ashz L [] m.
  Proof.
    intros x Hx HF _. pose proof SH0 as SZ. unfold K_HIGH_MEM, AIMG_HI, KLS in Hx.
    pf V HP (PVar 208 4295491576 34326181871) P208. pf V HP (PVar 209 0 15) P209.
    pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 10 0 7) P10. pf V HP (PVar 6 0 255) P6.
    unfold astartup_hulls in HF. cbv [al_V L LV Nat.eqb] in HF.
    unfold al_store, al_nodes, al_fake, al_dtls, al_ctx, al_t, al_res, al_ptr_array in HF. cbv [al_V L LV Nat.eqb] in HF.
    repeat lazymatch type of HF with
           | Forall _ (_ :: _) => let H1 := fresh "NH" in pose proof (Forall_inv HF) as H1; cbn [fst snd] in H1; apply Forall_inv_tail in HF
           | _ => clear HF
           end.
    assert (SX : shad x = ASHOFF + x / 8) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; reflexivity). unfold ASHOFF in SX.
    destruct (Z.lt_ge_cases x (32768 * V 0%nat + 4096 * V 10%nat - 8388608)) as [LOW|WIN].
    - apply SZ.
      + unfold bshadow. rewrite SX. clear -Hx HAT P0 P6 P10. atop_facts. Z.div_mod_to_equations. lia.
      + intros (bn & Hin & Hr). rewrite SX in Hr. unfold ASHOFF in Hr. unfold both_vis_app in Hin. cbn [In] in Hin.
        repeat (destruct Hin as [<- | Hin];
          [ cbn [fst snd zv] in Hr;
            first [ match reverse goal with NHk : ~ _ |- _ => solve [clear -Hr NHk P208 P209 P0 P10 Hx LOW; Z.div_mod_to_equations; lia] end
                  | solve [clear -Hr P208 P209 P0 P10 Hx LOW; Z.div_mod_to_equations; lia]
                  | match goal with NHk : ~ _ |- _ => solve [clear -Hr NHk P208 P209 P0 P10 Hx LOW; Z.div_mod_to_equations; lia] end ]
          | try (match reverse goal with NHk : ~ _ |- _ => clear NHk end) ]).
        exact Hin.
    - mf V m HM (MZeroS (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))) ZW.
      rewrite SX.
      replace (2147450880 + x / 8) with (4096 * V 0%nat + 512 * V 10%nat + 2146402304 + (x / 8 - 4096 * V 0%nat - 512 * V 10%nat + 1048576))
        by (clear; lia).
      apply ZW. clear -Hx WIN HAT P0 P6 P10. atop_facts. Z.div_mod_to_equations. lia.
  Qed.

  Theorem ASECc_init : ASECc [] L (ST0 V) X0 m.
  Proof.
    split; [exact asec_wf_init|]. split; [exact asec_arr_init|]. split; [exact asec_inst_init|]. split; [exact aprim0_init| exact ashz_init].
  Qed.

  Lemma sec_chunks_of_ST0 : sec_chunks_of (ST0 V) = [].
  Proof. unfold sec_chunks_of, achunks, ST0, ainit. cbn. rewrite ?map_to_list_empty. reflexivity. Qed.

  Theorem ASEC_of_init : ASEC_of L (ST0 V) X0 m.
  Proof. unfold ASEC_of. rewrite sec_chunks_of_ST0. exact ASECc_init. Qed.
End S.
End CANSEC1.
