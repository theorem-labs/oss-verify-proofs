(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12. Use the common fast path and table result. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AIface_fit2_draft.v, SHA-256
   167dccecd60c83a535816759c649ccb20b0fdae4326fdc2725dbc526dd97fd42 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_tabs.v, SHA-256
   55a824eb8174f91866a6b3e383c8fed301399918190bb6f33b49ec055280081e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_glue.v, SHA-256
   11fd3c7386b6916dbb2f55ad3ec8a0d729b37e65727f538349f3111285f87758; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AIface_fit2And2More.v, SHA-256
   57fb9cc7cfc84c5d156519d0ee846a3803299ef68c795dca801cd706f245af04; one module of it, as a file of its own; loads and
   names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/IfA_tabs.v, SHA-256
   61c5e1534c95678507e650a751c43dfa20e0ab093b06557462be383767e92129; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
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
  RegsEquivAnd2More
  Arr.
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
Import StepFAndExecF.ExecF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState Inftrees InflateInvTabAndInflateInv.
Import ZIface InflateState
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2AObj U2IfaceAnd2More InfATables ItAKit U2Iface_fit2AndIt_glue.
Import U2AShadow U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
    U2IfaceAnd2More.U2AIface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables ItAKit
  U2Iface_fit2AndIt_glue.U2AIface_fit2.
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
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma fws_window : forall f n o k, (o + k <= n)%nat ->
  fws f n = fws f o ++ fws (fun i => f (Z.of_nat o + i)) k ++ skipn (o + k) (fws f n).
Proof.
  intros f n o k H. apply nth_error_ext'.
  - rewrite !length_app, length_skipn, !fws_length. lia.
  - intros j Hj. rewrite fws_length in Hj. rewrite fws_nth by exact Hj.
    destruct (Nat.lt_ge_cases j o) as [L|G].
    + rewrite nth_error_app1 by (rewrite fws_length; exact L). rewrite fws_nth by exact L. reflexivity.
    + rewrite nth_error_app2 by (rewrite fws_length; exact G). rewrite fws_length.
      destruct (Nat.lt_ge_cases (j - o) k) as [L2|G2].
      * rewrite nth_error_app1 by (rewrite fws_length; exact L2). rewrite fws_nth by exact L2.
        replace (Z.of_nat o + Z.of_nat (j - o)) with (Z.of_nat j) by lia. reflexivity.
      * rewrite nth_error_app2 by (rewrite fws_length; exact G2). rewrite fws_length, nth_error_skipn.
        replace (o + k + (j - o - k))%nat with j by lia. rewrite fws_nth by exact Hj. reflexivity.
Qed.

Notation amem := (word -> option byte).
Section CANSEC1. Context {rc : runConstT}.

Lemma ctab_of_codes : forall (RNG : footprint) (m : amem) (S o nd : Z) (cf : Z -> Z),
  f32arr asegs m (S + 1384) 1444 cf -> (forall i, 0 <= i < 1444 -> 0 <= cf i < 4294967296) ->
  0 <= o -> 0 <= nd -> o + nd <= 1444 -> S mod 8 = 0 -> 0 < S -> S + 7176 <= 2 ^ 47 ->
  state_sh RNG m S ->
  ctab_at RNG m (S + 1384 + 4 * o) nd (fun i => cf (o + i)).
Proof.
  intros RNG m S o nd cf [HB _] HR O0 N0 ON S8 S0 SL (SHS & RS & RSS).
  unfold ctab_at.
  split.
  { rewrite (fws_window cf 1444 (Z.to_nat o) (Z.to_nat nd) ltac:(lia)) in HB. rewrite !u32s_app in HB.
    apply bytes_at_app in HB. destruct HB as [_ HB]. apply bytes_at_app in HB. destruct HB as [HB _].
    rewrite u32s_length, fws_length in HB.
    replace (S + 1384 + Z.of_nat (4 * Z.to_nat o)) with (S + 1384 + 4 * o) in HB by lia.
    replace (fws (fun i => cf (Z.of_nat (Z.to_nat o) + i)) (Z.to_nat nd)) with (fws (fun i => cf (o + i)) (Z.to_nat nd)) in HB; [exact HB|].
    unfold fws. apply map_ext. intros a. rewrite Z2Nat.id by lia. reflexivity. }
  split; [Z.div_mod_to_equations; lia|]. split; [lia|]. split; [exact N0|].
  split; [eapply rng_sub'; [exact RS| lia]|].
  split; [intros i Hi; apply HR; lia|].
  exists (Z.shiftr S 3 + 2147450880), (Z.shiftr S 3 + 2147450880 + 897).
  split; [exact SHS|]. split; [replace (Z.shiftr S 3 + 2147450880 + 897 - (Z.shiftr S 3 + 2147450880)) with 897 by lia; exact RSS|].
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  split; [Z.div_mod_to_equations; lia|]. Z.div_mod_to_equations. lia.
Qed.

Lemma fws_lenfix : fws (arr_get lenfix_a) 512 = zw lenfix_l.
Proof. vm_compute. reflexivity. Qed.
Lemma fws_distfix : fws (arr_get distfix_a) 32 = zw distfix_l.
Proof. vm_compute. reflexivity. Qed.

Lemma ctab_lenfix : forall (RNG : footprint) (m : amem),
  mem_inv asegs m -> rng_aimg RNG -> rng_aimg_sh RNG -> shadow_bytes m 2147469580 2147469836 (fun _ => 0) ->
  ctab_at RNG m 149600 512 (arr_get lenfix_a).
Proof.
  intros RNG m MI RI RISH SH. unfold ctab_at.
  split. { change (Z.to_nat 512) with 512%nat. rewrite fws_lenfix. exact (lenfix_bytes m MI). }
  split; [reflexivity|]. split; [lia|]. split; [lia|].
  split; [eapply rng_sub'; [exact RI| lia]|].
  split; [intros i Hi; destruct (lenfix_nth i Hi) as [_ R]; exact R|].
  exists 2147469580, 2147469836. split; [exact SH|]. split; [eapply rng_sub'; [exact RISH| lia]|].
  split; [lia|]. split; [lia|]. split; [vm_compute; discriminate|]. vm_compute. reflexivity.
Qed.

Lemma ctab_distfix : forall (RNG : footprint) (m : amem),
  mem_inv asegs m -> rng_aimg RNG -> rng_aimg_sh RNG -> shadow_bytes m 2147469900 2147469916 (fun _ => 0) ->
  ctab_at RNG m 152160 32 (arr_get distfix_a).
Proof.
  intros RNG m MI RI RISH SH. unfold ctab_at.
  split. { change (Z.to_nat 32) with 32%nat. rewrite fws_distfix. exact (distfix_bytes m MI). }
  split; [reflexivity|]. split; [lia|]. split; [lia|].
  split; [eapply rng_sub'; [exact RI| lia]|].
  split; [intros i Hi; destruct (distfix_nth i Hi) as [_ R]; exact R|].
  exists 2147469900, 2147469916. split; [exact SH|]. split; [eapply rng_sub'; [exact RISH| lia]|].
  split; [lia|]. split; [lia|]. split; [vm_compute; discriminate|]. vm_compute. reflexivity.
Qed.

End CANSEC1.
