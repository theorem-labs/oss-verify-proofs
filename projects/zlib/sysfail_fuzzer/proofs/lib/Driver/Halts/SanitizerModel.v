(* SPDX-License-Identifier: MIT *)
From OSSVerify.zlib.sysfail_fuzzer Require ScriptedShapes.
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import SpinAlgU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TopLevelGenU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import
  ExitIn TraceExit ProgExit HaltsExit PrintfNoExit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AssembleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Core Require Shapes.
From OSSVerify.zlib.sysfail_fuzzer Require Images.

Local Open Scope Z_scope.
#[local] Abbreviation plain_tree := (ZTopDsl.tP ZS KD KI KG SD SI SG SF).
#[local] Abbreviation plain_mem := (mo0 DPSImg.psegsS SanitizerBudgets.lim_source).

Definition model_exits (interested : ProcInput -> Prop) (allowed : list word) : Prop :=
  forall en inp, valid_entry Images.plain en inp -> valid_input inp -> interested inp ->
    tsafe nstep (exit_in allowed) (plain_tree inp en) (plain_mem en inp).

Definition matches_plain (img : Image) (T : tfam) : Prop :=
  forall enP en inp, valid_entry Images.plain enP inp ->
    valid_entry img en inp -> valid_input_either inp ->
    trace_equiv (tree_traces (plain_tree inp enP) (plain_mem enP inp)) (T inp en).

Definition realizes_start (img : Image) (lim : Z) (T : tfam) : Prop :=
  forall en inp, valid_entry img en inp -> valid_input_either inp ->
    let segs := run_segments (img_segments img) inp (en_sp en) (en_mmap_base en) in
    srealizes segs (init_config segs (img_init_pc img) (img_phdrs img)
      (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp) (T inp en).

Definition realizes_main (img : Image)
    (at_main : ExecEntry -> ProcInput -> machine_state -> Model -> Prop) (T : tfam) : Prop :=
  forall en inp, valid_entry img en inp -> valid_input_either inp ->
    T inp en nil /\
    forall ms mo, at_main en inp ms mo ->
      let segs := run_segments (img_segments img) inp (en_sp en) (en_mmap_base en) in
      srealizes segs (mkCfg (set_rom (seg_rom segs) ms) mo) (T inp en).

Theorem halts_on_model_exits interested allowed img lim T :
  model_exits interested allowed -> matches_plain img T -> realizes_start img lim T ->
  forall en inp, valid_entry img en inp -> valid_input inp -> interested inp ->
    must_exit_in_scfg forced_only_cfg allowed img lim en inp.
Proof.
  intros Hexit Heq Hrun en inp Hentry Hvalid Hin.
  destruct (image_brk_satisfiable_entry Images.plain inp Hvalid
    (proj2 (proj2 Images.plain_wf))) as [enP HP].
  pose proof (valid_input_either_of_valid_input _ Hvalid) as Hvi.
  destruct img as [segs pc ph].
  exact (sanitizer_halts_from_tree allowed _ _ segs pc ph lim en inp _
    (Hexit enP inp HP Hvalid Hin) (Heq enP en inp HP Hentry Hvi) (Hrun en inp Hentry Hvi)).
Qed.

Lemma noncounting_model_exits :
  model_exits (fun inp => ~ ScriptedShapes.counting_requested inp) ScriptedShapes.Exits.ok_refused_or_check_failed.
Proof.
  intros en inp Hentry Hvalid Hnc.
  apply (ProgExit.tree_exit_in ZS KD KI KG SD SI SG SF (PrintfNoExit.ARM_NOEXIT_fin SCP)
    (HaltsExit.hx_ser_noexit SD SI SG SF) DPSImg.PREAD_STAGE DPSImg.psegsS inp en _ Hnc).
  exact (proj2 (AssembleP.asm_mok_P SanitizerBudgets.lim_source en inp ltac:(vm_compute; discriminate)
    Hentry (valid_input_either_of_valid_input _ Hvalid))).
Qed.

Theorem noncounting_halts img T :
  matches_plain img T -> realizes_start img Shapes.Budgets.Standard.lim_source T ->
  ScriptedShapes.halts_within_budget_not_counting Shapes.Budgets.Standard.lim_source
    ScriptedShapes.Exits.ok_refused_or_check_failed img.
Proof.
  intros Heq Hrun en inp Hentry Hvalid Hnc _.
  exact (halts_on_model_exits _ _ _ _ _ noncounting_model_exits Heq Hrun en inp Hentry Hvalid Hnc).
Qed.
