(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TopLevelGenU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require FOStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AssembleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require PlainModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import SanitizerModel.
From OSSVerify.zlib.sysfail_fuzzer Require Images.
Local Open Scope Z_scope.

#[local] Abbreviation pseg := DPSImg.psegsS.
#[local] Abbreviation pc := DPSImg.p_init_pc.
#[local] Abbreviation ph := DPSImg.p_phdrs.
#[local] Abbreviation rd := DPSImg.PREAD_STAGE.
#[local] Abbreviation lim := SanitizerBudgets.lim_source.

Definition plain_entry (en : ExecEntry) : ExecEntry :=
  mkEntry (en_sp en) (Z_to_bv 64 (reserved_top (segments_reserved pseg)))
    (en_mmap_base en) (en_draw en).

Definition traces : tfam := fun inp en =>
  tree_traces (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZTopDsl.tP ZS KD KI KG SD SI SG SF inp (plain_entry en))
    (mo0 pseg lim (plain_entry en) inp).

Lemma valid_plain_entry img en inp :
  valid_entry img en inp -> valid_entry Images.plain (plain_entry en) inp.
Proof.
  destruct img as [segs init hdr], en as [sp brk mb dr].
  intros (Hsp & _ & Hmb & Hfit).
  split; [exact Hsp|]. split; [|split; assumption].
  vm_compute. repeat split; discriminate.
Qed.

Lemma matches img : matches_plain img traces.
Proof.
  intros enP enT inp HP HT Hi.
  exact (PlainModel.plain_tree_equiv pseg pc ph rd lim pseg pc ph rd lim
    DPSImgFacts.top_pos_dslP DPSImgFacts.ceil_dslP DPSImgFacts.floor_dslP DPSImgFacts.resv_dslP
    DPSImgFacts.top_pos_dslP DPSImgFacts.ceil_dslP DPSImgFacts.floor_dslP DPSImgFacts.resv_dslP
    DPSImgFacts.low_dslP DPSImgFacts.low_dslP ltac:(vm_compute; discriminate)
    ltac:(vm_compute; discriminate) enP (plain_entry enT) inp HP (valid_plain_entry img enT inp HT) Hi).
Qed.

Lemma empty_trace img en inp :
  valid_entry img en inp -> valid_input_either inp -> traces inp en nil.
Proof.
  intros Hen Hi. pose proof (valid_plain_entry img en inp Hen) as HP.
  destruct (AssembleP.asm_mok_P lim (plain_entry en) inp ltac:(vm_compute; discriminate) HP Hi)
    as [Leaves Safe].
  pose proof (run_of_tree pseg pc ph lim _ _ (plain_entry en) inp HP (valid_input_either_va_size _ Hi)
    (valid_input_either_reader _ Hi) (valid_input_either_image _ Hi)
    (PlainModel.plain_impl _ _ HP Hi) Leaves Safe) as (Htr & _).
  apply Htr. rewrite run_init_config. apply FOStep.obs_trace_cfg_nil.
Qed.



Definition main_realizes img
    (at_main : ExecEntry -> ProcInput -> machine_state -> Model -> Prop) : Prop :=
  forall en inp, valid_entry img en inp -> valid_input_either inp ->
    forall ms mo, at_main en inp ms mo ->
      let segs := run_segments (img_segments img) inp (en_sp en) (en_mmap_base en) in
      SpinAlgU2.srealizes segs (mkCfg (set_rom (seg_rom segs) ms) mo) (traces inp en).

Lemma realizes_at_main img at_main :
  main_realizes img at_main -> realizes_main img at_main traces.
Proof. intros H en inp Hv Hi. split; [exact (empty_trace img en inp Hv Hi)|exact (H en inp Hv Hi)]. Qed.
