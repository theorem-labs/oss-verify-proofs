(** * FO.FOCoreB — FO/FOCore's halts core KEEPING the target's budget premise (       , 2026-11-03; TL 19:05Z item 3,
      HFILE route (a))

    FOCore's [halts_core] drops [Equivalence.source_within_budget_scfg] ([halts_allowed_T_scfg_budgets_of_core]'s
    [_]). [halts_core_b] keeps it, so a halting proof may use that no budget-refused configuration is reachable
    (Lib/MustExitTreeFOB):
    - [halts_core_b]: every valid entry and input whose configured run reaches no budget-refused configuration must
      exit;
    - [halts_allowed_T_scfg_budgets_of_core_b]: the issued row's type from it;
    - [halts_core_b_of_core]: FOCore's [halts_core] gives it (the premise unused). NEW. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.

Definition halts_core_b (cfg : SpuriousCfg) (lim : Z) (S : list word) (img : Image) : Prop :=
  forall en inp,
    valid_entry img en inp ->
    valid_input inp ->
    ~ run_scfg_budget_refused cfg img lim en inp ->
    must_exit_in_scfg cfg S img lim en inp.

Lemma halts_allowed_T_scfg_budgets_of_core_b : forall cfg lim S img,
  halts_core_b cfg lim S img -> halts_allowed_T_scfg_budgets cfg lim S img.
Proof. intros cfg lim S img H en inp Hen Hv Hb. exact (H en inp Hen Hv Hb). Qed.

Lemma halts_core_b_of_core : forall cfg lim S img, halts_core cfg lim S img -> halts_core_b cfg lim S img.
Proof. intros cfg lim S img H en inp Hen Hv _. exact (H en inp Hen Hv). Qed.
