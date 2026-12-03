(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITreeFO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import BudgetTransfer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Ledger Step.
Import ListNotations.
Local Open Scope Z_scope.

Section Transfer.
Variables segs : list Segment.
Variables narrow wide : SpuriousCfg.
Variable hi : Z.



Theorem transfer_halting S start :
  (forall tr c0, star_cfg segs narrow start tr c0 -> ~ budget_refused_at segs c0 ->
    forall evs r, sstep_cfg segs narrow c0 evs r ->
      sstep_cfg segs wide (set_limit hi c0) evs (limit_step_result hi r)) ->
  (forall tr c0, star_cfg segs narrow start tr c0 -> m_halted (cfg_model c0) = None -> ~ budget_refused_at segs c0 ->
    (exists evs c', sstep_cfg segs wide (set_limit hi c0) evs (SNext c')) ->
    exists evs r, sstep_cfg segs narrow c0 evs r) ->
  ~ reaches_budget_refused_cfg segs narrow start ->
  must_exit_in_at_cfg wide segs S (set_limit hi start) ->
  must_exit_in_at_cfg narrow segs S start.
Proof.
  intros Hlift Hprog Hno Hbig.
  enough (H : forall big, must_exit_in_at_cfg wide segs S big ->
    forall tr c, star_cfg segs narrow start tr c -> big = set_limit hi c ->
    must_exit_in_at_cfg narrow segs S c).
  { exact (H _ Hbig [] start (star_cfg_refl _ _ _) eq_refl). }
  clear Hbig. intros big Hbig. induction Hbig as [big code Hh Hin Hk|big Hh Hpr Herr Hnext IH];
    intros tr c Hreach ->.
  - apply (must_exit_in_at_cfg_halted _ _ _ _ code); assumption.
  - assert (Hat : ~ budget_refused_at segs c).
    { intros Hb. apply Hno. exists tr, c. auto. }
    apply must_exit_in_at_cfg_running; [exact Hh| | |].
    + apply (Hprog tr c Hreach Hh Hat). destruct Hpr as (es & [c'|] & Hs).
      * now exists es, c'.
      * exact (False_rect _ (Herr es Hs)).
    + intros evs Hs. exact (Herr evs (Hlift tr c Hreach Hat evs SError Hs)).
    + intros evs c' Hs. apply (IH evs _ (Hlift tr c Hreach Hat evs (SNext c') Hs) (tr ++ evs) c').
      * eapply ITreeFO.star_cfg_trans; [exact Hreach|exact (ITreeFO.star_cfg_one _ _ _ _ _ Hs)].
      * reflexivity.
Qed.
End Transfer.


Theorem must_exit_at_smaller_budget cfg img S lo hi en inp :
  lo <= hi -> ~ run_scfg_budget_refused cfg img lo en inp ->
  must_exit_in_scfg cfg S img hi en inp -> must_exit_in_scfg cfg S img lo en inp.
Proof.
  destruct img as [segs pc ph], en as [sp brk mb dr]. intros LE Hno Hexit.
  cbn [run_scfg_budget_refused must_exit_in_scfg] in *.
  set (vs := run_segments segs inp sp mb) in *.
  set (start := init_config vs pc ph sp brk mb dr lo inp) in *.
  assert (HL : ledger_ok lo (cfg_model start)) by apply init_ledger.
  apply (transfer_halting vs cfg cfg hi S start); [| |exact Hno|exact Hexit].
  - intros tr c Hreach Hat ev r Hs. exact (lift_step lo hi vs cfg c ev r Hs
      (star_ledger _ _ _ _ _ _ Hreach HL) LE Hat).
  - intros tr c Hreach _ Hat (ev & c' & Hs). exact (reflect_progress lo hi vs cfg c ev c' Hs
      (star_ledger _ _ _ _ _ _ Hreach HL) LE Hat).
Qed.
