(* SPDX-License-Identifier: MIT *)
(** * MustExitNarrowU (a copy of lib/plain_halts/MustExitNarrow.v): narrowing the exit set of a must-exit derivation by the exit events of its runs

    [must_exit_in_at_cfg cfg segs S1 c] says every run from [c] (at [cfg]) steps without error until it halts with a
    status in [S1], unkilled.  If moreover every exit event on every path from [c] carries a status in [S2], the
    same derivation shows [must_exit_in_at_cfg cfg segs S2 c]: the halted leaves are reached by a step whose events
    end in that exit event ([sstep_next_halts_by_exit]).  [must_exit_in_scfg_narrow] reads the premise on the
    run's observable traces from the initial configuration. *)

From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
Import ListNotations.

Section Narrow.
Variable segs : list Segment.
Variable cfg : SpuriousCfg.

Lemma must_exit_in_at_cfg_narrow : forall (S1 S2 : list word) c,
  must_exit_in_at_cfg cfg segs S1 c ->
  m_halted (cfg_model c) = None ->
  (forall tr code fs c', star_cfg segs cfg c (tr ++ [ExitEv code fs]) c' ->
                         m_halted (cfg_model c') = Some code -> In code S2) ->
  must_exit_in_at_cfg cfg segs S2 c.
Proof.
  intros S1 S2 c Hme.
  induction Hme as [c code Hh Hin Hk | c Hnone Hprog Hnoerr Hnext IH]; intros Hrun Hex.
  - congruence.
  - apply must_exit_in_at_cfg_running; [exact Hnone | exact Hprog | exact Hnoerr |].
    intros evs c1 Hss.
    destruct (m_halted (cfg_model c1)) as [k |] eqn:Hh1.
    + assert (Hnk : m_killed (cfg_model c1) = None).
      { pose proof (Hnext evs c1 Hss) as Hme1.
        inversion Hme1 as [c2 code2 Hh2 Hin2 Hk2 | c2 Hn2 Hp2 He2 Hx2]; subst; [exact Hk2 | congruence]. }
      destruct (sstep_next_halts_by_exit segs c evs c1 (sstep_cfg_sub segs cfg _ _ _ Hss))
        as [Hn | [(evs0 & code0 & Hevs & Hcode0 & _) | (evs0 & sig & Hevs & Hsig)]].
      * congruence.
      * assert (Hc : code0 = k) by congruence. subst code0.
        apply (must_exit_in_at_cfg_halted cfg segs S2 c1 k Hh1); [| exact Hnk].
        apply (Hex evs0 k (m_fs (cfg_model c1)) c1); [| exact Hh1].
        rewrite <- Hevs. rewrite <- (app_nil_r evs).
        exact (star_cfg_step segs cfg _ _ _ _ _ Hss (star_cfg_refl segs cfg c1)).
      * congruence.
    + apply (IH evs c1 Hss Hh1).
      intros tr code fs c' Hstar Hh'.
      apply (Hex (evs ++ tr) code fs c'); [| exact Hh'].
      rewrite <- app_assoc. exact (star_cfg_step segs cfg _ _ _ _ _ Hss Hstar).
Qed.

End Narrow.

Lemma must_exit_in_scfg_narrow : forall cfg (S1 S2 : list word) img lim en inp,
  must_exit_in_scfg cfg S1 img lim en inp ->
  (forall tr code fs, bh_traces (run_scfg cfg img lim en inp) (tr ++ [ExitEv code fs]) -> In code S2) ->
  must_exit_in_scfg cfg S2 img lim en inp.
Proof.
  intros cfg S1 S2 [segs pc ph] lim [sp brk0 mbase rnd] inp Hme Htr.
  cbn [must_exit_in_scfg run_scfg] in *.
  apply (must_exit_in_at_cfg_narrow _ cfg S1 S2 _ Hme); [reflexivity |].
  intros tr code fs c' Hstar _. apply (Htr tr code fs).
  unfold obs_trace_cfg. exists (tr ++ [ExitEv code fs]), c'. split; [exact Hstar | apply is_prefix_refl].
Qed.
