(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/fast_float/from_chars/proofs/lib/Common/RealizesHalts.v at commit theorem-labs/oss-verify-proofs@c5665593c2d8 (its whole content bar the abort section: refusal_decided_classic, decided_from_classic, the two cfg-monotonicity lemmas, exits_in, kill_free and their closure lemmas, realizes_cfg_must_exit_in and the three corollaries), with [realizes_cfg segs cfg] replaced throughout by skcms/iccprofile_info's Info.ShapeAlg.realizes, whose node relation is pinned to Info.ShapeAlg.CFG, and with the image premise taken as Info.ProofInfoPlan.realizes_spec_stmt rather than from_chars's image_realizes_cfg_e. *)
(* Modified by Theorem Labs, 2026-11: for LPS 727298f3, the walk induction names the read-only-backing premise (sys_rob), the bridge lifts the walk to the run's segments (RomStable.run_init) for an image with no vDSO, the launch facts are read from valid_entry, and the cited source commit is named by its public id; of that whole content, HaltsBridge.v does not hold must_exit_in_scfg_mono_classic, realizes_cfg_must_exit_in_le, spec_exits_in, no_kill_kill_free, must_exit_in_scfg_of_realizes, halts_allowed_of_realizes, halts_allowed_forced_only_of_realizes and halts_allowed_scfg_of_realizes: its must_exit_of_realizes_spec applies must_exit_in_at_cfg_mono_classic and realizes_must_exit_in directly, its exits_in_spec and kill_free_spec state exits_in and kill_free for this target's spec, and its halts_of_realizes_spec is the one halting theorem, at forced_only_cfg with budgets; every comment of the public RealizesHalts.v after its licence lines reads [comment removed for export], so the comments of HaltsBridge.v are its own. *)
(* Modified by gabelogan195, 2026-11: made from projects/skcms/iccprofile_info/proofs/lib/Halts/HaltsBridge.v at commit f92feaf8b7 (lines 4-140: the doc comment, the import block, the classical refusal lemmas, exits_in, kill_free and their closure lemmas, the walk realizes_must_exit_in, exits_in_spec and kill_free_spec), with skcms's Info.ShapeAlg.realizes and Info.ShapeAlg.CFG replaced by cjson/cjson_read_fuzzer's ShapeAlg.realizes and its node relation's Lib.Cfg.ACFG, the imports naming this harness's ShapeAlg, ShapeSpec, Lib.Cfg and Halts.SpecHalts, the doc comment's first sentence restated for an initial configuration, and without the PropExec.fp0 instance; skcms's must_exit_of_realizes_spec and halts_of_realizes_spec are replaced by must_exit_of_realizes_init, which takes the realization of the initial configuration that this harness's Glue.Top04 proves. *)
(* Modified by Theorem Labs, 2027-01: ported to LPS c0dd863a in the way that projects/skcms/iccprofile_info/proofs/lib/Halts/HaltsBridge.v was: the walk induction names the read-only-backing premise (sys_rob), and must_exit_of_realizes_init takes the premise that the image has no vDSO and lifts the realization to the run's segments with this tree's RomStable.run_init. *)
(** From a [realizes] fact about an initial configuration to the
    [must_exit_in_scfg] fact a halting statement asks for.

    [ShapeAlg.realizes] has no spinning leaf: its three constructors are a
    node that covers every step the configured relation admits, a halted
    configuration, and a rewriting of the realized set.  So a derivation of it
    is a well-founded tree of steps ending in halted configurations, and when
    every exit the set admits carries an allowed status and the set admits no
    death by a signal, the configuration must exit with an allowed status. *)

From Stdlib Require Import ZArith NArith List Bool.
From Stdlib Require Import Logic.Classical_Prop.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.cjson.cjson_read_fuzzer.lib Require Import ShapeAlg ShapeSpec.
From OSSVerify.Proofs.cjson.cjson_read_fuzzer.lib.Lib Require Import Cfg.
From OSSVerify.Proofs.cjson.cjson_read_fuzzer.lib Require RomStable.
From OSSVerify.Proofs.cjson.cjson_read_fuzzer.lib.Halts Require Import SpecHalts.

Import ListNotations.
Open Scope bv_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** ** The refusal question, answered classically *)

Lemma refusal_decided_classic : forall cfg i m, refusal_decided cfg i m.
Proof.
  intros cfg i m _.
  destruct (classic (exists eff' m' evs',
              syscall_spec i m (Ok eff' m' evs')
              /\ refusal_b i m (eff_ret eff') = false)) as [H | H];
    [left; exact H | right].
  intros eff' m' evs' Hs.
  destruct (refusal_b i m (eff_ret eff')) eqn:E; [reflexivity | exfalso].
  apply H. exists eff', m', evs'. split; [exact Hs | exact E].
Qed.

Lemma decided_from_classic : forall cfg segs c, decided_from cfg segs c.
Proof. intros cfg segs c tr c' x8 _ _. apply refusal_decided_classic. Qed.

Lemma must_exit_in_at_cfg_mono_classic : forall cfg1 cfg2 segs S c,
  cfg_le cfg1 cfg2 ->
  must_exit_in_at_cfg cfg2 segs S c ->
  must_exit_in_at_cfg cfg1 segs S c.
Proof.
  intros cfg1 cfg2 segs S c Hle H.
  exact (must_exit_in_at_cfg_mono cfg1 cfg2 segs S c Hle (decided_from_classic cfg1 segs c) H).
Qed.

(** ** What the realized set must say *)

Definition exits_in (S : list word) (T : TSet) : Prop :=
  forall tr code fs, T (tr ++ [ExitEv code fs]) -> In code S.

Definition kill_free (T : TSet) : Prop :=
  forall tr sig fs, ~ T (tr ++ [KillEv sig fs]).

Lemma exits_in_eq : forall S T T', t_eq T T' -> exits_in S T' -> exits_in S T.
Proof. intros S T T' Heq H tr code fs Htr. apply (H tr code fs). apply Heq. exact Htr. Qed.

Lemma kill_free_eq : forall T T', t_eq T T' -> kill_free T' -> kill_free T.
Proof. intros T T' Heq H tr sig fs Htr. apply (H tr sig fs). apply Heq. exact Htr. Qed.

Lemma node_shape_cont : forall (I : Type) (evs : I -> list event) (T : I -> TSet) i tr,
  T i tr -> t_alt (fun j => t_emit (evs j) (T j)) (evs i ++ tr).
Proof. intros I evs T i tr Htr. exists i. right. exists tr. split; [reflexivity | exact Htr]. Qed.

Lemma exits_in_cont : forall S (I : Type) (evs : I -> list event) (T : I -> TSet) i,
  exits_in S (t_alt (fun j => t_emit (evs j) (T j))) -> exits_in S (T i).
Proof.
  intros S I evs T i H tr code fs Htr.
  apply (H (evs i ++ tr) code fs). rewrite <- app_assoc. apply node_shape_cont. exact Htr.
Qed.

Lemma kill_free_cont : forall (I : Type) (evs : I -> list event) (T : I -> TSet) i,
  kill_free (t_alt (fun j => t_emit (evs j) (T j))) -> kill_free (T i).
Proof.
  intros I evs T i H tr sig fs Htr.
  apply (H (evs i ++ tr) sig fs). rewrite <- app_assoc. apply node_shape_cont. exact Htr.
Qed.

Lemma node_shape_self : forall (I : Type) (evs : I -> list event) (T : I -> TSet) i,
  t_alt (fun j => t_emit (evs j) (T j)) (evs i).
Proof. intros I evs T i. exists i. left. apply is_prefix_refl. Qed.

(** ** The walk *)

Section WithSegs.
Variable segs : list Segment.
Variable S : list word.

Theorem realizes_must_exit_in : forall c T,
  realizes segs c T ->
  m_halted (cfg_model c) = None ->
  exits_in S T ->
  kill_free T ->
  must_exit_in_at_cfg ACFG segs S c.
Proof.
  intros c T H;
    induction H as [c I evs nx T i0 Hnode Hrob Hcont IH | c Hh | c T T' H IH Heq];
    intros Hnone HE HK.
  - destruct Hnode as [Hcomp Hsound].
    apply must_exit_in_at_cfg_running.
    + exact Hnone.
    + exists (evs i0), (SNext (nx i0)). apply Hcomp.
    + intros e Herr. destruct (Hsound e SError Herr) as (i & _ & Hbad). discriminate Hbad.
    + intros e c' Hss.
      destruct (Hsound e (SNext c') Hss) as (i & He & Hc'). injection Hc' as Hc'. subst e c'.
      destruct (m_halted (cfg_model (nx i))) as [code |] eqn:Hh.
      * destruct (sstep_cfg_next_halts_by_exit _ _ _ _ _ Hss)
          as [Hn | [(evs0 & code0 & Hevs & Hcode0 & Hk0) | (evs0 & sig & Hevs & Hsig)]].
        -- exfalso. rewrite Hn in Hh. discriminate Hh.
        -- apply (must_exit_in_at_cfg_halted ACFG segs S (nx i) code0 Hcode0); [| exact Hk0].
           apply (HE evs0 code0 (m_fs (cfg_model (nx i)))). rewrite <- Hevs. apply node_shape_self.
        -- exfalso. apply (HK evs0 sig (m_fs (cfg_model (nx i)))). rewrite <- Hevs. apply node_shape_self.
      * apply (IH i Hh).
        -- exact (exits_in_cont S I evs T i HE).
        -- exact (kill_free_cont I evs T i HK).
  - exfalso. exact (Hh Hnone).
  - apply IH; [exact Hnone | exact (exits_in_eq S T T' Heq HE) | exact (kill_free_eq T T' Heq HK)].
Qed.

End WithSegs.

(** ** The two facts of [SpecHalts], in the form the walk consumes *)

Lemma exits_in_spec : forall argv fs0, exits_in HALT_CODES (spec argv fs0).
Proof.
  intros argv fs0 tr code fs Htr.
  apply (exs_spec argv fs0 _ code fs Htr). apply in_app_iff. right. left. reflexivity.
Qed.

Lemma kill_free_spec : forall argv fs0, kill_free (spec argv fs0).
Proof.
  intros argv fs0 tr sig fs Htr.
  apply (nk_spec argv fs0 _ sig fs Htr). apply in_app_iff. right. left. reflexivity.
Qed.

(** ** From a realization of the initial configuration to the halting fact

    The realization is judged under [ACFG], where only the memory family is
    never refused without cause; the halting statements judge runs under
    [forced_only_cfg], which refuses less, so every step the latter admits
    the former admits too, and the walk carries over.

    The run reads the image against [run_segments segs inp sp mbase] and starts
    over that list, so [RomStable.run_init] first lifts the realization to it.
    Its premise, that the image has no vDSO, is proved in [HaltsTops] at each
    image. *)
Theorem must_exit_of_realizes_init : forall segs pc ph lim sp brk mbase rnd inp,
  vdso_image segs = None ->
  realizes segs (init_config segs pc ph sp brk mbase rnd lim inp) (spec (in_argv inp) (in_fs inp)) ->
  must_exit_in_scfg forced_only_cfg HALT_CODES (mkImage segs pc ph) lim (mkEntry sp brk mbase rnd) inp.
Proof.
  intros segs pc ph lim sp brk mbase rnd inp Hvi HR.
  cbn [must_exit_in_scfg].
  apply (must_exit_in_at_cfg_mono_classic forced_only_cfg ACFG (run_segments segs inp sp mbase) HALT_CODES _
           (forced_only_cfg_least ACFG)).
  apply (realizes_must_exit_in (run_segments segs inp sp mbase) HALT_CODES _ (spec (in_argv inp) (in_fs inp))
           (RomStable.run_init segs inp sp mbase pc ph brk rnd lim _ Hvi HR)).
  - cbn [init_config cfg_model]. reflexivity.
  - exact (exits_in_spec (in_argv inp) (in_fs inp)).
  - exact (kill_free_spec (in_argv inp) (in_fs inp)).
Qed.
