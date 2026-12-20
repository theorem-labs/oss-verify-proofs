(** * Lib.MustExitTreeFOB — Lib/MustExitTreeFO over the node relation LESS budget-refused alloc steps, under the
      target's budget premise (       , 2026-11-03; TL 19:05Z item 3, HFILE route (a);         18:57Z item 3)

    The target's halts row takes [Equivalence.source_within_budget_scfg], which is [~ run_scfg_budget_refused]: no
    budget-refused configuration ([Run.budget_refused_at]) is reachable by the configured run. gzio's FOCore shell
    drops that premise. Here it is kept and carried through the tree induction:
    - [nrefused]: a node-level mark (a parameter here; for Lib/Nodes' nodes, GzH/GzioNodesFOB's), and
      [nstep_b n mo rsp mo' evs := nstep n mo rsp mo' evs /\ ~ nrefused n mo], the node relation less the steps
      of a marked node;
    - [NR]: a marked node, at a configuration it is at, is budget-refused there ([budget_refused_at]). This is the
      alloc nodes' soundness clause, per node;
    - [nbr_star] / [nbr_not_refused]: "no budget-refused configuration is reachable" is kept along configured steps,
      and at a node it says the node is not marked;
    - [tree_at_must_exit_in_cfg_b]: MustExitTreeFO's [tree_at_must_exit_in_cfg] for a tree over [nstep_b] (the model
      side may then use what an unmarked alloc step gives: success), from a configuration whose run reaches no
      budget-refused configuration;
    - [must_exit_in_scfg_of_tree_fo_b]: GzHalts' [must_exit_in_scfg_of_tree_fo] in that form, from the run-level
      premise [~ run_scfg_budget_refused].
    The node soundness [NS] is the ordinary [node_sound_cfg] over the full relation [nstep]. NEW. *)

From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Exec ITree MustExitTree ITreeFO MustExitTreeFO RegsEquiv
  RegsEquivFO.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

(** The mark and its reachability read a configuration only up to [cfg_eqv] (RegsEquiv's [unmodeled_at_eqv]'s walk). *)
Lemma budget_refused_at_eqv : forall segs c c', cfg_eqv c c' -> budget_refused_at segs c -> budget_refused_at segs c'.
Proof.
  intros segs [ms mo] [ms' mo'] [Hms Hmo] Hb; simpl in Hms, Hmo; subst.
  unfold budget_refused_at in *. cbn [cfg_ms cfg_model] in *. destruct Hb as (Hh & Hcase).
  pose proof Hms as (_ & _ & Hpc & Hsvc & _ & _ & _ & _).
  (* at c0dd863a the no-pending-call case has two arms: an access report the model cannot materialize, or a
     vDSO entry whose system call the model cannot materialize *)
  split; [exact Hh|].
  destruct Hcase as [(Hnone & [(report & Hstep & Hmat) | (Hunm & fn & n & eff & model' & evs & Hfn & Hrest)])
                    | (x8 & Hsome & Hrest)].
  - left. split; [congruence|]. left.
    pose proof (step_accesses_eqv segs ms ms' Hms) as Hres. rewrite Hstep in Hres.
    destruct (RiscvSemantics.step_accesses segs ms') as [r'| |] eqn:E'; simpl in Hres; try contradiction.
    destruct Hres as [_ Hacc]. exists r'. split; [reflexivity|]. rewrite <- Hacc. exact Hmat.
  - left. split; [congruence|]. right. split.
    + match type of Hunm with mi_account_step segs ms ?M = _ =>
        pose proof (mi_account_step_eqv segs ms ms' M Hms) as Hres; rewrite Hunm in Hres;
        destruct (mi_account_step segs ms' M) as [[? ?]| |]; simpl in Hres; try contradiction; reflexivity
      end.
    + exists fn, n, eff, model', evs. unfold ms_pc in *. rewrite <- Hpc.
      rewrite <- (sys_input_eqv segs ms ms' (Z_to_bv 64 n) Hms). exact (conj Hfn Hrest).
  - right. exists x8. split; [congruence|]. rewrite <- (sys_input_eqv segs ms ms' x8 Hms). exact Hrest.
Qed.

Lemma reaches_budget_refused_cfg_eqv : forall segs cfg c c', cfg_eqv c c' ->
  reaches_budget_refused_cfg segs cfg c -> reaches_budget_refused_cfg segs cfg c'.
Proof.
  intros segs cfg c c' Heqv (tr & c1 & Hstar & Hb).
  destruct (star_eqv_fo segs cfg c tr c1 Hstar c' Heqv) as (c1' & Hstar' & H1).
  exists tr, c1'. split; [exact Hstar'| exact (budget_refused_at_eqv segs c1 c1' H1 Hb)].
Qed.

Section StarB.
Variable segs : list Segment.
Variable cfg : SpuriousCfg.

Lemma star_cfg_trans_b : forall c0 tr1 c1 tr2 c2,
  star_cfg segs cfg c0 tr1 c1 -> star_cfg segs cfg c1 tr2 c2 -> star_cfg segs cfg c0 (tr1 ++ tr2) c2.
Proof.
  intros c0 tr1 c1 tr2 c2 H1. induction H1 as [c | ca evs cb tr cc Hs Hr IH]; intros H2; [exact H2|].
  rewrite <- app_assoc. eapply star_cfg_step; [exact Hs | exact (IH H2)].
Qed.

(** No budget-refused configuration reachable, kept along configured steps. *)
Lemma nbr_star : forall c0 tr c1,
  star_cfg segs cfg c0 tr c1 -> ~ reaches_budget_refused_cfg segs cfg c0 -> ~ reaches_budget_refused_cfg segs cfg c1.
Proof.
  intros c0 tr c1 Hs Hn (tr' & c & Hs' & Hb). apply Hn. exists (tr ++ tr'), c.
  split; [exact (star_cfg_trans_b _ _ _ _ _ Hs Hs') | exact Hb].
Qed.

Lemma nbr_one : forall c0 evs c1,
  sstep_cfg segs cfg c0 evs (SNext c1) -> ~ reaches_budget_refused_cfg segs cfg c0 ->
  ~ reaches_budget_refused_cfg segs cfg c1.
Proof.
  intros c0 evs c1 Hs. apply (nbr_star c0 (evs ++ [])). eapply star_cfg_step; [exact Hs | apply star_cfg_refl].
Qed.

Lemma nbr_here : forall c, ~ reaches_budget_refused_cfg segs cfg c -> ~ budget_refused_at segs c.
Proof. intros c Hn Hb. apply Hn. exists [], c. split; [apply star_cfg_refl | exact Hb]. Qed.
End StarB.

Section MustExitTreeFOB.
Variable cfg : SpuriousCfg.
Variable node : Type.
Variable segs : list Segment.
Variable at_node : node -> machine_state -> Prop.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable minv : Model -> Prop.
Variable nsafe : node -> Model -> Prop.
Hypothesis NS : node_sound_cfg cfg node segs at_node nstep nexit minv nsafe.
Variable S : list word.
Hypothesis EX : exits_ok node at_node nexit minv nsafe S.
(** The node-level mark, and its soundness: a marked node is budget-refused where it is. *)
Variable nrefused : node -> Model -> Prop.
Hypothesis NR : forall n ms mo, at_node n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
  nrefused n mo -> budget_refused_at segs (mkCfg ms mo).

(** The node relation less the steps of a marked node. *)
Definition nstep_b (n : node) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  nstep n mo rsp mo' evs /\ ~ nrefused n mo.

Local Notation ME c := (must_exit_in_at_cfg cfg segs S c).
Local Notation tree_atb := (ITree.tree_at segs at_node nstep_b minv nsafe).
Local Notation NBR c := (~ reaches_budget_refused_cfg segs cfg c).

Lemma nbr_not_refused : forall n ms mo, at_node n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
  NBR (mkCfg ms mo) -> ~ nrefused n mo.
Proof. intros n ms mo Hat Hh Hinv Hs Hn Hr. exact (nbr_here segs cfg _ Hn (NR n ms mo Hat Hh Hinv Hs Hr)). Qed.

Theorem tree_at_must_exit_in_cfg_b : forall (R : Type) (t : itree node R) Q ms mo,
  tree_atb t Q ms mo -> NBR (mkCfg ms mo) -> ME (mkCfg ms mo).
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros Q ms mo HT HN.
  3: { destruct (tree_at_pick node segs at_node nstep_b minv nsafe k Q ms mo HT) as [bs HT']. exact (IH bs Q ms mo HT' HN). }
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret _ nstep_b r mo Hl).
  - pose proof HT as (Himpl & Hl & Hh & Hinv & Hsf).
    cbn [ITree.impl] in Himpl. destruct Himpl as (ms1 & Hrun & Hat & Hk).
    pose proof (nsc_lazy _ _ _ _ _ _ _ _ NS mo Hinv) as Hlz.
    assert (HN1 : NBR (mkCfg ms1 mo)) by exact (nbr_star segs cfg _ _ _ (msteps_star_cfg cfg segs ms ms1 mo Hh Hlz Hrun) HN).
    pose proof (nbr_not_refused n ms1 mo Hat Hh Hinv (proj1 Hsf) HN1) as Hnr.
    apply (msteps_must_exit_cfg cfg node segs at_node nstep nexit minv nsafe NS S ms ms1 mo Hh Hinv Hrun).
    apply must_exit_in_at_cfg_running.
    + exact Hh.
    + destruct (nsc_progress _ _ _ _ _ _ _ _ NS n ms1 mo Hat Hh Hinv (proj1 Hsf))
        as [(rsp & mo' & evs & Hst)|(code & mo' & Hex)].
      * destruct (nsc_sound _ _ _ _ _ _ _ _ NS n ms1 mo rsp mo' evs Hat Hh Hinv (proj1 Hsf) Hst) as (_ & _ & Hss).
        eexists _, _. exact Hss.
      * destruct (nsc_exit _ _ _ _ _ _ _ _ NS n ms1 mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as [_ Hss].
        eexists _, _. exact Hss.
    + intros evs Herr.
      destruct (nsc_complete _ _ _ _ _ _ _ _ NS n ms1 mo evs SError Hat Hh Hinv (proj1 Hsf) Herr)
        as [(rsp & mo' & HX & _)|(code & mo' & HX & _ & _)]; discriminate HX.
    + intros evs c' Hss.
      destruct (nsc_complete _ _ _ _ _ _ _ _ NS n ms1 mo evs (SNext c') Hat Hh Hinv (proj1 Hsf) Hss)
        as [(rsp & mo' & HX & Hst)|(code & mo' & HX & Hex & _)].
      * injection HX as ->.
        assert (Hstb : nstep_b n mo rsp mo' evs) by (split; [exact Hst | exact Hnr]).
        destruct (nsc_sound _ _ _ _ _ _ _ _ NS n ms1 mo rsp mo' evs Hat Hh Hinv (proj1 Hsf) Hst) as (Hh' & Hinv' & Hss').
        apply (IH rsp Q (nret ms1 rsp) mo').
        -- split; [apply Hk|]. split; [exact (leaves_unreachable_m_step _ nstep_b n k mo rsp mo' evs Hl Hstb)|].
           split; [exact Hh'|]. split; [exact Hinv'|]. exact (tsafe_step _ nstep_b nsafe n k mo rsp mo' evs Hsf Hstb).
        -- exact (nbr_one segs cfg _ _ _ Hss HN1).
      * injection HX as ->.
        destruct (nsc_exit _ _ _ _ _ _ _ _ NS n ms1 mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as [Hh' _].
        destruct (EX n ms1 mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as [Hin Hk0].
        apply (must_exit_in_at_cfg_halted cfg segs S (mkCfg ms1 mo') code); [exact Hh'| exact Hin| exact Hk0].
Qed.
End MustExitTreeFOB.
