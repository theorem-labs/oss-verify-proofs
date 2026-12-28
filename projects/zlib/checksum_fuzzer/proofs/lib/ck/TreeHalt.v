(* SPDX-License-Identifier: MIT *)
(** * ck/TreeHalt: a tree whose exits are in S makes its run exit in S

    [Lib/ITreeFO.tree_at_must_exit_cfg] needs every code that [nexit] can
    give to be in [S], for every node and model.  That holds only for the
    set of all codes, so it gives [must_exit_in] for that set only.
    [tree_at_must_exit_ends] needs less: every exit that the tree's own
    traces end in has its code in [S] ([exits_in]).  So a tree whose traces
    are a model's gives [must_exit_in] for every set the model ends in
    ([OTraces.ends_in]).  The proof is [tree_at_must_exit_cfg]'s, with the
    exit premise read along the tree.

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Exec ITree ITreeFO.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Exec ITree ITreeFO.
Import ListNotations.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section TreeHalt.

Variable cfg : SpuriousCfg.
Variable node : Type.
Variable segs : list Segment.
Variable at_node : node -> machine_state -> Prop.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable minv : Model -> Prop.
Variable nsafe : node -> Model -> Prop.
Hypothesis NS : node_sound_cfg cfg node segs at_node nstep nexit minv nsafe.

Local Notation TreeAt t Q ms mo := (tree_at segs at_node nstep minv nsafe t Q ms mo).
Local Notation ISI := (impl_sstep_inv_cfg cfg node segs at_node nstep nexit minv nsafe NS).

(** Every exit the tree's traces end in has its code in [S]. *)
Definition exits_in (S : list word) {R} (t : itree node R) (mo : Model) : Prop :=
  forall tr code fs, ttrace nstep nexit t mo (tr ++ [ExitEv code fs]) -> In code S.

Lemma exits_in_exit : forall S {R} n (k : resp -> itree node R) mo code mo',
  exits_in S (Vis n k) mo -> nexit n mo code mo' -> In code S.
Proof using node nstep nexit. ltac2:(PinC.pin_clear [@node; @nstep; @nexit]).
  intros S R n k mo code mo' H Hex. apply (H [] code (m_fs mo')). cbn. left.
  exists code, mo'. split; [exact Hex | reflexivity].
Qed.

Lemma exits_in_step : forall S {R} n (k : resp -> itree node R) mo rsp mo' evs,
  exits_in S (Vis n k) mo -> nstep n mo rsp mo' evs -> exits_in S (k rsp) mo'.
Proof using node nstep nexit. ltac2:(PinC.pin_clear [@node; @nstep; @nexit]).
  intros S R n k mo rsp mo' evs H Hst tr code fs Ht. apply (H (evs ++ tr) code fs). cbn. right.
  exists rsp, mo', evs, (tr ++ [ExitEv code fs]). split; [exact Hst |]. split; [exact Ht |].
  rewrite app_assoc. reflexivity.
Qed.

Theorem tree_at_must_exit_ends : forall (S : list word) {R} (t : itree node R) Q ms mo,
  exits_in S t mo ->
  TreeAt t Q ms mo ->
  must_exit_in_at_cfg cfg segs S (mkCfg ms mo).
Proof using cfg node segs at_node nstep nexit minv nsafe NS. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node;
  @nstep; @nexit; @minv; @nsafe; @NS]).
  intros S R t. induction t as [r | n k IH]; intros Q ms mo HS HT.
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret node nstep r mo Hl).
  - pose proof HT as HT0. destruct HT as (Ht & Hl & Hh & Hinv & Hsf).
    cbn in Ht. destruct Ht as (ms1 & Hm & Hat & Hk).
    assert (MAIN : forall msx, msteps segs msx ms1 -> must_exit_in_at_cfg cfg segs S (mkCfg msx mo)).
    { intros msx Hmx. induction Hmx as [msx | msx msa msb Hstep Hrest IHm].
      - assert (HTx : TreeAt (Vis n k) Q msx mo).
        { split; [| split; [exact Hl | split; [exact Hh | split; [exact Hinv | exact Hsf]]]].
          cbn. exists msx. split; [apply msteps_refl |]. split; [exact Hat | exact Hk]. }
        apply must_exit_in_at_cfg_running.
        + exact Hh.
        + destruct (nsc_progress cfg node segs at_node nstep nexit minv nsafe NS n msx mo Hat Hh Hinv (proj1 Hsf))
            as [(rsp & mo' & evs & Hst) | (code & mo' & Hex)].
          * destruct (nsc_sound cfg node segs at_node nstep nexit minv nsafe NS n msx mo rsp mo' evs Hat Hh Hinv (proj1 Hsf) Hst)
              as (_ & _ & Hss).
            exists evs, (SNext (mkCfg (nret msx rsp) mo')). exact Hss.
          * destruct (nsc_exit cfg node segs at_node nstep nexit minv nsafe NS n msx mo code mo' Hat Hh Hinv (proj1 Hsf) Hex)
              as (_ & Hss).
            exists [ExitEv code (m_fs mo')], (SNext (mkCfg msx mo')). exact Hss.
        + intros evs Herr.
          destruct (ISI (Vis n k) Q msx mo evs SError HTx Herr)
            as [(ms' & E & _) | [(n' & k' & rsp & mo' & _ & _ & E & _) | (n' & k' & code & mo' & _ & _ & E & _)]];
            discriminate E.
        + intros evs c' Hss.
          destruct (ISI (Vis n k) Q msx mo evs (SNext c') HTx Hss)
            as [(ms' & E & _ & Hms & _) | [(n' & k' & rsp & mo' & Et & _ & E & Hst & HT')
               | (n' & k' & code & mo' & Et & _ & E & Hex & Hevs & Hh')]].
          * exfalso. pose proof (mstep_not_svc segs msx ms' Hms) as Hn.
            exact (nsc_pending cfg node segs at_node nstep nexit minv nsafe NS n msx Hat Hn).
          * injection Et as En Ek. subst n' k'. injection E as ->.
            apply (IH rsp Q (nret msx rsp) mo' (exits_in_step S n k mo rsp mo' evs HS Hst) HT').
          * injection Et as En Ek. subst n' k'. injection E as ->. subst evs.
            apply (must_exit_in_at_cfg_halted cfg segs S (mkCfg msx mo') code).
            -- exact Hh'.
            -- exact (exits_in_exit S n k mo code mo' HS Hex).
            -- exact (sstep_cfg_exit_event_not_killed cfg segs (mkCfg msx mo) code (m_fs mo') (mkCfg msx mo') Hss Hh').
      - assert (HTx : TreeAt (Vis n k) Q msx mo).
        { split; [| split; [exact Hl | split; [exact Hh | split; [exact Hinv | exact Hsf]]]].
          cbn. exists msb. split; [eapply msteps_cons; eassumption |]. split; [exact Hat | exact Hk]. }
        apply must_exit_in_at_cfg_running.
        + exact Hh.
        + exists [], (SNext (mkCfg msa mo)).
          apply mstep_sstep_cfg;
            [exact Hh | exact (nsc_nolazy cfg node segs at_node nstep nexit minv nsafe NS mo Hinv) | exact Hstep].
        + intros evs Herr.
          destruct (ISI (Vis n k) Q msx mo evs SError HTx Herr)
            as [(ms' & E & _) | [(n' & k' & rsp & mo' & _ & _ & E & _) | (n' & k' & code & mo' & _ & _ & E & _)]];
            discriminate E.
        + intros evs c' Hss.
          destruct (ISI (Vis n k) Q msx mo evs (SNext c') HTx Hss)
            as [(ms' & E & _ & Hms & _) | [(n' & k' & rsp & mo' & Et & Hat' & _) | (n' & k' & code & mo' & Et & Hat' & _)]].
          * injection E as ->. rewrite (mstep_det segs msx ms' msa Hms Hstep). exact (IHm Hm Hat Hk).
          * exfalso. exact (nsc_pending cfg node segs at_node nstep nexit minv nsafe NS n' msx Hat' (mstep_not_svc segs msx msa Hstep)).
          * exfalso. exact (nsc_pending cfg node segs at_node nstep nexit minv nsafe NS n' msx Hat' (mstep_not_svc segs msx msa Hstep)). }
    exact (MAIN ms Hm).
Qed.

Theorem impl_run_must_exit_ends : forall (S : list word) {R} (t : itree node R) Q ms mo,
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  exits_in S t mo ->
  must_exit_in_at_cfg cfg segs S (mkCfg ms mo).
Proof using cfg node segs at_node nstep nexit minv nsafe NS. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node;
  @nstep; @nexit; @minv; @nsafe; @NS]).
  intros S R t Q ms mo Ht Hl Hh Hinv Hsf HS.
  apply (tree_at_must_exit_ends S t Q ms mo HS).
  split; [exact Ht | split; [exact Hl | split; [exact Hh | split; [exact Hinv | exact Hsf]]]].
Qed.

End TreeHalt.
