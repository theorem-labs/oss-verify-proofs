(* SPDX-License-Identifier: MIT *)
(** * ck/CTreeRun: the run of a program that implements a choice tree

    [CTree.implC segs at_node c Q ms]: from [ms] the machine reaches the nodes of [c], and at a choice it takes one of
    the two branches.  For such a run, over a step relation with a rule for refused memory ([sstep_cfg]):
    - every trace of the run is a prefix of a trace that [CTreeGame.angel] has ([crun_angel]);
    - every trace that [CTreeGame.demon] has is a trace of the run ([demon_crun]);
    - the run reaches no error ([crun_safe]);
    - the run ends in an exit whose code is in [S], if every exit of the tree has its code in [S] ([crun_must_exit]).
    [Lib/ITreeFOAndRegsEquivFO.ITreeFO] has the like for a tree without choices; here the branch is found from the run
    itself, step by step, so no function that picks the branches is needed. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More ITree ITreeFOAndRegsEquivFO CTree CTreeGame.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MemAnd3More.Exec
  ITree ITreeFOAndRegsEquivFO.ITreeFO CTree
  CTreeGame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import ListNotations.

(** [c'] is [c] with the branches of its first choices taken. *)
Fixpoint branch {node R : Type} (c c' : ctree node R) : Prop :=
  match c with
  | CChoice a b => branch a c' \/ branch b c'
  | _ => c' = c
  end.

Lemma branch_angel : forall {node R} step exit_ (c c' : ctree node R) mo tr K,
  branch c c' -> angel step exit_ c' mo tr K -> angel step exit_ c mo tr K.
Proof.
  intros node R step exit_ c. induction c as [r | n k IH | a IHa b IHb]; intros c' mo tr K HB H; cbn in HB.
  - subst c'. exact H.
  - subst c'. exact H.
  - destruct HB as [HB | HB]; [left; exact (IHa c' mo tr K HB H) | right; exact (IHb c' mo tr K HB H)].
Qed.

Section CTreeRun.
Variable cfg : SpuriousCfg.
Variable node : Type.
Variable segs : list Segment.
Variable at_node : node -> machine_state -> Prop.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable minv : Model -> Prop.
Variable nsafe : node -> Model -> Prop.
Hypothesis NS : node_sound_cfg cfg node segs at_node nstep nexit minv nsafe.

(** The run is at [ms] and [mo] on the way through [c]: its nodes are safe, and it does not reach a leaf. *)
Definition cat {R} (c : ctree node R) (Q : R -> machine_state -> Prop) (ms : machine_state) (mo : Model) : Prop :=
  implC segs at_node c Q ms /\ call nstep nsafe (fun _ _ => False) c mo /\ m_halted mo = None /\ minv mo.

(** At a choice the run says which branch it takes. *)
Lemma cat_choice : forall {R} (a b : ctree node R) Q ms mo, cat (CChoice a b) Q ms mo -> cat a Q ms mo \/ cat b Q ms mo.
Proof using . ltac2:(PinC.pin_clear []).
  intros R a b Q ms mo (HI & [HCa HCb] & Hh & Hinv). cbn in HI. destruct HI as (ms1 & Hm & [HI | HI]); [left | right].
  - split; [| split; [exact HCa | split; assumption]].
    apply (implC_evt node segs at_node a Q (fun m => m = ms1)); [exists ms1; split; [exact Hm | reflexivity] |].
    intros ms' ->. exact HI.
  - split; [| split; [exact HCb | split; assumption]].
    apply (implC_evt node segs at_node b Q (fun m => m = ms1)); [exists ms1; split; [exact Hm | reflexivity] |].
    intros ms' ->. exact HI.
Qed.

Lemma cat_branch : forall {R} (c : ctree node R) Q ms mo, cat c Q ms mo ->
  exists n k, branch c (CVis n k) /\ cat (CVis n k) Q ms mo.
Proof using . ltac2:(PinC.pin_clear []).
  intros R c. induction c as [r | n k IH | a IHa b IHb]; intros Q ms mo HA.
  - destruct HA as (_ & [] & _).
  - exists n, k. split; [reflexivity | exact HA].
  - destruct (cat_choice a b Q ms mo HA) as [HA' | HA'].
    + destruct (IHa Q ms mo HA') as (n & k & HB & H). exists n, k. split; [left; exact HB | exact H].
    + destruct (IHb Q ms mo HA') as (n & k & HB & H). exists n, k. split; [right; exact HB | exact H].
Qed.

(** One kernel step at a node. *)
Lemma cat_answer : forall {R} n (k : resp -> ctree node R) Q ms1 mo rsp mo' evs,
  at_node n ms1 -> (forall rsp, implC segs at_node (k rsp) Q (nret ms1 rsp)) ->
  call nstep nsafe (fun _ _ => False) (CVis n k) mo -> m_halted mo = None -> minv mo -> nstep n mo rsp mo' evs ->
  cat (k rsp) Q (nret ms1 rsp) mo' /\ sstep_cfg segs cfg (mkCfg ms1 mo) evs (SNext (mkCfg (nret ms1 rsp) mo')).
Proof using NS. ltac2:(PinC.pin_clear [@NS]).
  intros R n k Q ms1 mo rsp mo' evs Hat Hk [Hsf HC] Hh Hinv Hst.
  destruct (nsc_sound _ _ _ _ _ _ _ _ NS n ms1 mo rsp mo' evs Hat Hh Hinv Hsf Hst) as (Hh' & Hinv' & Hss).
  split; [| exact Hss]. split; [apply Hk |]. split; [exact (HC _ _ _ Hst) |]. split; assumption.
Qed.

(** One step of the run on its way to a node. *)
Lemma cat_sstep_inv : forall {R} n (k : resp -> ctree node R) Q ms mo evs X,
  cat (CVis n k) Q ms mo -> sstep_cfg segs cfg (mkCfg ms mo) evs X ->
     (exists ms', X = SNext (mkCfg ms' mo) /\ evs = [] /\ mstep segs ms ms' /\ cat (CVis n k) Q ms' mo)
  \/ (exists rsp mo', at_node n ms /\ X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs
        /\ cat (k rsp) Q (nret ms rsp) mo')
  \/ (exists code mo', at_node n ms /\ X = SNext (mkCfg ms mo') /\ nexit n mo code mo'
        /\ evs = [ExitEv code (m_fs mo')] /\ m_halted mo' = Some code).
Proof using NS. ltac2:(PinC.pin_clear [@NS]).
  intros R n k Q ms mo evs X (HI & HC & Hh & Hinv) Hss. cbn in HI. destruct HI as (ms1 & Hm & Hat & Hk).
  inversion Hm as [ms0 E | ms0 msa msb H1 H2]; subst.
  - destruct (nsc_complete _ _ _ _ _ _ _ _ NS n ms1 mo evs X Hat Hh Hinv (proj1 HC) Hss)
      as [(rsp & mo' & HX & Hst) | (code & mo' & HX & Hex & Hevs)].
    + right; left. destruct (cat_answer n k Q ms1 mo rsp mo' evs Hat Hk HC Hh Hinv Hst) as [HA _].
      exists rsp, mo'. auto.
    + right; right. destruct (nsc_exit _ _ _ _ _ _ _ _ NS n ms1 mo code mo' Hat Hh Hinv (proj1 HC) Hex) as (Hh' & _).
      exists code, mo'. repeat split; auto.
  - left. destruct (sstep_cfg_mstep_inv cfg segs ms mo msa evs X (nsc_nolazy _ _ _ _ _ _ _ _ NS mo Hinv) H1 Hss) as (->
    & ->).
    exists msa. split; [reflexivity |]. split; [reflexivity |]. split; [exact H1 |].
    split; [cbn; exists ms1; split; [exact H2 | split; assumption] |]. split; [exact HC |]. split; assumption.
Qed.

Lemma cat_angel_exists : forall {R} (c : ctree node R) Q ms mo, cat c Q ms mo ->
  exists full, angel nstep nexit c mo full Kend.
Proof using NS. ltac2:(PinC.pin_clear [@NS]).
  intros R c. induction c as [r | n k IH | a IHa b IHb]; intros Q ms mo HA.
  - destruct HA as (_ & [] & _).
  - destruct HA as (HI & HC & Hh & Hinv). cbn in HI. destruct HI as (ms1 & Hm & Hat & Hk).
    destruct (nsc_progress _ _ _ _ _ _ _ _ NS n ms1 mo Hat Hh Hinv (proj1 HC)) as [(rsp & mo' & evs & Hst) | (code & mo'
      & Hex)].
    + destruct (cat_answer n k Q ms1 mo rsp mo' evs Hat Hk HC Hh Hinv Hst) as [HA' _].
      destruct (IH rsp Q _ mo' HA') as (full & Hf). exists (evs ++ full). right. exists rsp, mo', evs, full. auto.
    + exists [ExitEv code (m_fs mo')]. left. exists code, mo'. auto.
  - destruct (cat_choice a b Q ms mo HA) as [HA' | HA'].
    + destruct (IHa Q ms mo HA') as (full & Hf). exists full. left. exact Hf.
    + destruct (IHb Q ms mo HA') as (full & Hf). exists full. right. exact Hf.
Qed.

(** The run's traces are the tree's, for some branch at each choice. *)
Lemma cat_star_angel : forall {R} Q conf tr conf', star_cfg segs cfg conf tr conf' ->
  forall (c : ctree node R) ms mo, conf = mkCfg ms mo -> cat c Q ms mo ->
  exists full, angel nstep nexit c mo full Kend /\ is_prefix tr full.
Proof using NS. ltac2:(PinC.pin_clear [@NS]).
  intros R Q conf tr conf' Hstar.
  induction Hstar as [conf | c1 evs c2 tr c3 Hss Hstar IH]; intros c ms mo -> HA.
  - destruct (cat_angel_exists c Q ms mo HA) as (full & Hf). exists full. split; [exact Hf | apply is_prefix_nil].
  - destruct (cat_branch c Q ms mo HA) as (n & k & HB & HA').
    destruct (cat_sstep_inv n k Q ms mo evs (SNext c2) HA' Hss)
      as [(ms' & E & -> & _ & HA2) | [(rsp & mo' & Hat & E & Hst & HA2) | (code & mo' & Hat & E & Hex & -> & Hh')]];
      injection E as ->.
    + destruct (IH (CVis n k) ms' mo eq_refl HA2) as (full & Hf & Hp). exists full.
      split; [exact (branch_angel _ _ _ _ _ _ _ HB Hf) | exact Hp].
    + destruct (IH (k rsp) (nret ms rsp) mo' eq_refl HA2) as (full & Hf & Hp). exists (evs ++ full). split.
      * apply (branch_angel _ _ _ _ _ _ _ HB). right. exists rsp, mo', evs, full. auto.
      * apply is_prefix_app_l. exact Hp.
    + assert (HH : m_halted mo' <> None) by (rewrite Hh'; discriminate).
      destruct (star_cfg_halted_nil cfg segs ms mo' tr c3 HH Hstar) as [-> _].
      exists [ExitEv code (m_fs mo')]. split.
      * apply (branch_angel _ _ _ _ _ _ _ HB). left. exists code, mo'. auto.
      * cbn. split; [reflexivity | exact I].
Qed.
(** A trace that every branch has is a trace of the run. *)
Lemma cat_demon_star : forall {R} (c : ctree node R) Q ms mo full,
  demon nstep nexit c mo full Kend -> cat c Q ms mo -> exists conf', star_cfg segs cfg (mkCfg ms mo) full conf'.
Proof using NS. ltac2:(PinC.pin_clear [@NS]).
  intros R c. induction c as [r | n k IH | a IHa b IHb]; intros Q ms mo full Hf HA.
  - destruct HA as (_ & [] & _).
  - destruct HA as (HI & HC & Hh & Hinv). cbn in HI. destruct HI as (ms1 & Hm & Hat & Hk).
    pose proof (msteps_star_cfg cfg segs ms ms1 mo Hh (nsc_nolazy _ _ _ _ _ _ _ _ NS mo Hinv) Hm) as Hs0.
    destruct Hf as [(code & mo' & Hex & ->) | (rsp & mo' & evs & tr' & Hst & Hf & ->)].
    + destruct (nsc_exit _ _ _ _ _ _ _ _ NS n ms1 mo code mo' Hat Hh Hinv (proj1 HC) Hex) as (_ & Hss).
      exists (mkCfg ms1 mo'). change [ExitEv code (m_fs mo')] with ([] ++ [ExitEv code (m_fs mo')]).
      eapply star_cfg_trans; [exact Hs0 |]. apply star_cfg_one. exact Hss.
    + destruct (cat_answer n k Q ms1 mo rsp mo' evs Hat Hk HC Hh Hinv Hst) as [HA' Hss].
      destruct (IH rsp Q (nret ms1 rsp) mo' tr' Hf HA') as (conf' & Hs'). exists conf'.
      change (evs ++ tr') with ([] ++ (evs ++ tr')).
      eapply star_cfg_trans; [exact Hs0 |]. eapply star_cfg_step; [exact Hss | exact Hs'].
  - destruct Hf as [Hfa Hfb]. destruct (cat_choice a b Q ms mo HA) as [HA' | HA'].
    + exact (IHa Q ms mo full Hfa HA').
    + exact (IHb Q ms mo full Hfb HA').
Qed.

(** ** The run from the start *)

Theorem crun_angel : forall {R} (c : ctree node R) Q ms mo tr, cat c Q ms mo ->
  obs_trace_cfg segs cfg (mkCfg ms mo) tr -> exists full, angel nstep nexit c mo full Kend /\ is_prefix tr full.
Proof using NS. ltac2:(PinC.pin_clear [@NS]).
  intros R c Q ms mo tr HA (tr' & conf & Hstar & Hp).
  destruct (cat_star_angel Q (mkCfg ms mo) tr' conf Hstar c ms mo eq_refl HA) as (full & Hf & Hp').
  exists full. split; [exact Hf | eapply is_prefix_trans; eassumption].
Qed.

Theorem demon_crun : forall {R} (c : ctree node R) Q ms mo full tr, cat c Q ms mo ->
  demon nstep nexit c mo full Kend -> is_prefix tr full -> obs_trace_cfg segs cfg (mkCfg ms mo) tr.
Proof using NS. ltac2:(PinC.pin_clear [@NS]).
  intros R c Q ms mo full tr HA Hf Hp. destruct (cat_demon_star c Q ms mo full Hf HA) as (conf & Hs).
  exists full, conf. split; assumption.
Qed.

Definition crun_inv {R} Q (conf : config) : Prop :=
  (exists c : ctree node R, cat c Q (cfg_ms conf) (cfg_model conf)) \/ m_halted (cfg_model conf) <> None.

Lemma crun_inv_sstep : forall {R} Q conf evs X, crun_inv (R := R) Q conf -> sstep_cfg segs cfg conf evs X ->
  exists conf', X = SNext conf' /\ crun_inv (R := R) Q conf'.
Proof using NS. ltac2:(PinC.pin_clear [@NS]).
  intros R Q [ms mo] evs X [(c & HA) | Hh] Hss; cbn in *.
  - destruct (cat_branch c Q ms mo HA) as (n & k & _ & HA').
    destruct (cat_sstep_inv n k Q ms mo evs X HA' Hss)
      as [(ms' & -> & _ & _ & HA2) | [(rsp & mo' & _ & -> & _ & HA2) | (code & mo' & _ & -> & _ & _ & Hh')]].
    + eexists. split; [reflexivity |]. left. exists (CVis n k). exact HA2.
    + eexists. split; [reflexivity |]. left. exists (k rsp). exact HA2.
    + eexists. split; [reflexivity |]. right. cbn. rewrite Hh'. discriminate.
  - exfalso. apply Hh. exact (sstep_cfg_not_halted' cfg segs ms mo evs X Hss).
Qed.

Theorem crun_safe : forall {R} (c : ctree node R) Q ms mo, cat c Q ms mo -> ~ reaches_error_cfg segs cfg (mkCfg ms mo).
Proof using NS. ltac2:(PinC.pin_clear [@NS]).
  intros R c Q ms mo HA (tr & conf & evs & Hstar & Hss).
  assert (HG : crun_inv (R := R) Q conf).
  { assert (H0 : crun_inv (R := R) Q (mkCfg ms mo)) by (left; exists c; exact HA). revert H0. clear HA Hss.
    induction Hstar as [conf | c1 evs1 c2 tr c3 Hss Hstar IH]; intros H0; [exact H0 |].
    destruct (crun_inv_sstep Q c1 evs1 (SNext c2) H0 Hss) as (c2' & E & H1). injection E as ->. exact (IH H1). }
  destruct (crun_inv_sstep Q conf evs SError HG Hss) as (conf' & E & _). discriminate E.
Qed.

(** ** Halting *)

(** The exits of a node have their codes in [S]. *)
Definition exits_ok (S : list word) (n : node) (mo : Model) : Prop := forall code mo', nexit n mo code mo' -> In code S.

Theorem crun_must_exit : forall (S : list word) {R} (c : ctree node R) Q ms mo,
  call nstep (exits_ok S) (fun _ _ => True) c mo -> cat c Q ms mo -> must_exit_in_at_cfg cfg segs S (mkCfg ms mo).
Proof using NS. ltac2:(PinC.pin_clear [@NS]).
  intros S R c. induction c as [r | n k IH | a IHa b IHb]; intros Q ms mo HS HA.
  - destruct HA as (_ & [] & _).
  - pose proof HA as (HI & HC & Hh & Hinv). cbn in HI. destruct HI as (ms1 & Hm & Hat & Hk).
    assert (MAIN : forall msx, msteps segs msx ms1 -> must_exit_in_at_cfg cfg segs S (mkCfg msx mo)).
    { intros msx Hmx. induction Hmx as [msx | msx msa msb Hstep Hrest IHm].
      - assert (HAx : cat (CVis n k) Q msx mo).
        { split; [| split; [exact HC | split; assumption]]. cbn. exists msx. split; [apply msteps_refl | split;
          assumption]. }
        apply must_exit_in_at_cfg_running.
        + exact Hh.
        + destruct (nsc_progress _ _ _ _ _ _ _ _ NS n msx mo Hat Hh Hinv (proj1 HC))
            as [(rsp & mo' & evs & Hst) | (code & mo' & Hex)].
          * exists evs, (SNext (mkCfg (nret msx rsp) mo')).
            exact (proj2 (cat_answer n k Q msx mo rsp mo' evs Hat Hk HC Hh Hinv Hst)).
          * exists [ExitEv code (m_fs mo')], (SNext (mkCfg msx mo')).
            exact (proj2 (nsc_exit _ _ _ _ _ _ _ _ NS n msx mo code mo' Hat Hh Hinv (proj1 HC) Hex)).
        + intros evs Herr. destruct (cat_sstep_inv n k Q msx mo evs SError HAx Herr)
            as [(ms' & E & _) | [(rsp & mo' & _ & E & _) | (code & mo' & _ & E & _)]]; discriminate E.
        + intros evs c' Hss. destruct (cat_sstep_inv n k Q msx mo evs (SNext c') HAx Hss)
            as [(ms' & E & _ & Hms & _) | [(rsp & mo' & _ & E & Hst & HA') | (code & mo' & _ & E & Hex & Hevs & Hh')]].
          * exfalso. exact (nsc_pending _ _ _ _ _ _ _ _ NS n msx Hat (mstep_not_svc segs msx ms' Hms)).
          * injection E as ->. exact (IH rsp Q (nret msx rsp) mo' (proj2 HS _ _ _ Hst) HA').
          * injection E as ->. subst evs. apply (must_exit_in_at_cfg_halted cfg segs S (mkCfg msx mo') code).
            -- exact Hh'.
            -- exact (proj1 HS code mo' Hex).
            -- exact (sstep_cfg_exit_event_not_killed cfg segs (mkCfg msx mo) code (m_fs mo') (mkCfg msx mo') Hss Hh').
      - assert (HAx : cat (CVis n k) Q msx mo).
        { split; [| split; [exact HC | split; assumption]]. cbn. exists msb.
          split; [eapply msteps_cons; eassumption | split; assumption]. }
        apply must_exit_in_at_cfg_running.
        + exact Hh.
        + exists [], (SNext (mkCfg msa mo)).
          apply mstep_sstep_cfg; [exact Hh | exact (nsc_nolazy _ _ _ _ _ _ _ _ NS mo Hinv) | exact Hstep].
        + intros evs Herr. destruct (cat_sstep_inv n k Q msx mo evs SError HAx Herr)
            as [(ms' & E & _) | [(rsp & mo' & _ & E & _) | (code & mo' & _ & E & _)]]; discriminate E.
        + intros evs c' Hss. destruct (cat_sstep_inv n k Q msx mo evs (SNext c') HAx Hss)
            as [(ms' & E & _ & Hms & _) | [(rsp & mo' & Hat' & _) | (code & mo' & Hat' & _)]].
          * injection E as ->. rewrite (mstep_det segs msx ms' msa Hms Hstep). exact (IHm Hm Hat Hk).
          * exfalso. exact (nsc_pending _ _ _ _ _ _ _ _ NS n msx Hat' (mstep_not_svc segs msx msa Hstep)).
          * exfalso. exact (nsc_pending _ _ _ _ _ _ _ _ NS n msx Hat' (mstep_not_svc segs msx msa Hstep)). }
    exact (MAIN ms Hm).
  - destruct HS as [HSa HSb]. destruct (cat_choice a b Q ms mo HA) as [HA' | HA'].
    + exact (IHa Q ms mo HSa HA').
    + exact (IHb Q ms mo HSb HA').
Qed.
End CTreeRun.
