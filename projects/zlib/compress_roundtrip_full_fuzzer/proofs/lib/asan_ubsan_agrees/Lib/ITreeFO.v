(** * Lib.ITreeFO — the itree-of-syscall-nodes run lemmas over a spurious-failure configuration
      (earlier layout of the itree family: submissions 3, 4, 6, 15)

    [Lib.ITree] relates a node tree to the UNFILTERED step relation [Run.sstep] through [node_sound].
    Statements issued with memory set to "fails only if forced" speak about [Run.sstep_cfg cfg]; this
    file is the same development over that relation: [node_sound_cfg] is [node_sound] with every
    [sstep] read as [sstep_cfg segs cfg], and each run lemma below is its [Lib.ITree] twin, proof for
    proof, ending in [obs_trace_cfg], [reaches_error_cfg] and [reaches_unmodeled_cfg].  The tree side
    ([impl], [tsafe], [ttrace], [leaves_unreachable_m], [tree_at]) does not mention the step relation
    and is reused from [Lib.ITree] unchanged.  The halting twin of [Lib.MustExitTree] is
    [Lib.MustExitTreeFO].

    gzio (port-small,           ): [Lib.ITree]'s [Pick] constructor carried through: ttrace_exists_cfg gains
    its Pick case, the run lemmas strip leading Picks ([ITree.tree_at_unpick]), impl_sstep_inv_cfg takes a
    non-Pick head, and the model-to-machine direction (ttrace_star_cfg, impl_run_traces2_cfg) takes
    [no_pick]; impl_run_traces_sub_cfg is the machine-to-model half without it. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Lemma star_cfg_trans : forall segs cfg c1 t1 c2 t2 c3,
  star_cfg segs cfg c1 t1 c2 -> star_cfg segs cfg c2 t2 c3 -> star_cfg segs cfg c1 (t1 ++ t2) c3.
Proof.
  intros segs cfg c1 t1 c2 t2 c3 H1; revert t2 c3.
  induction H1 as [c | c1 evs c2 tr c3 Hss H IH]; intros t2 c4 H2; [exact H2 |].
  rewrite <- app_assoc. eapply star_cfg_step; [exact Hss | exact (IH _ _ H2)].
Qed.

Lemma star_cfg_one : forall segs cfg c evs c',
  sstep_cfg segs cfg c evs (SNext c') -> star_cfg segs cfg c evs c'.
Proof.
  intros segs cfg c evs c' H. rewrite <- (app_nil_r evs).
  eapply star_cfg_step; [exact H | apply star_cfg_refl].
Qed.

Section ITreeFO.

Variable cfg : SpuriousCfg.
Variable node : Type.
Variable segs : list Segment.
Variable at_node : node -> machine_state -> Prop.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable minv : Model -> Prop.
Variable nsafe : node -> Model -> Prop.

(** [ITree.node_sound] over the filtered relation, field for field. *)
Record node_sound_cfg : Prop := {
  nsc_lazy : forall mo, minv mo -> m_vm_lazy mo = [];
  nsc_pending : forall n ms, at_node n ms -> ms_svc_pending ms <> None;
  nsc_complete : forall n ms mo evs X, at_node n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
      sstep_cfg segs cfg (mkCfg ms mo) evs X ->
        (exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs)
     \/ (exists code mo', X = SNext (mkCfg ms mo') /\ nexit n mo code mo' /\ evs = [ExitEv code (Fs.fs_observe (m_fs mo'))]);
  nsc_sound : forall n ms mo rsp mo' evs, at_node n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
      nstep n mo rsp mo' evs ->
      m_halted mo' = None /\ minv mo'
      /\ sstep_cfg segs cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo'));
  nsc_exit : forall n ms mo code mo', at_node n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
      nexit n mo code mo' ->
      m_halted mo' = Some code
      /\ sstep_cfg segs cfg (mkCfg ms mo) [ExitEv code (Fs.fs_observe (m_fs mo'))] (SNext (mkCfg ms mo'));
  nsc_progress : forall n ms mo, at_node n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
      (exists rsp mo' evs, nstep n mo rsp mo' evs) \/ (exists code mo', nexit n mo code mo')
}.

Let TreeAt := fun {R} (t : itree node R) Q ms mo => tree_at segs at_node nstep minv nsafe t Q ms mo.

(* -------------------------------------------------------------------------
   Instruction steps: the filtered relation's instruction constructors are [sstep]'s
   ------------------------------------------------------------------------- *)

Lemma sstep_cfg_mstep_inv : forall ms mo ms' evs X,
  m_vm_lazy mo = [] ->
  mstep segs ms ms' ->
  sstep_cfg segs cfg (mkCfg ms mo) evs X ->
  evs = [] /\ X = SNext (mkCfg ms' mo).
Proof.
  intros ms mo ms' evs X Hlz Hm Hss.
  exact (sstep_mstep_inv segs ms mo ms' evs X Hlz Hm (sstep_cfg_sub segs cfg _ _ _ Hss)).
Qed.

Lemma sstep_cfg_not_halted' : forall ms mo evs X,
  sstep_cfg segs cfg (mkCfg ms mo) evs X -> m_halted mo = None.
Proof. intros ms mo evs X Hss. inversion Hss; subst; assumption. Qed.

Lemma star_cfg_halted_nil : forall ms mo tr c',
  m_halted mo <> None -> star_cfg segs cfg (mkCfg ms mo) tr c' -> tr = [] /\ c' = mkCfg ms mo.
Proof.
  intros ms mo tr c' Hh Hstar. inversion Hstar; subst.
  - split; reflexivity.
  - exfalso. apply Hh. eapply sstep_cfg_not_halted'; eassumption.
Qed.

Lemma mstep_sstep_cfg : forall ms ms' mo,
  m_halted mo = None -> m_vm_lazy mo = [] -> mstep segs ms ms' ->
  sstep_cfg segs cfg (mkCfg ms mo) [] (SNext (mkCfg ms' mo)).
Proof.
  intros ms ms' mo Hh Hlz [Hsvc Hstep]. apply sstep_cfg_instr; try assumption.
  rewrite (mi_account_step_no_lazy segs ms mo Hlz), Hstep. reflexivity.
Qed.

Lemma msteps_star_cfg : forall ms ms' mo,
  m_halted mo = None -> m_vm_lazy mo = [] -> msteps segs ms ms' ->
  star_cfg segs cfg (mkCfg ms mo) [] (mkCfg ms' mo).
Proof.
  intros ms ms' mo Hh Hlz Hm. induction Hm as [ms | ms ms1 ms2 H1 H2 IH].
  - apply star_cfg_refl.
  - change ([] : list event) with ([] ++ [] : list event).
    eapply star_cfg_step; [apply mstep_sstep_cfg; eassumption | exact IH].
Qed.

(* -------------------------------------------------------------------------
   The tree invariant along filtered steps
   ------------------------------------------------------------------------- *)

Lemma tree_at_step_cfg : node_sound_cfg -> forall {R} n (k : resp -> itree node R) Q ms1 mo rsp mo' evs,
  at_node n ms1 -> (forall rsp, impl segs at_node (k rsp) Q (nret ms1 rsp)) ->
  leaves_unreachable_m nstep (Vis n k) mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe (Vis n k) mo ->
  nstep n mo rsp mo' evs ->
  TreeAt (k rsp) Q (nret ms1 rsp) mo'
  /\ sstep_cfg segs cfg (mkCfg ms1 mo) evs (SNext (mkCfg (nret ms1 rsp) mo')).
Proof.
  intros NS R n k Q ms1 mo rsp mo' evs Hat Hk Hl Hh Hinv Hsf Hst.
  destruct (nsc_sound NS n ms1 mo rsp mo' evs Hat Hh Hinv (proj1 Hsf) Hst) as (Hh' & Hinv' & Hss).
  split; [| exact Hss]. split; [apply Hk |]. split; [eapply leaves_unreachable_m_step; eassumption |].
  split; [exact Hh' |]. split; [exact Hinv' |]. eapply tsafe_step; eassumption.
Qed.

Lemma impl_sstep_inv_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo evs X,
  head_not_pick t ->
  TreeAt t Q ms mo ->
  sstep_cfg segs cfg (mkCfg ms mo) evs X ->
     (exists ms', X = SNext (mkCfg ms' mo) /\ evs = [] /\ mstep segs ms ms' /\ TreeAt t Q ms' mo)
  \/ (exists n k rsp mo', t = Vis n k /\ at_node n ms /\ X = SNext (mkCfg (nret ms rsp) mo')
        /\ nstep n mo rsp mo' evs /\ TreeAt (k rsp) Q (nret ms rsp) mo')
  \/ (exists n k code mo', t = Vis n k /\ at_node n ms /\ X = SNext (mkCfg ms mo')
        /\ nexit n mo code mo' /\ evs = [ExitEv code (Fs.fs_observe (m_fs mo'))] /\ m_halted mo' = Some code).
Proof.
  intros NS R t Q ms mo evs X Hhp HT Hss. destruct HT as (Ht & Hl & Hh & Hinv & Hsf).
  destruct (impl_inv _ _ _ _ t Q ms mo Hhp Ht Hl) as (n & k & ms1 & -> & Hm & Hat & Hk).
  inversion Hm; subst.
  - destruct (nsc_complete NS n ms1 mo evs X Hat Hh Hinv (proj1 Hsf) Hss)
      as [(rsp & mo' & HX & Hst) | (code & mo' & HX & Hex & Hevs)].
    + right; left. destruct (tree_at_step_cfg NS n k Q ms1 mo rsp mo' evs Hat Hk Hl Hh Hinv Hsf Hst) as [HT' _].
      exists n, k, rsp, mo'. split; [reflexivity |]. split; [exact Hat |]. split; [exact HX |].
      split; [exact Hst | exact HT'].
    + right; right. destruct (nsc_exit NS n ms1 mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as (Hh' & _).
      exists n, k, code, mo'. repeat split; auto.
  - left. match goal with H1 : mstep segs ms ?x, H2 : msteps segs ?x ms1 |- _ =>
      destruct (sstep_cfg_mstep_inv ms mo x evs X (nsc_lazy NS mo Hinv) H1 Hss) as (-> & ->);
      exists x; split; [reflexivity |]; split; [reflexivity |]; split; [exact H1 |];
      split; [cbn; exists ms1; split; [exact H2 |]; split; [exact Hat | exact Hk] |];
      split; [exact Hl |]; split; [exact Hh |]; split; [exact Hinv | exact Hsf] end.
Qed.

(* -------------------------------------------------------------------------
   Traces, errors and uncovered points of the filtered run (Lib.ITree's run lemmas)
   ------------------------------------------------------------------------- *)

Lemma ttrace_exists_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo,
  TreeAt t Q ms mo -> exists full, ttrace nstep nexit t mo full.
Proof.
  intros NS R t. induction t as [r | n k IH | k IH]; intros Q ms mo HT.
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret node nstep r mo Hl).
  - destruct HT as (Ht & Hl & Hh & Hinv & Hsf).
    cbn in Ht. destruct Ht as (ms1 & Hm & Hat & Hk).
    destruct (nsc_progress NS n ms1 mo Hat Hh Hinv (proj1 Hsf))
      as [(rsp & mo' & evs & Hst) | (code & mo' & Hex)].
    + destruct (tree_at_step_cfg NS n k Q ms1 mo rsp mo' evs Hat Hk Hl Hh Hinv Hsf Hst) as [HT' _].
      destruct (IH rsp Q (nret ms1 rsp) mo' HT') as (full' & Hfull').
      exists (evs ++ full'). cbn. right. exists rsp, mo', evs, full'. repeat split; assumption.
    + exists [ExitEv code (Fs.fs_observe (m_fs mo'))]. cbn. left. exists code, mo'. split; [assumption | reflexivity].
  - destruct (tree_at_pick node segs at_node nstep minv nsafe k Q ms mo HT) as [bs HT'].
    destruct (IH bs Q ms mo HT') as (full & Hf). exists full. exists bs. exact Hf.
Qed.

Definition run_inv_cfg {R} Q (c : config) : Prop :=
  (exists t : itree node R, TreeAt t Q (cfg_ms c) (cfg_model c))
  \/ m_halted (cfg_model c) <> None.

Lemma run_inv_sstep_cfg : node_sound_cfg -> forall {R} Q c evs X,
  run_inv_cfg (R:=R) Q c -> sstep_cfg segs cfg c evs X ->
  exists c', X = SNext c' /\ run_inv_cfg (R:=R) Q c'.
Proof.
  intros NS R Q [ms mo] evs X Hg Hss. destruct Hg as [(t0 & HT0) | Hh]; cbn in *.
  - destruct (tree_at_unpick node segs at_node nstep nexit minv nsafe t0 Q ms mo HT0) as (t & HT & Hhp & _).
    destruct (impl_sstep_inv_cfg NS t Q ms mo evs X Hhp HT Hss)
      as [(ms' & -> & _ & _ & HT') | [(n & k & rsp & mo' & _ & _ & -> & _ & HT')
         | (n & k & code & mo' & _ & _ & -> & _ & _ & Hh')]].
    + eexists; split; [reflexivity |]. left. exists t. exact HT'.
    + eexists; split; [reflexivity |]. left. exists (k rsp). exact HT'.
    + eexists; split; [reflexivity |]. right. cbn. congruence.
  - exfalso. apply Hh. eapply sstep_cfg_not_halted'; eassumption.
Qed.

Lemma run_inv_star_cfg : node_sound_cfg -> forall {R} Q c tr c',
  star_cfg segs cfg c tr c' -> run_inv_cfg (R:=R) Q c -> run_inv_cfg (R:=R) Q c'.
Proof.
  intros NS R Q c tr c' Hstar. induction Hstar as [c | c1 evs c2 tr c3 Hss Hstar IH]; intros Hg; [exact Hg |].
  destruct (run_inv_sstep_cfg NS Q c1 evs (SNext c2) Hg Hss) as (c2' & E & Hg'). inversion E; subst. auto.
Qed.

Lemma star_ttrace_prefix_cfg : node_sound_cfg -> forall {R} Q c tr c',
  star_cfg segs cfg c tr c' ->
  forall (t : itree node R) ms mo, c = mkCfg ms mo -> TreeAt t Q ms mo ->
  exists full, ttrace nstep nexit t mo full /\ is_prefix tr full.
Proof.
  intros NS R Q c tr c' Hstar.
  induction Hstar as [c | c1 evs c2 tr c3 Hss Hstar IH]; intros t0 ms mo -> HT0.
  - destruct (ttrace_exists_cfg NS t0 Q ms mo HT0) as (full & Hf).
    exists full. split; [exact Hf | apply is_prefix_nil].
  - destruct (tree_at_unpick node segs at_node nstep nexit minv nsafe t0 Q ms mo HT0) as (t & HT & Hhp & Hinc).
    assert (Hgoal : exists full, ttrace nstep nexit t mo full /\ is_prefix (evs ++ tr) full).
    { destruct (impl_sstep_inv_cfg NS t Q ms mo evs (SNext c2) Hhp HT Hss)
        as [(ms' & E & -> & _ & HT') | [(n & k & rsp & mo' & -> & Hat & E & Hst & HT')
           | (n & k & code & mo' & -> & Hat & E & Hex & -> & Hh')]]; inversion E; subst.
      + exact (IH t ms' mo eq_refl HT').
      + destruct (IH (k rsp) (nret ms rsp) mo' eq_refl HT') as (full' & Hf' & Hp').
        exists (evs ++ full'). split.
        * cbn. right. exists rsp, mo', evs, full'. repeat split; assumption.
        * apply is_prefix_app_l. exact Hp'.
      + destruct (star_cfg_halted_nil ms mo' tr c3) as [-> _]; [congruence | exact Hstar |].
        exists [ExitEv code (Fs.fs_observe (m_fs mo'))]. split.
        * cbn. left. exists code, mo'. split; [assumption | reflexivity].
        * cbn. split; [reflexivity | exact I]. }
    destruct Hgoal as (full & Hf & Hp). exists full. split; [exact (Hinc _ Hf) | exact Hp].
Qed.

Lemma ttrace_star_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo full,
  no_pick t -> ttrace nstep nexit t mo full -> TreeAt t Q ms mo ->
  exists c', star_cfg segs cfg (mkCfg ms mo) full c'.
Proof.
  intros NS R t. induction t as [r | n k IH | k IH]; intros Q ms mo full Hnp Hf HT.
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret node nstep r mo Hl).
  - destruct HT as (Ht & Hl & Hh & Hinv & Hsf).
    cbn in Ht. destruct Ht as (ms1 & Hm & Hat & Hk).
    pose proof (msteps_star_cfg ms ms1 mo Hh (nsc_lazy NS mo Hinv) Hm) as Hs0.
    cbn in Hf. destruct Hf as [(code & mo' & Hex & ->) | (rsp & mo' & evs & tr' & Hst & Hf' & ->)].
    + destruct (nsc_exit NS n ms1 mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as (_ & Hss).
      exists (mkCfg ms1 mo'). change [ExitEv code (Fs.fs_observe (m_fs mo'))] with ([] ++ [ExitEv code (Fs.fs_observe (m_fs mo'))]).
      eapply star_cfg_trans; [exact Hs0 |]. apply star_cfg_one. exact Hss.
    + destruct (tree_at_step_cfg NS n k Q ms1 mo rsp mo' evs Hat Hk Hl Hh Hinv Hsf Hst) as [HT' Hss].
      destruct (IH rsp Q (nret ms1 rsp) mo' tr' (Hnp rsp) Hf' HT') as (c' & Hs').
      exists c'. change (evs ++ tr') with ([] ++ (evs ++ tr')).
      eapply star_cfg_trans; [exact Hs0 |]. eapply star_cfg_step; [exact Hss | exact Hs'].
  - destruct Hnp.
Qed.

Theorem impl_run_traces2_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo,
  no_pick t ->
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  forall tr, obs_trace_cfg segs cfg (mkCfg ms mo) tr <->
             exists full, ttrace nstep nexit t mo full /\ is_prefix tr full.
Proof.
  intros NS R t Q ms mo Hnp Ht Hl Hh Hinv Hsf tr.
  assert (HT : TreeAt t Q ms mo) by (repeat split; assumption). split.
  - intros (tr' & c & Hstar & Hp).
    destruct (star_ttrace_prefix_cfg NS Q (mkCfg ms mo) tr' c Hstar t ms mo eq_refl HT) as (full & Hf & Hp').
    exists full. split; [exact Hf | eapply is_prefix_trans; eassumption].
  - intros (full & Hf & Hp).
    destruct (ttrace_star_cfg NS t Q ms mo full Hnp Hf HT) as (c' & Hs).
    exists full, c'. split; assumption.
Qed.

(** The machine-to-model half, which needs no [no_pick]. *)
Theorem impl_run_traces_sub_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo,
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  forall tr, obs_trace_cfg segs cfg (mkCfg ms mo) tr ->
             exists full, ttrace nstep nexit t mo full /\ is_prefix tr full.
Proof.
  intros NS R t Q ms mo Ht Hl Hh Hinv Hsf tr (tr' & c & Hstar & Hp).
  assert (HT : TreeAt t Q ms mo) by (repeat split; assumption).
  destruct (star_ttrace_prefix_cfg NS Q (mkCfg ms mo) tr' c Hstar t ms mo eq_refl HT) as (full & Hf & Hp').
  exists full. split; [exact Hf | eapply is_prefix_trans; eassumption].
Qed.

Theorem impl_run_safe2_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo,
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  ~ reaches_error_cfg segs cfg (mkCfg ms mo).
Proof.
  intros NS R t Q ms mo Ht Hl Hh Hinv Hsf (tr & c & evs & Hstar & Hss).
  assert (Hg : run_inv_cfg (R:=R) Q c).
  { eapply run_inv_star_cfg; [exact NS | exact Hstar |]. left. exists t. cbn. repeat split; assumption. }
  destruct (run_inv_sstep_cfg NS Q c evs SError Hg Hss) as (c' & E & _). discriminate E.
Qed.

Theorem impl_run_modeled2_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo,
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  ~ reaches_unmodeled_cfg segs cfg (mkCfg ms mo).
Proof.
  intros NS R t Q ms mo Ht Hl Hh Hinv Hsf Hun.
  apply (impl_run_safe2_cfg NS t Q ms mo Ht Hl Hh Hinv Hsf).
  exact (reaches_unmodeled_cfg_reaches_error_cfg segs cfg _ Hun).
Qed.

End ITreeFO.
