(* SPDX-License-Identifier: MIT *)
(* 2 modules, each named after the file that it was; other files name them ITreeFOAndRegsEquivFO.<module>: ITreeFO,
   RegsEquivFO. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run EquivalenceDefinition.MustExit
  Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More ITree RegsEquivAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module ITreeFO.
(** * ITreeFO — the itree-of-syscall-nodes run lemmas over a spurious-failure configuration

    [Lib.ITree] relates a node tree to the UNFILTERED step relation [Run.sstep] through [node_sound].
    Statements issued with memory set to "fails only if forced" speak about [Run.sstep_cfg cfg]; this
    module is the same development over that relation: [node_sound_cfg] is [node_sound] with every
    [sstep] read as [sstep_cfg segs cfg], and each run lemma below is its [Lib.ITree] twin, ending in
    [obs_trace_cfg], [reaches_error_cfg] and [reaches_unmodeled_cfg]. The two theorems at the end that
    conclude [MustExit.must_exit_in_at_cfg] have no twin there.
    The tree side ([impl], [tsafe], [ttrace], [leaves_unreachable_m], [tree_at]) does not mention the
    step relation and is reused from [Lib.ITree] unchanged.

    [sstep_cfg_exit_event_not_killed] is proved from [Run.sstep_next_halts_by_exit]. *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.EquivalenceDefinition.MustExit.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MemAnd3More.Exec
  ITree.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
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

(** What a node relation has to give over the filtered relation, field for field. *)
Record node_sound_cfg : Prop := {
  nsc_nolazy : forall mo, minv mo -> m_vm_lazy mo = [];
  nsc_pending : forall n ms, at_node n ms -> ms_svc_pending ms <> None;
  nsc_complete : forall n ms mo evs X, at_node n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
      sstep_cfg segs cfg (mkCfg ms mo) evs X ->
        (exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs)
     \/ (exists code mo', X = SNext (mkCfg ms mo') /\ nexit n mo code mo' /\ evs = [ExitEv code (m_fs mo')]);
  nsc_sound : forall n ms mo rsp mo' evs, at_node n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
      nstep n mo rsp mo' evs ->
      m_halted mo' = None /\ minv mo'
      /\ sstep_cfg segs cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo'));
  nsc_exit : forall n ms mo code mo', at_node n ms -> m_halted mo = None -> minv mo -> nsafe n mo ->
      nexit n mo code mo' ->
      m_halted mo' = Some code
      /\ sstep_cfg segs cfg (mkCfg ms mo) [ExitEv code (m_fs mo')] (SNext (mkCfg ms mo'));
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
Proof using cfg segs. ltac2:(PinC.pin_clear [@cfg; @segs]).
  intros ms mo ms' evs X Hlz Hm Hss.
  exact (sstep_mstep_inv segs ms mo ms' evs X Hlz Hm (sstep_cfg_sub segs cfg _ _ _ Hss)).
Qed.

Lemma sstep_cfg_not_halted' : forall ms mo evs X,
  sstep_cfg segs cfg (mkCfg ms mo) evs X -> m_halted mo = None.
Proof using cfg segs. ltac2:(PinC.pin_clear [@cfg; @segs]). intros ms mo evs X Hss. inversion Hss; subst; assumption.
  Qed.

Lemma star_cfg_halted_nil : forall ms mo tr c',
  m_halted mo <> None -> star_cfg segs cfg (mkCfg ms mo) tr c' -> tr = [] /\ c' = mkCfg ms mo.
Proof using cfg segs. ltac2:(PinC.pin_clear [@cfg; @segs]).
  intros ms mo tr c' Hh Hstar. inversion Hstar; subst.
  - split; reflexivity.
  - exfalso. apply Hh. eapply sstep_cfg_not_halted'; eassumption.
Qed.

Lemma mstep_sstep_cfg : forall ms ms' mo,
  m_halted mo = None -> m_vm_lazy mo = [] -> mstep segs ms ms' ->
  sstep_cfg segs cfg (mkCfg ms mo) [] (SNext (mkCfg ms' mo)).
Proof using cfg segs. ltac2:(PinC.pin_clear [@cfg; @segs]).
  intros ms ms' mo Hh Hlz Hm. apply sstep_cfg_instr; [exact Hh | exact (proj1 Hm) |].
  apply mi_account_step_mstep; assumption.
Qed.

Lemma msteps_star_cfg : forall ms ms' mo,
  m_halted mo = None -> m_vm_lazy mo = [] -> msteps segs ms ms' ->
  star_cfg segs cfg (mkCfg ms mo) [] (mkCfg ms' mo).
Proof using cfg segs. ltac2:(PinC.pin_clear [@cfg; @segs]).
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
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe]).
  intros NS R n k Q ms1 mo rsp mo' evs Hat Hk Hl Hh Hinv Hsf Hst.
  destruct (nsc_sound NS n ms1 mo rsp mo' evs Hat Hh Hinv (proj1 Hsf) Hst) as (Hh' & Hinv' & Hss).
  split; [| exact Hss]. split; [apply Hk |]. split; [eapply leaves_unreachable_m_step; eassumption |].
  split; [exact Hh' |]. split; [exact Hinv' |]. eapply tsafe_step; eassumption.
Qed.

Lemma impl_sstep_inv_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo evs X,
  TreeAt t Q ms mo ->
  sstep_cfg segs cfg (mkCfg ms mo) evs X ->
     (exists ms', X = SNext (mkCfg ms' mo) /\ evs = [] /\ mstep segs ms ms' /\ TreeAt t Q ms' mo)
  \/ (exists n k rsp mo', t = Vis n k /\ at_node n ms /\ X = SNext (mkCfg (nret ms rsp) mo')
        /\ nstep n mo rsp mo' evs /\ TreeAt (k rsp) Q (nret ms rsp) mo')
  \/ (exists n k code mo', t = Vis n k /\ at_node n ms /\ X = SNext (mkCfg ms mo')
        /\ nexit n mo code mo' /\ evs = [ExitEv code (m_fs mo')] /\ m_halted mo' = Some code).
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe]).
  intros NS R t Q ms mo evs X HT Hss. destruct HT as (Ht & Hl & Hh & Hinv & Hsf).
  destruct (impl_inv _ _ _ _ t Q ms mo Ht Hl) as (n & k & ms1 & -> & Hm & Hat & Hk).
  inversion Hm; subst.
  - destruct (nsc_complete NS n ms1 mo evs X Hat Hh Hinv (proj1 Hsf) Hss)
      as [(rsp & mo' & HX & Hst) | (code & mo' & HX & Hex & Hevs)].
    + right; left. destruct (tree_at_step_cfg NS n k Q ms1 mo rsp mo' evs Hat Hk Hl Hh Hinv Hsf Hst) as [HT' _].
      exists n, k, rsp, mo'. split; [reflexivity |]. split; [exact Hat |]. split; [exact HX |].
      split; [exact Hst | exact HT'].
    + right; right. destruct (nsc_exit NS n ms1 mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as (Hh' & _).
      exists n, k, code, mo'. repeat split; auto.
  - left. match goal with H1 : mstep segs ms ?x, H2 : msteps segs ?x ms1 |- _ =>
      destruct (sstep_cfg_mstep_inv ms mo x evs X (nsc_nolazy NS mo Hinv) H1 Hss) as (-> & ->);
      exists x; split; [reflexivity |]; split; [reflexivity |]; split; [exact H1 |];
      split; [cbn; exists ms1; split; [exact H2 |]; split; [exact Hat | exact Hk] |];
      split; [exact Hl |]; split; [exact Hh |]; split; [exact Hinv | exact Hsf] end.
Qed.

(* -------------------------------------------------------------------------
   Traces, errors and uncovered points of the filtered run (the run lemmas of
   Lib/ITree.v)
   ------------------------------------------------------------------------- *)

Lemma ttrace_exists_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo,
  TreeAt t Q ms mo -> exists full, ttrace nstep nexit t mo full.
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe]).
  intros NS R t. induction t as [r | n k IH]; intros Q ms mo HT.
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret node nstep r mo Hl).
  - destruct HT as (Ht & Hl & Hh & Hinv & Hsf).
    cbn in Ht. destruct Ht as (ms1 & Hm & Hat & Hk).
    destruct (nsc_progress NS n ms1 mo Hat Hh Hinv (proj1 Hsf))
      as [(rsp & mo' & evs & Hst) | (code & mo' & Hex)].
    + destruct (tree_at_step_cfg NS n k Q ms1 mo rsp mo' evs Hat Hk Hl Hh Hinv Hsf Hst) as [HT' _].
      destruct (IH rsp Q (nret ms1 rsp) mo' HT') as (full' & Hfull').
      exists (evs ++ full'). cbn. right. exists rsp, mo', evs, full'. repeat split; assumption.
    + exists [ExitEv code (m_fs mo')]. cbn. left. exists code, mo'. split; [assumption | reflexivity].
Qed.

Definition run_inv_cfg {R} Q (c : config) : Prop :=
  (exists t : itree node R, TreeAt t Q (cfg_ms c) (cfg_model c))
  \/ m_halted (cfg_model c) <> None.

Lemma run_inv_sstep_cfg : node_sound_cfg -> forall {R} Q c evs X,
  run_inv_cfg (R:=R) Q c -> sstep_cfg segs cfg c evs X ->
  exists c', X = SNext c' /\ run_inv_cfg (R:=R) Q c'.
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe]).
  intros NS R Q [ms mo] evs X Hg Hss. destruct Hg as [(t & HT) | Hh]; cbn in *.
  - destruct (impl_sstep_inv_cfg NS t Q ms mo evs X HT Hss)
      as [(ms' & -> & _ & _ & HT') | [(n & k & rsp & mo' & _ & _ & -> & _ & HT')
         | (n & k & code & mo' & _ & _ & -> & _ & _ & Hh')]].
    + eexists; split; [reflexivity |]. left. exists t. exact HT'.
    + eexists; split; [reflexivity |]. left. exists (k rsp). exact HT'.
    + eexists; split; [reflexivity |]. right. cbn. congruence.
  - exfalso. apply Hh. eapply sstep_cfg_not_halted'; eassumption.
Qed.

Lemma run_inv_star_cfg : node_sound_cfg -> forall {R} Q c tr c',
  star_cfg segs cfg c tr c' -> run_inv_cfg (R:=R) Q c -> run_inv_cfg (R:=R) Q c'.
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe]).
  intros NS R Q c tr c' Hstar. induction Hstar as [c | c1 evs c2 tr c3 Hss Hstar IH]; intros Hg; [exact Hg |].
  destruct (run_inv_sstep_cfg NS Q c1 evs (SNext c2) Hg Hss) as (c2' & E & Hg'). inversion E; subst. auto.
Qed.

Lemma star_ttrace_prefix_cfg : node_sound_cfg -> forall {R} Q c tr c',
  star_cfg segs cfg c tr c' ->
  forall (t : itree node R) ms mo, c = mkCfg ms mo -> TreeAt t Q ms mo ->
  exists full, ttrace nstep nexit t mo full /\ is_prefix tr full.
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe]).
  intros NS R Q c tr c' Hstar.
  induction Hstar as [c | c1 evs c2 tr c3 Hss Hstar IH]; intros t ms mo -> HT.
  - destruct (ttrace_exists_cfg NS t Q ms mo HT) as (full & Hf).
    exists full. split; [exact Hf | apply is_prefix_nil].
  - destruct (impl_sstep_inv_cfg NS t Q ms mo evs (SNext c2) HT Hss)
      as [(ms' & E & -> & _ & HT') | [(n & k & rsp & mo' & -> & Hat & E & Hst & HT')
         | (n & k & code & mo' & -> & Hat & E & Hex & -> & Hh')]]; inversion E; subst.
    + exact (IH t ms' mo eq_refl HT').
    + destruct (IH (k rsp) (nret ms rsp) mo' eq_refl HT') as (full' & Hf' & Hp').
      exists (evs ++ full'). split.
      * cbn. right. exists rsp, mo', evs, full'. repeat split; assumption.
      * apply is_prefix_app_l. exact Hp'.
    + destruct (star_cfg_halted_nil ms mo' tr c3) as [-> _]; [congruence | exact Hstar |].
      exists [ExitEv code (m_fs mo')]. split.
      * cbn. left. exists code, mo'. split; [assumption | reflexivity].
      * cbn. split; [reflexivity | exact I].
Qed.

Lemma ttrace_star_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo full,
  ttrace nstep nexit t mo full -> TreeAt t Q ms mo ->
  exists c', star_cfg segs cfg (mkCfg ms mo) full c'.
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe]).
  intros NS R t. induction t as [r | n k IH]; intros Q ms mo full Hf HT.
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret node nstep r mo Hl).
  - destruct HT as (Ht & Hl & Hh & Hinv & Hsf).
    cbn in Ht. destruct Ht as (ms1 & Hm & Hat & Hk).
    pose proof (msteps_star_cfg ms ms1 mo Hh (nsc_nolazy NS mo Hinv) Hm) as Hs0.
    cbn in Hf. destruct Hf as [(code & mo' & Hex & ->) | (rsp & mo' & evs & tr' & Hst & Hf' & ->)].
    + destruct (nsc_exit NS n ms1 mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as (_ & Hss).
      exists (mkCfg ms1 mo'). change [ExitEv code (m_fs mo')] with ([] ++ [ExitEv code (m_fs mo')]).
      eapply star_cfg_trans; [exact Hs0 |]. apply star_cfg_one. exact Hss.
    + destruct (tree_at_step_cfg NS n k Q ms1 mo rsp mo' evs Hat Hk Hl Hh Hinv Hsf Hst) as [HT' Hss].
      destruct (IH rsp Q (nret ms1 rsp) mo' tr' Hf' HT') as (c' & Hs').
      exists c'. change (evs ++ tr') with ([] ++ (evs ++ tr')).
      eapply star_cfg_trans; [exact Hs0 |]. eapply star_cfg_step; [exact Hss | exact Hs'].
Qed.

Theorem impl_run_traces2_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo,
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  forall tr, obs_trace_cfg segs cfg (mkCfg ms mo) tr <->
             exists full, ttrace nstep nexit t mo full /\ is_prefix tr full.
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe; @TreeAt]).
  intros NS R t Q ms mo Ht Hl Hh Hinv Hsf tr.
  assert (HT : TreeAt t Q ms mo) by (repeat split; assumption). split.
  - intros (tr' & c & Hstar & Hp).
    destruct (star_ttrace_prefix_cfg NS Q (mkCfg ms mo) tr' c Hstar t ms mo eq_refl HT) as (full & Hf & Hp').
    exists full. split; [exact Hf | eapply is_prefix_trans; eassumption].
  - intros (full & Hf & Hp).
    destruct (ttrace_star_cfg NS t Q ms mo full Hf HT) as (c' & Hs).
    exists full, c'. split; assumption.
Qed.

Theorem impl_run_safe2_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo,
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  ~ reaches_error_cfg segs cfg (mkCfg ms mo).
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe]).
  intros NS R t Q ms mo Ht Hl Hh Hinv Hsf (tr & c & evs & Hstar & Hss).
  assert (Hg : run_inv_cfg (R:=R) Q c).
  { eapply run_inv_star_cfg; [exact NS | exact Hstar |]. left. exists t. cbn. repeat split; assumption. }
  destruct (run_inv_sstep_cfg NS Q c evs SError Hg Hss) as (c' & E & _). discriminate E.
Qed.

Theorem impl_run_modeled2_cfg : node_sound_cfg -> forall {R} (t : itree node R) Q ms mo,
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  ~ reaches_unmodeled_cfg segs cfg (mkCfg ms mo).
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe]).
  intros NS R t Q ms mo Ht Hl Hh Hinv Hsf Hun.
  apply (impl_run_safe2_cfg NS t Q ms mo Ht Hl Hh Hinv Hsf).
  exact (reaches_unmodeled_cfg_reaches_error_cfg segs cfg _ Hun).
Qed.

(* -------------------------------------------------------------------------
   Halting, over the filtered relation
   ------------------------------------------------------------------------- *)

Lemma sstep_cfg_exit_event_not_killed : forall c code fs c',
  sstep_cfg segs cfg c [ExitEv code fs] (SNext c') ->
  m_halted (cfg_model c') = Some code ->
  m_killed (cfg_model c') = None.
Proof using cfg segs. ltac2:(PinC.pin_clear [@cfg; @segs]).
  intros c code fs c' Hss Hh.
  destruct (sstep_next_halts_by_exit segs c [ExitEv code fs] c' (sstep_cfg_sub segs cfg _ _ _ Hss))
    as [Hnone | [(evs0 & code' & Hevs & Hh' & Hk) | (evs0 & sig & Hevs & Hk)]].
  - congruence.
  - exact Hk.
  - exfalso. destruct evs0 as [|e evs0]; cbn in Hevs.
    + discriminate Hevs.
    + injection Hevs as He Htl. destruct evs0; discriminate Htl.
Qed.

Theorem tree_at_must_exit_cfg : node_sound_cfg -> forall (S : list word) {R} (t : itree node R) Q ms mo,
  (forall n mo1 code mo2, nexit n mo1 code mo2 -> In code S) ->
  TreeAt t Q ms mo ->
  must_exit_in_at_cfg cfg segs S (mkCfg ms mo).
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe; @TreeAt]).
  intros NS S R t. induction t as [r | n k IH]; intros Q ms mo HS HT.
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
        + destruct (nsc_progress NS n msx mo Hat Hh Hinv (proj1 Hsf))
            as [(rsp & mo' & evs & Hst) | (code & mo' & Hex)].
          * destruct (nsc_sound NS n msx mo rsp mo' evs Hat Hh Hinv (proj1 Hsf) Hst) as (_ & _ & Hss).
            exists evs, (SNext (mkCfg (nret msx rsp) mo')). exact Hss.
          * destruct (nsc_exit NS n msx mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as (_ & Hss).
            exists [ExitEv code (m_fs mo')], (SNext (mkCfg msx mo')). exact Hss.
        + intros evs Herr.
          destruct (impl_sstep_inv_cfg NS (Vis n k) Q msx mo evs SError HTx Herr)
            as [(ms' & E & _) | [(n' & k' & rsp & mo' & _ & _ & E & _) | (n' & k' & code & mo' & _ & _ & E & _)]];
            discriminate E.
        + intros evs c' Hss.
          destruct (impl_sstep_inv_cfg NS (Vis n k) Q msx mo evs (SNext c') HTx Hss)
            as [(ms' & E & _ & Hms & _) | [(n' & k' & rsp & mo' & Et & _ & E & Hst & HT')
               | (n' & k' & code & mo' & Et & _ & E & Hex & Hevs & Hh')]].
          * exfalso. pose proof (mstep_not_svc segs msx ms' Hms) as Hn.
            exact (nsc_pending NS n msx Hat Hn).
          * injection Et as En Ek. subst n' k'. injection E as ->.
            apply (IH rsp Q (nret msx rsp) mo' HS HT').
          * injection Et as En Ek. subst n' k'. injection E as ->. subst evs.
            apply (must_exit_in_at_cfg_halted cfg segs S (mkCfg msx mo') code).
            -- exact Hh'.
            -- exact (HS n mo code mo' Hex).
            -- exact (sstep_cfg_exit_event_not_killed (mkCfg msx mo) code (m_fs mo') (mkCfg msx mo') Hss Hh').
      - assert (HTx : TreeAt (Vis n k) Q msx mo).
        { split; [| split; [exact Hl | split; [exact Hh | split; [exact Hinv | exact Hsf]]]].
          cbn. exists msb. split; [eapply msteps_cons; eassumption |]. split; [exact Hat | exact Hk]. }
        apply must_exit_in_at_cfg_running.
        + exact Hh.
        + exists [], (SNext (mkCfg msa mo)).
          apply mstep_sstep_cfg; [exact Hh | exact (nsc_nolazy NS mo Hinv) | exact Hstep].
        + intros evs Herr.
          destruct (impl_sstep_inv_cfg NS (Vis n k) Q msx mo evs SError HTx Herr)
            as [(ms' & E & _) | [(n' & k' & rsp & mo' & _ & _ & E & _) | (n' & k' & code & mo' & _ & _ & E & _)]];
            discriminate E.
        + intros evs c' Hss.
          destruct (impl_sstep_inv_cfg NS (Vis n k) Q msx mo evs (SNext c') HTx Hss)
            as [(ms' & E & _ & Hms & _) | [(n' & k' & rsp & mo' & Et & Hat' & _) | (n' & k' & code & mo' & Et & Hat' & _)]].
          * injection E as ->. rewrite (mstep_det segs msx ms' msa Hms Hstep). exact (IHm Hm Hat Hk).
          * exfalso. exact (nsc_pending NS n' msx Hat' (mstep_not_svc segs msx msa Hstep)).
          * exfalso. exact (nsc_pending NS n' msx Hat' (mstep_not_svc segs msx msa Hstep)). }
    exact (MAIN ms Hm).
Qed.

Theorem impl_run_must_exit2_cfg : node_sound_cfg ->
  forall (S : list word) {R} (t : itree node R) Q ms mo,
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  (forall n mo1 code mo2, nexit n mo1 code mo2 -> In code S) ->
  must_exit_in_at_cfg cfg segs S (mkCfg ms mo).
Proof using cfg node segs at_node nstep nexit minv nsafe. ltac2:(PinC.pin_clear [@cfg; @node; @segs; @at_node; @nstep;
  @nexit; @minv; @nsafe]).
  intros NS S R t Q ms mo Ht Hl Hh Hinv Hsf HS.
  apply (tree_at_must_exit_cfg NS S t Q ms mo HS).
  split; [exact Ht | split; [exact Hl | split; [exact Hh | split; [exact Hinv | exact Hsf]]]].
Qed.

End ITreeFO.
End ITreeFO.

Module RegsEquivFO.
(** * RegsEquivFO — register-map equivalence over the filtered step relation

    [Lib.RegsEquivAnd2More.RegsEquiv] shows that two machine states with extensionally equal register maps take the same
    [Run.sstep] steps.  The filtered relation [Run.sstep_cfg cfg] adds one premise to the syscall
    steps, the outcome not being a spurious refusal of [sys_input segs ms x8]; [RegsEquiv.sys_input_eqv]
    says that input is the same for equivalent states, so the same transfer holds, here for every
    configuration.  Ends in [must_exit_in_at_cfg_init_ms], which moves a halting fact from the register
    map of [init_ms] to the launch's own, and the behaviour transfer [init_behaviour_eqv_cfg]. *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.EquivalenceDefinition.MustExit.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState RegsEquivAnd2More.RegsEquiv.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section WithSegs.
Variable segs : list Segment.
Variable cfg : SpuriousCfg.

Lemma sstep_eqv_fo : forall ms ms' mo evs X, ms_eqv ms ms' ->
  sstep_cfg segs cfg (mkCfg ms mo) evs X ->
  exists X', sstep_cfg segs cfg (mkCfg ms' mo) evs X' /\ to_eqv X X'.
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros ms ms' mo evs X Heqv Hst.
  pose proof (mi_account_step_eqv segs ms ms' mo Heqv) as Hres.
  pose proof Heqv as (_ & _ & Hpc0 & Hsvc & _ & _ & _ & _).
  pose proof (sys_input_eqv segs) as Hsi.
  inversion Hst; subst.
  - match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    destruct Hres as [Hres <-].
    exists (SNext (mkCfg ms1' model')). split; [apply sstep_cfg_instr; auto; congruence|].
    split; [exact Hres| reflexivity].
  - match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [apply sstep_cfg_instr_fault; auto; congruence| exact I].
  - match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [apply sstep_cfg_instr_unmodeled; auto; unfold ms_pc in *; congruence| exact I].
  - (* the three vDSO arms of sstep_cfg (Run.v), no filter premise *)
    match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    eexists. split.
    + apply (sstep_cfg_vdso_call segs cfg ms' mo fn n eff model' model'' evs);
        [assumption| congruence| exact E| unfold ms_pc in *; congruence| assumption
        | rewrite <- (Hsi ms ms' _ Heqv); assumption| assumption| assumption| assumption].
    + split; [apply vd_post_eqv; exact Heqv| reflexivity].  (* Lib/RegsEquivAnd2More.RegsEquiv's vd_post_eqv *)
  - match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [|exact I].
    apply (sstep_cfg_vdso_materialization_fault segs cfg ms' mo fn n eff model' evs0);
      [assumption| congruence| exact E| unfold ms_pc in *; congruence| assumption
      | rewrite <- (Hsi ms ms' _ Heqv); assumption| assumption| assumption| assumption].
  - match goal with H : mi_account_step segs ms mo = _ |- _ => rewrite H in Hres end.
    destruct (mi_account_step segs ms' mo) as [[ms1' mo1']| |] eqn:E; simpl in Hres; try contradiction.
    exists SError. split; [|exact I].
    apply (sstep_cfg_vdso_unmodeled segs cfg ms' mo fn); [assumption| congruence| exact E| unfold ms_pc in *; congruence|].
    match goal with Hu : vdso_call_unmodeled _ ms mo fn |- _ =>
      destruct Hu as [Hu0 | [(n0 & Hn & Hs) | (n0 & eff0 & mo0 & evs1 & Hn & Hs & Hr)]] end;
      [left; exact Hu0
      | right; left; exists n0; rewrite <- (Hsi ms ms' _ Heqv); split; assumption
      | right; right; exists n0, eff0, mo0, evs1; rewrite <- (Hsi ms ms' _ Heqv); repeat split; assumption].
  - exists (SNext (mkCfg (advance_past_svc (apply_effect ms' eff)) model'')). split.
    + apply (sstep_cfg_syscall segs cfg ms' mo x8 eff model' model'' evs);
        [assumption| congruence| rewrite <- (Hsi ms ms' x8 Heqv); assumption
        | rewrite <- (Hsi ms ms' x8 Heqv); assumption | assumption| assumption].
    + split; [| reflexivity]. apply advance_past_svc_eqv, apply_effect_eqv, Heqv.
  - exists SError. split; [|exact I].
    apply (sstep_cfg_syscall_materialization_fault segs cfg ms' mo x8 eff model' evs0);
      [assumption| congruence| rewrite <- (Hsi ms ms' x8 Heqv); assumption
      | rewrite <- (Hsi ms ms' x8 Heqv); assumption | assumption| assumption].
  - exists (SNext (mkCfg ms' model')). split.
    + apply (sstep_cfg_exit segs cfg ms' mo x8 eff model' evs0 code);
        [assumption| congruence| rewrite <- (Hsi ms ms' x8 Heqv); assumption| assumption| assumption].
    + split; [exact Heqv| reflexivity].
  - exists (SNext (mkCfg ms' model')). split.
    + apply (sstep_cfg_killed segs cfg ms' mo x8 eff model' evs0 sig);
        [assumption| congruence| rewrite <- (Hsi ms ms' x8 Heqv); assumption| assumption].
    + split; [exact Heqv| reflexivity].
  - exists SError. split; [|exact I].
    apply (sstep_cfg_syscall_unmodeled segs cfg ms' mo x8);
      [assumption| congruence| rewrite <- (Hsi ms ms' x8 Heqv); assumption].
Qed.

Lemma sstep_cfg_eqv_fo : forall c c' evs X, cfg_eqv c c' ->
  sstep_cfg segs cfg c evs X -> exists X', sstep_cfg segs cfg c' evs X' /\ to_eqv X X'.
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros [ms mo] [ms' mo'] evs X [Hms Hmo] Hst; simpl in Hms, Hmo; subst.
  apply (sstep_eqv_fo ms ms'); assumption.
Qed.

Lemma star_eqv_fo : forall c tr c1, star_cfg segs cfg c tr c1 ->
  forall c', cfg_eqv c c' -> exists c1', star_cfg segs cfg c' tr c1' /\ cfg_eqv c1 c1'.
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros c tr c1 H. induction H as [c | c evs c2 tr c3 Hst Hstar IH]; intros c' Heqv.
  - exists c'. split; [apply star_cfg_refl| exact Heqv].
  - destruct (sstep_cfg_eqv_fo c c' evs (SNext c2) Heqv Hst) as (X' & Hst' & HX).
    destruct X' as [c2'|]; simpl in HX; [|contradiction].
    destruct (IH c2' HX) as (c3' & Hstar' & H3).
    exists c3'. split; [eapply star_cfg_step; eassumption| exact H3].
Qed.

Lemma obs_trace_eqv_fo : forall c c' tr, cfg_eqv c c' ->
  obs_trace_cfg segs cfg c tr -> obs_trace_cfg segs cfg c' tr.
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros c c' tr Heqv (tr' & c1 & Hstar & Hp).
  destruct (star_eqv_fo c tr' c1 Hstar c' Heqv) as (c1' & Hstar' & _).
  exists tr', c1'. split; assumption.
Qed.

Lemma reaches_error_eqv_fo : forall c c', cfg_eqv c c' ->
  reaches_error_cfg segs cfg c -> reaches_error_cfg segs cfg c'.
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros c c' Heqv (tr & c1 & evs & Hstar & Herr).
  destruct (star_eqv_fo c tr c1 Hstar c' Heqv) as (c1' & Hstar' & H1).
  destruct (sstep_cfg_eqv_fo c1 c1' evs SError H1 Herr) as (X' & Hst' & HX).
  destruct X' as [c2'|]; simpl in HX; [contradiction|].
  exists tr, c1', evs. split; assumption.
Qed.

Lemma reaches_unmodeled_eqv_fo : forall c c', cfg_eqv c c' ->
  reaches_unmodeled_cfg segs cfg c -> reaches_unmodeled_cfg segs cfg c'.
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros c c' Heqv (tr & c1 & Hstar & Hu).
  destruct (star_eqv_fo c tr c1 Hstar c' Heqv) as (c1' & Hstar' & H1).
  exists tr, c1'. split; [exact Hstar'| exact (unmodeled_at_eqv segs c1 c1' H1 Hu)].
Qed.

Lemma all_traces_error_eqv_fo : forall c, all_traces_error_cfg segs cfg c ->
  forall c', cfg_eqv c c' -> all_traces_error_cfg segs cfg c'.
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros c H. induction H as [c Hprog Hnext IH]; intros c' Heqv.
  constructor.
  - destruct Hprog as (evs & to & Hst).
    destruct (sstep_cfg_eqv_fo c c' evs to Heqv Hst) as (X' & Hst' & _). eauto.
  - intros evs c2' Hst'.
    destruct (sstep_cfg_eqv_fo c' c evs (SNext c2') (cfg_eqv_sym _ _ Heqv) Hst') as (X & Hst & HX).
    destruct X as [c2|]; simpl in HX; [|contradiction].
    apply (IH evs c2 Hst). apply cfg_eqv_sym. exact HX.
Qed.

Theorem behaviour_eqv_fo : forall ms ms' mo, ms_eqv ms ms' ->
  (forall tr, obs_trace_cfg segs cfg (mkCfg ms mo) tr <-> obs_trace_cfg segs cfg (mkCfg ms' mo) tr) /\
  (reaches_error_cfg segs cfg (mkCfg ms mo) <-> reaches_error_cfg segs cfg (mkCfg ms' mo)) /\
  (all_traces_error_cfg segs cfg (mkCfg ms mo) <-> all_traces_error_cfg segs cfg (mkCfg ms' mo)) /\
  (reaches_unmodeled_cfg segs cfg (mkCfg ms mo) <-> reaches_unmodeled_cfg segs cfg (mkCfg ms' mo)).
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros ms ms' mo Heqv.
  assert (H1 : cfg_eqv (mkCfg ms mo) (mkCfg ms' mo)) by (split; [exact Heqv| reflexivity]).
  pose proof (cfg_eqv_sym _ _ H1) as H2.
  split; [| split; [| split]]; [intros tr|..]; split; intros H.
  - exact (obs_trace_eqv_fo _ _ tr H1 H).
  - exact (obs_trace_eqv_fo _ _ tr H2 H).
  - exact (reaches_error_eqv_fo _ _ H1 H).
  - exact (reaches_error_eqv_fo _ _ H2 H).
  - exact (all_traces_error_eqv_fo _ H _ H1).
  - exact (all_traces_error_eqv_fo _ H _ H2).
  - exact (reaches_unmodeled_eqv_fo _ _ H1 H).
  - exact (reaches_unmodeled_eqv_fo _ _ H2 H).
Qed.

(* the launch arguments of (pc ph sp mbase draw inp), as in RegsEquiv. *)
Theorem init_behaviour_eqv_cfg : forall pc ph sp mbase draw inp mo,
  let c0 := mkCfg (init_machine_state segs pc ph sp mbase draw inp) mo in
  let c0' := mkCfg (init_ms segs pc ph sp mbase draw inp) mo in
  (forall tr, obs_trace_cfg segs cfg c0 tr <-> obs_trace_cfg segs cfg c0' tr) /\
  (reaches_error_cfg segs cfg c0 <-> reaches_error_cfg segs cfg c0') /\
  (all_traces_error_cfg segs cfg c0 <-> all_traces_error_cfg segs cfg c0') /\
  (reaches_unmodeled_cfg segs cfg c0 <-> reaches_unmodeled_cfg segs cfg c0').
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]). intros. apply behaviour_eqv_fo. apply
  init_machine_state_eqv. Qed.

Lemma must_exit_in_at_cfg_eqv : forall S c, must_exit_in_at_cfg cfg segs S c ->
  forall c', cfg_eqv c c' -> must_exit_in_at_cfg cfg segs S c'.
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros S c H. induction H as [c code Hh Hin Hk | c Hh Hprog Hnoerr Hnext IH]; intros c' Heqv.
  - pose proof Heqv as [_ Hmo].
    apply (must_exit_in_at_cfg_halted cfg segs S c' code); [rewrite <- Hmo; exact Hh | exact Hin | rewrite <- Hmo; exact Hk].
  - pose proof Heqv as [_ Hmo].
    apply must_exit_in_at_cfg_running.
    + rewrite <- Hmo. exact Hh.
    + destruct Hprog as (evs & st & Hst).
      destruct (sstep_cfg_eqv_fo c c' evs st Heqv Hst) as (X' & Hst' & _). exists evs, X'. exact Hst'.
    + intros evs Herr'.
      destruct (sstep_cfg_eqv_fo c' c evs SError (cfg_eqv_sym _ _ Heqv) Herr') as (X & Hst & HX).
      destruct X as [c2|]; simpl in HX; [contradiction|]. exact (Hnoerr evs Hst).
    + intros evs c2' Hst'.
      destruct (sstep_cfg_eqv_fo c' c evs (SNext c2') (cfg_eqv_sym _ _ Heqv) Hst') as (X & Hst & HX).
      destruct X as [c2|]; simpl in HX; [|contradiction].
      apply (IH evs c2 Hst). apply cfg_eqv_sym. exact HX.
Qed.

Lemma must_exit_in_at_cfg_init_ms : forall S pc ph sp mbase draw inp mo,
  must_exit_in_at_cfg cfg segs S (mkCfg (init_ms segs pc ph sp mbase draw inp) mo) ->
  must_exit_in_at_cfg cfg segs S (mkCfg (init_machine_state segs pc ph sp mbase draw inp) mo).
Proof using segs cfg. ltac2:(PinC.pin_clear [@segs; @cfg]).
  intros S pc ph sp mbase draw inp mo H.
  apply (must_exit_in_at_cfg_eqv S _ H). split; [| reflexivity].
  apply ms_eqv_sym. apply init_machine_state_eqv.
Qed.

End WithSegs.
End RegsEquivFO.
