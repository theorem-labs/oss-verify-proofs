(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/ShapeAlg.v (lines 28-41, 58, 79-85, 224-239, 242-262, 265-278, 281-303, 310-333, 338-363, 380-415, 418-458, 525-551) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/ShapeHaltsA.v (lines 34-47, 52-78), both at theorem-labs/oss-verify-proofs@07c9dc0b0c67: the realization algebra and its halting lemma, with the environment's setting made a parameter and the proofs changed to match; the bridge to OGen.side_ok and the lemmas on sstep are new. *)
(* Modified by Theorem Labs, 2026-12: 3 comments are reworded. *)
(** * ck/GShape: one realization algebra for every setting, and one bridge to [side_ok]

    WHAT IT IS.  [realizes cfg segs c T]: from configuration [c], the
    traces of the machine under the setting [cfg] are [T], node by node.
    It is [realizes] of the library's ShapeAlg modules (one node, a halt, a consequence
    step), with the setting a parameter: asan_agrees_alloc_forced_only/TraceLemmas_Files.v (module ShapeAlg)
    states it at [sstep segs], and asan_agrees_alloc_forced_only/AS/ShapeAlg.v at
    [sstep_cfg segs alloc_forced_cfg].

    WHAT IT GIVES, at every setting, each with one proof:
    - [realizes_obs_iff]: the realized set is the run's set of traces;
    - [realizes_no_error]: no run reaches an error;
    - [realizes_must_exit]: every run halts, with an exit code in [S]
      when [T] ends in [S];
    - [side_of_realizes]: THE BRIDGE.  A realization from the initial
      configuration at every valid entry gives [OGen.side_ok cfg img lim T],
      at every setting [cfg] and every budget [lim];
    - [node_ok_sstep]: a node over [sstep] is one at [may_fail_cfg];
    - the building blocks that do not depend on the setting: [rz_silent1],
      [rz_emit1], [rz_alt2], [rz_step], [rz_msteps], [rz_exit].  A
      syscall that the setting may refuse needs its own node lemma, with
      [spurious_refusal_cfg cfg] in its premises.

    Only LPS (with [LinuxProcessSemantics.Common]), [OSSVerify.Core.Shapes],
    [ck/OTraces] and [ck/OGen].  No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Common Require ExitSim CatSim.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import OTraces OGen.
Import ListNotations.

(** ** Trace sets *)

(** One of a family of trace sets. *)
Definition t_alt {I : Type} (f : I -> TSet) : TSet := fun tr => exists i, f i tr.

Lemma is_prefix_app_split {A} : forall (l a b : list A),
  is_prefix b (l ++ a) -> is_prefix b l \/ exists b', b = l ++ b' /\ is_prefix b' a.
Proof.
  induction l as [|x l IH]; intros a b H.
  - right. exists b. split; [reflexivity | exact H].
  - destruct b as [|y b]; cbn in H; [left; exact I|].
    destruct H as [-> H]. destruct (IH a b H) as [Hp | (b' & -> & Hp)].
    + left. cbn. split; [reflexivity | exact Hp].
    + right. exists b'. split; [reflexivity | exact Hp].
Qed.

Lemma is_prefix_nil_r {A} : forall (a : list A), is_prefix a [] -> a = [].
Proof. destruct a; cbn; [reflexivity | contradiction]. Qed.

Lemma t_emit_nil_eq : forall T, T [] -> (forall tr tr', T tr -> is_prefix tr' tr -> T tr') -> t_eq (t_emit [] T) T.
Proof.
  intros T H0 Hpc tr. split.
  - intros [Hp | (tr' & -> & H)]; [apply is_prefix_nil_r in Hp; subst tr; exact H0 | exact H].
  - intros H. right. exists tr. split; [reflexivity | exact H].
Qed.

Lemma t_alt_unit : forall (f : unit -> TSet), t_eq (t_alt f) (f tt).
Proof. intros f tr. split; [intros [[] Hf]; exact Hf | intro Hf; exists tt; exact Hf]. Qed.

(** ** The algebra *)

Section Alg.
Variable cfg : SpuriousCfg.
Variable segs : list Segment.

(** A node: its steps under [cfg] are exactly [evs i] to [nx i]. *)
Definition node_ok (c : config) (I : Type) (evs : I -> list event) (nx : I -> config) : Prop :=
  (forall i, sstep_cfg segs cfg c (evs i) (SNext (nx i)))
  /\ (forall e st, sstep_cfg segs cfg c e st -> exists i, e = evs i /\ st = SNext (nx i)).

Inductive realizes : config -> TSet -> Prop :=
| rz_node : forall c (I : Type) (evs : I -> list event) (nx : I -> config) (T : I -> TSet) (i0 : I),
    node_ok c I evs nx ->
    (forall i, realizes (nx i) (T i)) ->
    realizes c (t_alt (fun i => t_emit (evs i) (T i)))
| rz_halt : forall c,
    m_halted (cfg_model c) <> None ->
    realizes c t_nil
| rz_conseq : forall c T T',
    realizes c T -> t_eq T T' -> realizes c T'.

Lemma realizes_nonempty : forall c T, realizes c T -> T [].
Proof.
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq].
  - exists i0. left. apply is_prefix_nil.
  - reflexivity.
  - apply Heq. exact IH.
Qed.

Lemma realizes_pclosed : forall c T, realizes c T -> forall tr tr', T tr -> is_prefix tr' tr -> T tr'.
Proof.
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros tr tr' HT Hp.
  - destruct HT as [i [Hpre | (tr0 & -> & HT0)]]; exists i.
    + left. eapply is_prefix_trans; eauto.
    + apply is_prefix_app_split in Hp as [Hp | (tr0' & -> & Hp)].
      * left. exact Hp.
      * right. exists tr0'. split; [reflexivity | eapply IH; eauto].
  - unfold t_nil in *. subst tr. apply is_prefix_nil_r in Hp. exact Hp.
  - apply Heq. eapply IH; [apply Heq; exact HT | exact Hp].
Qed.

Lemma realizes_star_only : forall c T, realizes c T -> forall tr c', star_cfg segs cfg c tr c' -> T tr.
Proof.
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros tr c' Hstar.
  - inversion Hstar as [|c1 e c2 tr2 c3 Hss Hstar2]; subst.
    + exists i0. left. apply is_prefix_nil.
    + destruct Hnode as [_ Hsound].
      destruct (Hsound e (SNext c2) Hss) as (i & -> & Heq2).
      inversion Heq2; subst c2.
      exists i. right. exists tr2. split; [reflexivity | eapply IH; exact Hstar2].
  - destruct (star_cfg_from_halted segs cfg c tr c' Hstar Hh) as [-> _]. reflexivity.
  - apply Heq. eapply IH; exact Hstar.
Qed.

Lemma realizes_admits : forall c T, realizes c T -> forall tr, T tr -> obs_trace_cfg segs cfg c tr.
Proof.
  intros c T H; induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq];
    intros tr HT.
  - destruct Hnode as [Hcomp _].
    destruct HT as [i [Hpre | (tr0 & -> & HT0)]].
    + exists (evs i), (nx i). split; [| exact Hpre].
      rewrite <- (app_nil_r (evs i)). eapply star_cfg_step; [apply Hcomp | apply star_cfg_refl].
    + destruct (IH i tr0 HT0) as (tr'' & c'' & Hstar & Hp).
      exists (evs i ++ tr''), c''.
      split; [eapply star_cfg_step; [apply Hcomp | exact Hstar] | apply CatSim.is_prefix_app_mono; exact Hp].
  - unfold t_nil in HT; subst tr. exists [], c. split; [apply star_cfg_refl | apply is_prefix_nil].
  - apply IH. apply Heq. exact HT.
Qed.

(** The realized set is the set of traces. *)
Theorem realizes_obs_iff : forall c T, realizes c T -> forall tr, obs_trace_cfg segs cfg c tr <-> T tr.
Proof.
  intros c T H tr. split.
  - intros (tr' & c' & Hstar & Hp).
    eapply realizes_pclosed; [exact H | eapply realizes_star_only; eauto | exact Hp].
  - apply realizes_admits; exact H.
Qed.

Lemma realizes_step : forall c T e c',
  realizes c T -> sstep_cfg segs cfg c e (SNext c') -> exists T', realizes c' T'.
Proof.
  intros c T e c' H; revert e c';
  induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq]; intros e c' Hss.
  - destruct Hnode as [_ Hsound]. destruct (Hsound e (SNext c') Hss) as (i & _ & Heq2).
    inversion Heq2; subst c'. exists (T i). exact (Hcont i).
  - exfalso. apply Hh. exact (sstep_cfg_not_halted _ _ _ _ _ Hss).
  - exact (IH e c' Hss).
Qed.

Lemma realizes_no_sserror : forall c T e, realizes c T -> ~ sstep_cfg segs cfg c e SError.
Proof.
  intros c T e H; revert e;
  induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq]; intros e Hss.
  - destruct Hnode as [_ Hsound]. destruct (Hsound e SError Hss) as (i & _ & Hbad). discriminate Hbad.
  - apply Hh. exact (sstep_cfg_not_halted _ _ _ _ _ Hss).
  - exact (IH e Hss).
Qed.

(** No run reaches an error. *)
Theorem realizes_no_error : forall c T, realizes c T -> ~ reaches_error_cfg segs cfg c.
Proof.
  intros c T H (tr & c' & evs & Hstar & Herr). revert Herr T H.
  induction Hstar as [c | c1 e c2 tr c3 Hss Hstar IH]; intros Herr T H.
  - exact (realizes_no_sserror c T evs H Herr).
  - destruct (realizes_step c1 T e c2 H Hss) as (T' & H'). exact (IH Herr T' H').
Qed.

(** ** Halting *)

Lemma ends_in_alt_emit : forall S (I : Type) (evs : I -> list event) (T : I -> TSet) i,
  ends_in S (t_alt (fun i => t_emit (evs i) (T i))) ->
  ends_in S (T i)
  /\ (forall evs0 code fs, evs i = evs0 ++ [ExitEv code fs] -> In code S)
  /\ (forall evs0 sig fs, evs i <> evs0 ++ [KillEv sig fs]).
Proof.
  intros S I evs T i [HE HK]. split; [split|split].
  - intros tr code fs H. apply (HE (evs i ++ tr) code fs). exists i. right.
    exists (tr ++ [ExitEv code fs]). split; [symmetry; apply app_assoc | exact H].
  - intros tr sig fs H. apply (HK (evs i ++ tr) sig fs). exists i. right.
    exists (tr ++ [KillEv sig fs]). split; [symmetry; apply app_assoc | exact H].
  - intros evs0 code fs He. apply (HE evs0 code fs). exists i. left. rewrite <- He. apply is_prefix_refl.
  - intros evs0 sig fs He. apply (HK evs0 sig fs). exists i. left. rewrite <- He. apply is_prefix_refl.
Qed.

(** Running, or halted by an exit with a code in [S]. *)
Definition halts_pre (S : list word) (c : config) : Prop :=
  m_halted (cfg_model c) = None
  \/ exists code, m_halted (cfg_model c) = Some code /\ m_killed (cfg_model c) = None /\ In code S.

(** Every run halts, with a code in [S] when the realized set ends in [S]. *)
Theorem realizes_must_exit : forall S c T,
  realizes c T -> ends_in S T -> halts_pre S c -> must_exit_in_at_cfg cfg segs S c.
Proof.
  intros S c T H. induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq]; intros Hend Hpre.
  - destruct Hnode as [Hstep Hinv].
    pose proof (sstep_cfg_not_halted segs _ c (evs i0) (SNext (nx i0)) (Hstep i0)) as Hnone.
    apply must_exit_in_at_cfg_running.
    + exact Hnone.
    + exists (evs i0), (SNext (nx i0)). exact (Hstep i0).
    + intros e Herr. destruct (Hinv e SError Herr) as (i & _ & E). discriminate E.
    + intros e c' Hss. destruct (Hinv e (SNext c') Hss) as (i & -> & E). injection E as ->.
      destruct (ends_in_alt_emit S I evs T i Hend) as (Hend' & HEx & HKi).
      apply (IH i Hend').
      destruct (sstep_cfg_next_halts_by_exit segs _ c (evs i) (nx i) (Hstep i))
        as [Hn | [(evs0 & code & He & Hh' & Hk') | (evs0 & sig & He & Hk')]].
      * left. exact Hn.
      * right. exists code. split; [exact Hh' | split; [exact Hk' | exact (HEx evs0 code _ He)]].
      * exfalso. exact (HKi evs0 sig _ He).
  - destruct Hpre as [Hn | (code & Hh' & Hk & Hin)]; [congruence|].
    exact (must_exit_in_at_cfg_halted _ segs S c code Hh' Hin Hk).
  - apply IH; [| exact Hpre]. apply (ends_in_t_eq S T' T); [| exact Hend].
    intros tr. split; intros Htr; apply Heq; exact Htr.
Qed.

(** ** Building blocks that do not depend on the setting *)

Lemma rz_silent1 : forall c c' T, node_ok c unit (fun _ => []) (fun _ => c') -> realizes c' T -> realizes c T.
Proof.
  intros c c' T Hnode Hc.
  apply (rz_conseq c (t_alt (fun _ : unit => t_emit [] T))).
  - apply (rz_node c unit (fun _ => []) (fun _ => c') (fun _ => T) tt Hnode). intros []; exact Hc.
  - eapply t_eq_trans; [apply (t_alt_unit (fun _ : unit => t_emit [] T)) |].
    apply t_emit_nil_eq; [eapply realizes_nonempty; exact Hc |].
    intros tr tr' H1 H2. exact (realizes_pclosed c' T Hc tr tr' H1 H2).
Qed.

Lemma rz_emit1 : forall c c' e T, node_ok c unit (fun _ => e) (fun _ => c') -> realizes c' T -> realizes c (t_emit e T).
Proof.
  intros c c' e T Hnode Hc.
  apply (rz_conseq c (t_alt (fun _ : unit => t_emit e T))).
  - apply (rz_node c unit (fun _ => e) (fun _ => c') (fun _ => T) tt Hnode). intros []; exact Hc.
  - apply t_alt_unit.
Qed.

Lemma rz_alt2 : forall c (IA IB : Type) (nx : IA + IB -> config) (A B : TSet) (a0 : IA) (b0 : IB),
  node_ok c (IA + IB) (fun _ => []) nx ->
  (forall i, realizes (nx (inl i)) A) -> (forall i, realizes (nx (inr i)) B) ->
  realizes c (t_alt2 A B).
Proof.
  intros c IA IB nx A B a0 b0 Hnode HA HB.
  assert (EA : t_eq (t_emit [] A) A).
  { apply t_emit_nil_eq; [eapply realizes_nonempty; apply (HA a0) |].
    intros tr tr' H1 H2. exact (realizes_pclosed _ A (HA a0) tr tr' H1 H2). }
  assert (EB : t_eq (t_emit [] B) B).
  { apply t_emit_nil_eq; [eapply realizes_nonempty; apply (HB b0) |].
    intros tr tr' H1 H2. exact (realizes_pclosed _ B (HB b0) tr tr' H1 H2). }
  apply (rz_conseq c (t_alt (fun i : IA + IB => t_emit [] (match i with inl _ => A | inr _ => B end)))).
  - apply (rz_node c (IA + IB) (fun _ => []) nx (fun i => match i with inl _ => A | inr _ => B end) (inl a0) Hnode).
    intros [i|i]; [apply HA | apply HB].
  - intro tr. unfold t_alt2. split.
    + intros [[i|i] Hi]; [left; exact (proj1 (EA tr) Hi) | right; exact (proj1 (EB tr) Hi)].
    + intros [H | H]; [exists (inl a0); exact (proj2 (EA tr) H) | exists (inr b0); exact (proj2 (EB tr) H)].
Qed.

(** One instruction: no event, no refusal, at every setting. *)
Lemma node_instr : forall ms model ms',
  m_halted model = None -> m_vm_lazy model = [] -> ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  node_ok (mkCfg ms model) unit (fun _ => []) (fun _ => mkCfg ms' model).
Proof.
  intros ms model ms' Hh Hlazy Hsvc Hstep. split.
  - intros []. apply (sstep_cfg_instr segs cfg ms model ms' model); [assumption | assumption |].
    rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
  - intros e st Hss. apply sstep_cfg_sub in Hss.
    destruct (ExitSim.sstep_instr_inv segs ms model ms' e st Hlazy Hsvc Hstep Hss) as [-> ->].
    exists tt. split; reflexivity.
Qed.

Lemma rz_step : forall ms model ms' T,
  m_halted model = None -> m_vm_lazy model = [] -> ms_svc_pending ms = None ->
  RiscvSemantics.step segs ms = MachineOk ms' ->
  realizes (mkCfg ms' model) T -> realizes (mkCfg ms model) T.
Proof.
  intros ms model ms' T Hh Hlazy Hsvc Hstep Hc.
  eapply rz_silent1; [apply node_instr; eassumption | exact Hc].
Qed.

Lemma rz_msteps : forall ms ms' model T,
  m_halted model = None -> m_vm_lazy model = [] -> CatSim.msteps segs ms ms' ->
  realizes (mkCfg ms' model) T -> realizes (mkCfg ms model) T.
Proof.
  intros ms ms' model T Hh Hlazy Hms;
    induction Hms as [ms | ms ms1 ms2 Hsvc Hstep Hms IH]; intro Hc; [exact Hc|].
  eapply rz_step; [exact Hh | exact Hlazy | exact Hsvc | exact Hstep | apply IH; exact Hc].
Qed.

(** An exit: never a refusal, at every setting. *)
Lemma rz_exit : forall ms model x8,
  m_halted model = None -> ms_svc_pending ms = Some x8 -> ExitSim.is_exit_no x8 ->
  realizes (mkCfg ms model) (t_exit (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (m_fs model)).
Proof.
  intros ms model x8 Hh Hsvc Hx8.
  set (code := bv_and (ms_gpr ms 0) (Z_to_bv 64 255)).
  unfold t_exit.
  eapply (rz_emit1 (mkCfg ms model) (mkCfg ms (with_halted code model))).
  - split.
    + intros []. cbn.
      replace [ExitEv code (m_fs model)] with ([] ++ [ExitEv code (m_fs (with_halted code model))]) by reflexivity.
      apply (sstep_cfg_exit segs cfg ms model x8 (mkEffect (Z_to_bv 64 0) [] []) (with_halted code model) [] code);
        [exact Hh | exact Hsvc
         | apply (ExitSim.exit_dispatch_ok (sys_input segs ms x8) model);
           rewrite ExitSim.in_sysno_sys_input; exact Hx8
         | reflexivity
         | apply m_killed_with_halted ].
    + intros e st Hss. apply sstep_cfg_sub in Hss.
      destruct (ExitSim.sstep_exit_inv segs ms model x8 e st Hh Hsvc Hx8 Hss) as [-> ->].
      exists tt. split; reflexivity.
  - apply rz_halt. cbn. discriminate.
Qed.

End Alg.

(** ** The may-fail step is [sstep] *)

(** A node over [sstep] is one at [may_fail_cfg]; the two relations coincide ([Run.sstep_cfg_may_fail]). *)
Lemma node_ok_sstep : forall segs c I evs nx,
  (forall i, sstep segs c (evs i) (SNext (nx i))) ->
  (forall e st, sstep segs c e st -> exists i, e = evs i /\ st = SNext (nx i)) ->
  node_ok may_fail_cfg segs c I evs nx.
Proof.
  intros segs c I evs nx H1 H2. split.
  - intros i. apply sstep_cfg_may_fail. apply H1.
  - intros e st H. apply H2. apply sstep_cfg_may_fail. exact H.
Qed.

(** ** The bridge *)

(** A realization from the initial configuration at every valid entry is
    the per-build fact, at every setting and every budget. *)
Theorem side_of_realizes : forall cfg segs pc ph lim T,
  (forall sp brk mb draw inp,
     valid_entry (mkImage segs pc ph) (mkEntry sp brk mb draw) inp -> valid_input inp ->
     realizes cfg (run_segments segs inp sp mb)
       (init_config (run_segments segs inp sp mb) pc ph sp brk mb draw lim inp) (T inp)) ->
  side_ok cfg (mkImage segs pc ph) lim T.
Proof.
  intros cfg segs pc ph lim T H [sp brk mb draw] inp Hen Hi.
  pose proof (H sp brk mb draw inp Hen Hi) as HR.
  split; [| split].
  - intros tr. cbn [run_scfg bh_traces]. exact (realizes_obs_iff _ _ _ _ HR tr).
  - unfold error_free. cbn [run_scfg bh_errors]. exact (realizes_no_error _ _ _ _ HR).
  - intros S HS. cbn [must_exit_in_scfg].
    apply (realizes_must_exit _ _ S _ (T inp) HR HS). left. reflexivity.
Qed.

(** The same, for a realized set that is the model's only up to [t_eq]
    and may name the entry (as the ASan walk states it). *)
Theorem side_of_realizes_eq : forall cfg segs pc ph lim T (TF : ProcInput -> ExecEntry -> TSet),
  (forall sp brk mb draw inp,
     valid_entry (mkImage segs pc ph) (mkEntry sp brk mb draw) inp -> valid_input inp ->
     t_eq (TF inp (mkEntry sp brk mb draw)) (T inp)
     /\ realizes cfg (run_segments segs inp sp mb)
          (init_config (run_segments segs inp sp mb) pc ph sp brk mb draw lim inp) (TF inp (mkEntry sp brk mb draw))) ->
  side_ok cfg (mkImage segs pc ph) lim T.
Proof.
  intros cfg segs pc ph lim T TF H. apply side_of_realizes.
  intros sp brk mb draw inp Hen Hi. destruct (H sp brk mb draw inp Hen Hi) as [Heq HR].
  exact (rz_conseq _ _ _ _ _ HR Heq).
Qed.
