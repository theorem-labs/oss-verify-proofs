(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require ShapeAlgU2 SpinAlgU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require AcctCore ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
Import ListNotations.

Section Calls.
Variable segs : list Segment.

Definition wp (trace : ShapeAlgU2.TSet -> ShapeAlgU2.TSet)
    (post : config -> Prop) (c : config) : Prop :=
  forall T, (forall c', post c' -> SpinAlgU2.srealizes segs c' T) ->
    SpinAlgU2.srealizes segs c (trace T).

Lemma cut first second P Q c :
  wp first P c -> (forall c', P c' -> wp second Q c') ->
  wp (fun T => first (second T)) Q c.
Proof. intros call next T cont. apply call. intros c' HP. exact (next c' HP T cont). Qed.

Lemma emit c c' events :
  ShapeAlgU2.node_ok segs c unit (fun _ => events) (fun _ => c') ->
  wp (ShapeAlgU2.t_emit events) (eq c') c.
Proof.
  intros node T cont. eapply SpinAlgU2.srz_emit1; [exact node|exact (cont c' eq_refl)].
Qed.



Definition stable (F : machine_state -> Model -> Prop) : Prop :=
  forall ms mo accesses mo', materialize_model_accesses mo accesses = Some mo' ->
    F ms mo -> F ms mo'.

Lemma csteps_frame (F : machine_state -> Model -> Prop) (hold : stable F) :
  forall c c', ExecF.csteps segs c c' ->
  forall ms, F ms (snd c) -> F ms (snd c').
Proof.
  intros c c' steps. induction steps as [c|[s m] [s1 m1] c2 step steps IH].
  - auto.
  - intros ms H. apply IH. destruct step as (_ & _ & account).
    cbn [fst snd] in *. unfold mi_account_step in account.
    destruct (step_accesses segs s) as [report| |]; try discriminate.
    destruct (materialize_model_accesses m (@accessed_ranges _ report))
      as [after|] eqn:charge; try discriminate.
    inversion account; subst. eapply hold; eassumption.
Qed.



Lemma reservation_frame (P : list (word * word) -> Prop) :
  stable (fun _ mo => P (m_vm_lazy mo)).
Proof.
  intros ms mo accesses mo' charged HP.
  destruct (materialize_model_accesses_frame _ _ _ charged) as (_ & _ & E & _).
  now rewrite E.
Qed.

Lemma charged_frame p : stable (fun _ mo => In p (m_vm_materialized mo)).
Proof.
  intros ms mo accesses mo' H Hp. unfold materialize_model_accesses, materialize_accesses in H.
  destruct (newly_materialized_pages _ _ _) as [|q qs].
  - inversion H; subst. exact Hp.
  - destruct (_ <=? _)%Z; [|discriminate]. inversion H; subst.
    change (In p ((q :: qs) ++ m_vm_materialized mo)). apply in_or_app. right. exact Hp.
Qed.

Definition framed (R : ExecF.footprint) (post : machine_state -> Prop) ms : Prop :=
  forall mo allowed bound (F : machine_state -> Model -> Prop),
    m_halted mo = None ->
    ExecF.footprint_ok (m_vm_lazy mo) allowed R ->
    AcctCore.ainv (m_vm_lazy mo) allowed bound mo ->
    stable F -> F ms mo -> (forall ms', post ms' -> F ms mo -> F ms' mo) ->
    wp (fun T => T)
      (fun c' => post (cfg_ms c') /\ F (cfg_ms c') (cfg_model c') /\
        AcctCore.same_but_mat mo (cfg_model c') /\
        AcctCore.ainv (m_vm_lazy mo) allowed bound (cfg_model c')) (mkCfg ms mo).

Theorem frame_native R post ms : ExecF.evtF segs R post ms -> framed R post ms.
Proof.
  intros call mo allowed bound F running fp inv stableF entry native T cont.
  destruct (ExecF.evtF_lift segs _ _ _ _ _ _ _ fp inv running call)
    as (ms' & mo' & steps & result & inv' & same).
  eapply ITreeAU2.csteps_srealizes; [exact steps|]. apply cont.
  split; [exact result|]. split; [|exact (conj same inv')].
  exact (csteps_frame F stableF _ _ steps ms' (native ms' result entry)).
Qed.



Lemma frame_from_account R post ms allowed bound canonical actual F :
  framed R post ms -> ITreeAU2.acct_ok bound R allowed canonical ->
  ITreeAU2.mrel allowed canonical actual -> m_halted canonical = None ->
  stable F -> F ms actual -> (forall ms', post ms' -> F ms actual -> F ms' actual) ->
  wp (fun T => T) (fun c' => post (cfg_ms c') /\ F (cfg_ms c') (cfg_model c') /\
    ITreeAU2.mrel allowed canonical (cfg_model c')) (mkCfg ms actual).
Proof.
  intros framed_call acct related running hold entry native T cont.
  pose proof (ITreeAU2.mrel_ainv bound R allowed canonical actual acct related) as inv.
  pose proof (AcctCore.ai_lazy _ _ _ _ inv) as lazy.
  eapply (framed_call actual allowed bound F).
  - now rewrite (ITreeAU2.mrel_halted _ _ _ related).
  - rewrite lazy. exact (proj1 acct).
  - now rewrite lazy.
  - exact hold.
  - exact entry.
  - exact native.
  - intros c' (HP & HF & same & inv'). apply cont. split; [exact HP|]. split; [exact HF|].
    rewrite lazy in inv'. exact (ITreeAU2.mrel_after bound allowed canonical actual _ related same inv').
Qed.



Definition refusal R post ms mo : Prop :=
  exists stopped current next accesses,
    ExecF.csteps segs (ms, mo) (stopped, current) /\ ExecF.mstepsF segs R ms stopped /\
    m_halted current = None /\ ms_svc_pending stopped = None /\
    step_accesses segs stopped = MachineOk (@mkAccessReport machine_state next accesses) /\
    Forall (ExecF.acc_in R) accesses /\ materialize_model_accesses current accesses = None /\
    ExecF.evtF segs R post next.

Lemma charge_refused_iff mo accesses :
  let new := newly_materialized_pages (m_vm_lazy mo) (m_vm_materialized mo) accesses in
  materialize_model_accesses mo accesses = None <->
  new <> [] /\ (vm_limit (m_vmmaps mo) < vm_backing_used mo + Z.of_nat (length new) * page_size)%Z.
Proof.
  cbv zeta. unfold materialize_model_accesses, materialize_accesses.
  destruct (newly_materialized_pages _ _ _) as [|p ps].
  - split; [discriminate|intros [nonempty _]; contradiction].
  - destruct (_ <=? _)%Z eqn:fits.
    + split; [discriminate|intros [_ over]; apply Z.leb_le in fits; lia].
    + split; [|reflexivity]. intros _. split; [discriminate|now apply Z.leb_gt].
Qed.

Lemma csteps_trace c c' : ExecF.csteps segs c c' ->
  star_cfg segs alloc_forced_cfg (mkCfg (fst c) (snd c)) [] (mkCfg (fst c') (snd c')).
Proof.
  intros steps. induction steps as [c|[ms mo] [ms1 mo1] c2 step rest IH]; [constructor|].
  change (@nil event) with ((@nil event) ++ []). eapply star_cfg_step; [|exact IH].
  exact (proj1 (ITreeAU2.cstep_node_ok segs _ _ _ _ step) tt).
Qed.

Theorem refusal_trace R post ms mo : refusal R post ms mo ->
  exists stopped, star_cfg segs alloc_forced_cfg (mkCfg ms mo) [] stopped /\
    budget_refused_at segs stopped /\ sstep_cfg segs alloc_forced_cfg stopped [] SError.
Proof.
  intros (s & m & next & accesses & prefix & _ & running & svc & report & _ & charge & _).
  exists (mkCfg s m). split; [exact (csteps_trace _ _ prefix)|]. split.
  - split; [exact running|]. left. split; [exact svc|]. left.
    exists (@mkAccessReport machine_state next accesses). split; assumption.
  - apply sstep_cfg_instr_fault; [exact running|exact svc|].
    unfold mi_account_step. rewrite report. cbn. now rewrite charge.
Qed.

Corollary refusal_error R post ms mo :
  refusal R post ms mo -> reaches_error_cfg segs alloc_forced_cfg (mkCfg ms mo).
Proof.
  intro refused. destruct (refusal_trace _ _ _ _ refused) as (stopped & prefix & _ & fault).
  exists [], stopped, []; auto.
Qed.

Lemma account_or_refuse R post ms :
  ExecF.evtF segs R post ms -> forall mo, m_halted mo = None ->
  (exists ms' mo', ExecF.csteps segs (ms, mo) (ms', mo') /\ post ms') \/ refusal R post ms mo.
Proof.
  intros (ms' & steps & result). induction steps as [s|s s1 s2 step rest IH]; intros mo running.
  - left. exists s, mo. split; [constructor|exact result].
  - destruct step as (svc & accesses & report & footprint).
    destruct (materialize_model_accesses mo accesses) as [mo1|] eqn:charge.
    + assert (step : ExecF.cstep segs (s, mo) (s1, mo1)).
      { split; [exact running|]. split; [exact svc|].
        cbn [fst snd]. unfold mi_account_step. rewrite report. cbn. now rewrite charge. }
      assert (running1 : m_halted mo1 = None).
      { destruct (materialize_model_accesses_frame _ _ _ charge) as (_ & _ & _ & _ & _ & proc & _).
        unfold m_halted. now rewrite proc. }
      destruct (IH result mo1 running1) as [(endMs & endMo & more & HP)|
        (stopped & current & next & denied & prefix & raw_prefix & fault)].
      * left. exists endMs, endMo. split; [econstructor; eassumption|exact HP].
      * right. exists stopped, current, next, denied. split; [econstructor; eassumption|].
        split; [|exact fault]. econstructor; [|exact raw_prefix].
        split; [exact svc|]. exists accesses; auto.
    + right. exists s, mo, s1, accesses. split; [constructor|]. split; [constructor|].
      repeat split; try assumption. exists s2; auto.
Qed.



Definition pure_return {S X : Type} R (act : Monad.M S X) s
    (Q : X -> S -> ExecF.footprint -> machine_state -> Prop) ms : Prop :=
  exists x s', act s = ITree.Ret (ITree.Exc.Ok (x, s')) /\
    framed R (Q x s' R) ms /\
    forall mo, m_halted mo = None ->
      (exists ms' mo', ExecF.csteps segs (ms, mo) (ms', mo') /\ Q x s' R ms') \/
      refusal R (Q x s' R) ms mo.

Theorem pure_native {S X} R (act : Monad.M S X) s Q ms x s' :
  act s = ITree.Ret (ITree.Exc.Ok (x, s')) -> ExecF.evtF segs R (Q x s' R) ms ->
  pure_return R act s Q ms.
Proof.
  intros model native. exists x, s'. split; [exact model|].
  split; [exact (frame_native R _ ms native)|exact (account_or_refuse R _ ms native)].
Qed.
End Calls.
