(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree Nodes RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodes GzioNodesFO.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Refusable nodes, refusals, the refusal bit                                *)
(* ------------------------------------------------------------------------- *)

Definition fs_errs (n : node) : list Z :=
  match n with
  | NUnlinkat _ rmdir => if rmdir then unlink_before_type_errnos else unlinkat_errnos
  | _ => match fs_node_errnos n with Some es => es | None => [] end
  end.

(** The lowest descriptor is free. *)
Definition fd_freeb (mo : Model) : bool :=
  match fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) with None => true | Some _ => false end.

(** [RelSpecF.wcreate_res] reaches its create arm ([create_res]) at [p] (the same cascade of words). *)
Definition wcreate_creates (fl : Z) (p : path) (fs : Fs.Fs) : bool :=
  let nofile := match fs_lookup fs p with Some _ => false | None => true end in
  if Z.eqb fl excl_append_create_flags then negb (fs_under fs p) && nofile
  else if Z.eqb fl append_create_flags then negb (fs_under fs p)
  else if is_excl_create fl then negb (fs_under fs p) && nofile
  else negb (fs_under fs p).

Definition fs_refusable (n : node) (mo : Model) : bool :=
  match n with
  | NOpen p =>
      fd_freeb mo && negb (path_max <=? length p)%nat
      && match p with
         | [] => false
         | _ => path_eqb p dot_path || match fs_lookup (m_fs mo) p with Some _ => true | None => false end
         end
  | NOpenF p fl => fd_freeb mo && wcreate_creates (Z.ldiff fl open_ignored_flags) p (m_fs mo)
  | NUnlinkat p rmdir =>
      (* the AT_REMOVEDIR unlinkat of a file is refusable too (its refusals before
         the type test, beside -ENOTDIR); an implied directory is declined ([RelSpecF.unlink_res]) *)
      negb (fs_under (m_fs mo) p)
      && match fs_lookup (m_fs mo) p with
         | Some _ => if rmdir then true else negb (fd_names_path (m_fds mo) p)
         | None => false
         end
  (* the write nodes (NWriteF / NWriteR) are file-system nodes on ([write_errnos]), but each
     has exactly one answer ([mf_writef_det], [mf_writer_det]), so neither is refusable *)
  | _ => false
  end.

(** A refusal: one of [es], the model and the events unchanged. *)
Definition refusal (es : list Z) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  exists e, In e es /\ rsp = efferr e /\ mo' = mo /\ evs = [].

(** The refusal bit of a step at [n] from [mo] answering [rsp]. *)
Definition refused (n : node) (mo : Model) (rsp : resp) : bool :=
  fs_refusable n mo && ret_in_errnos (fs_errs n) (eff_ret rsp).

(* ------------------------------------------------------------------------- *)
(* The may-fail node relation                                                *)
(* ------------------------------------------------------------------------- *)

(** A create arm: lps's answer is [create_res_fo]'s, or (with a free descriptor) a refusal. *)
Lemma create_res_mf : forall m fs' ent rsp mo' evs,
  create_res m fs' ent (Ok rsp mo' evs) <->
  create_res_fo m fs' ent (Ok rsp mo' evs) \/ (fd_freeb m = true /\ refusal openat_errnos m rsp mo' evs).
Proof.
  intros m fs' ent rsp mo' evs. unfold create_res, create_res_fo, fd_freeb, refusal. cbv zeta.
  destruct (fd_lookup (m_fds m) (alloc_fd (m_fds m))) as [e0|]; split.
  - intros [(e & He & E) | (Hf & _)]; [left; exists e; exact (conj He E) | discriminate Hf].
  - intros [(e & He & E) | (Hf & _)]; [left; exists e; exact (conj He E) | discriminate Hf].
  - intros [(e & He & E) | (_ & E)]; [right; split; [reflexivity|] | left; exact E].
    apply Ok_inj in E as (-> & -> & ->). exists e. repeat split; first [assumption | reflexivity].
  - intros [E | (_ & e & He & -> & -> & ->)]; [right; split; [reflexivity | exact E] | left].
    exists e. split; [exact He | reflexivity].
Qed.

Lemma or_false_r : forall (A P : Prop), A <-> A \/ (false = true /\ P).
Proof. intros A P. split; [left; assumption | intros [H | [H _]]; [exact H | discriminate H]]. Qed.

(** each write node has exactly one answer. *)
Lemma mf_writef_det : forall fd bs mo rsp1 mo1 evs1 rsp2 mo2 evs2,
  nstep (NWriteF fd bs) mo rsp1 mo1 evs1 -> nstep (NWriteF fd bs) mo rsp2 mo2 evs2 -> rsp1 = rsp2.
Proof.
  intros fd bs mo rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2. cbn [nstep] in H1, H2.
  destruct H1 as [_ H1], H2 as [_ H2]. unfold write_res in H1, H2. cbv zeta in H1, H2.
  repeat match goal with
         | H : context [match ?x with _ => _ end] |- _ => destruct x
         end;
    try contradiction; destruct H1 as [-> _], H2 as [-> _]; reflexivity.
Qed.

Lemma mf_writer_det : forall fd k mo rsp1 mo1 evs1 rsp2 mo2 evs2,
  nstep (NWriteR fd k) mo rsp1 mo1 evs1 -> nstep (NWriteR fd k) mo rsp2 mo2 evs2 -> rsp1 = rsp2.
Proof.
  intros fd k mo rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2. cbn [nstep] in H1, H2.
  destruct H1 as (_ & _ & e1 & E1 & ->), H2 as (_ & _ & e2 & E2 & ->). congruence.
Qed.

(** the refusals before the type test lie in [unlinkat_errnos]. *)
Lemma mf_before_type_in : forall r,
  ret_in_errnos unlink_before_type_errnos r = true -> ret_in_errnos unlinkat_errnos r = true.
Proof.
  intros r H. rewrite <- unlinkat_refusal_same. unfold ret_in_errnos in *. rewrite !existsb_app, H.
  cbn [orb]. apply orb_true_r.
Qed.

Lemma mf_before_type_not : forall r,
  ret_in_errnos unlinkat_errnos r = false -> ret_in_errnos unlink_before_type_errnos r = false.
Proof.
  intros r H. destruct (ret_in_errnos unlink_before_type_errnos r) eqn:E; [|reflexivity].
  rewrite (mf_before_type_in r E) in H. discriminate H.
Qed.

Theorem nstep_mf_iff : forall n mo rsp mo' evs,
  nstep n mo rsp mo' evs <->
  nstep_fo n mo rsp mo' evs \/ (fs_refusable n mo = true /\ refusal (fs_errs n) mo rsp mo' evs).
Proof.
  intros n mo rsp mo' evs.
  destruct n as [? ? | path | ? ? ? | ? | ? ? | | ? | ? | ? ? ? ? | ? ? | ? ? ? | path fl | ? ? | ? ? ? | ? | path rmdir | | ? ? ];
    try (rewrite nstep_fo_plain by reflexivity; apply or_false_r).
  - (* NOpen *)
    rewrite nstep_fo_open. cbn [nstep fs_refusable fs_errs fs_node_errnos].
    destruct (path_max <=? length path)%nat; cbn [andb negb]; [rewrite andb_false_r; apply or_false_r|].
    destruct path as [|c path']; [rewrite andb_false_r; apply or_false_r|].
    rewrite andb_true_r.
    assert (Hor : forall ent, (evs = [] /\ open_result mo ent rsp mo') <->
              (evs = [] /\ open_result_fo mo ent rsp mo') \/
              (fd_freeb mo = true /\ refusal openat_errnos mo rsp mo' evs)).
    { intros ent. unfold open_result, open_result_fo, fd_freeb, refusal. cbv zeta.
      destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))) as [e0|]; split.
      - intros [-> [(e & He & H) | (Hf & _)]]; [left; split; [reflexivity | exists e; exact (conj He H)] | discriminate Hf].
      - intros [[-> H] | [Hf _]]; [split; [reflexivity | left; exact H] | discriminate Hf].
      - intros [-> [(e & He & -> & ->) | (_ & H)]]; [right; split; [reflexivity|] | left; split; [reflexivity | exact H]].
        exists e. repeat split; first [assumption | reflexivity].
      - intros [[-> H] | (_ & e & He & -> & -> & ->)]; [split; [reflexivity | right; split; [reflexivity | exact H]] |].
        split; [reflexivity | left; exists e; repeat split; first [assumption | reflexivity]]. }
    destruct (path_eqb (c :: path') dot_path); cbn [orb].
    + rewrite Hor. destruct (fd_freeb mo); reflexivity.
    + destruct (fs_lookup (m_fs mo) (c :: path')); cbn [orb];
        [rewrite Hor; destruct (fd_freeb mo); reflexivity | rewrite andb_false_r; apply or_false_r].
  - (* NOpenF *)
    rewrite nstep_fo_openf. cbn [nstep fs_refusable fs_errs fs_node_errnos].
    unfold wcreate_res, wcreate_res_fo, wcreate_creates. cbv beta zeta.
    destruct (Z.eqb (Z.ldiff fl open_ignored_flags) excl_append_create_flags);
      [| destruct (Z.eqb (Z.ldiff fl open_ignored_flags) append_create_flags);
         [| destruct (is_excl_create (Z.ldiff fl open_ignored_flags))]];
      destruct (fs_under (m_fs mo) path); cbn [negb andb];
      try destruct (fs_lookup (m_fs mo) path); cbn [andb];
      first [ rewrite andb_false_r; apply or_false_r
            | rewrite andb_true_r; apply create_res_mf ].
  - (* one answer, so no spurious refusal and no refusal *)
    unfold nstep_fo, fs_spurious. cbn [fs_refusable fs_node_errnos].
    split.
    + intros H. left. split; [exact H|]. intros (Hr & rsp2 & mo2 & evs2 & H2 & Hr2).
      rewrite (mf_writef_det _ _ _ _ _ _ _ _ _ H H2) in Hr. congruence.
    + intros [[H _] | [Hf _]]; [exact H | discriminate Hf].
  - (* NUnlinkat *)
    rewrite nstep_fo_unlinkat. cbn [nstep fs_refusable fs_errs fs_node_errnos].
    unfold unlink_res, unlink_res_fo, refusal. cbv beta zeta.
    destruct (fs_under (m_fs mo) path); cbn [negb andb]; [apply or_false_r|].
    destruct (fs_lookup (m_fs mo) path); [|apply or_false_r].
    destruct rmdir; cbv beta iota.
    + (* AT_REMOVEDIR of a file: its refusals before the type test, or -ENOTDIR *)
      split.
      * intros [(e & He & E) | E]; [right; split; [reflexivity|] | left; exact E].
        apply Ok_inj in E as (-> & -> & ->). exists e. repeat split; first [assumption | reflexivity].
      * intros [E | (_ & e & He & -> & -> & ->)]; [right; exact E | left; exists e; split; [exact He | reflexivity]].
    + destruct (fd_names_path (m_fds mo) path); cbn [negb]; [apply or_false_r|].
      split.
      * intros [(e & He & E) | E]; [right; split; [reflexivity|] | left; exact E].
        apply Ok_inj in E as (-> & -> & ->). exists e. repeat split; first [assumption | reflexivity].
      * intros [E | (_ & e & He & -> & -> & ->)]; [right; exact E | left; exists e; split; [exact He | reflexivity]].
  - (* one answer, as NWriteF *)
    unfold nstep_fo, fs_spurious. cbn [fs_refusable fs_node_errnos].
    split.
    + intros H. left. split; [exact H|]. intros (Hr & rsp2 & mo2 & evs2 & H2 & Hr2).
      rewrite (mf_writer_det _ _ _ _ _ _ _ _ _ H H2) in Hr. congruence.
    + intros [[H _] | [Hf _]]; [exact H | discriminate Hf].
Qed.

(** At a refusable node, no forced-only answer is one of the node's injected errnos. *)
Lemma fo_refusable_noerr : forall n mo rsp mo' evs,
  fs_refusable n mo = true -> nstep_fo n mo rsp mo' evs -> ret_in_errnos (fs_errs n) (eff_ret rsp) = false.
Proof.
  intros n mo rsp mo' evs Hr Hst. destruct n; try discriminate Hr; cbn [fs_errs fs_node_errnos].
  - apply (nstep_fo_open_free path mo rsp mo' evs); [| exact Hst].
    cbn [fs_refusable] in Hr. unfold fd_freeb in Hr.
    destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))); [discriminate Hr | reflexivity].
  - apply (nstep_fo_openf_free path fl mo rsp mo' evs); [| exact Hst].
    cbn [fs_refusable] in Hr. unfold fd_freeb in Hr.
    destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))); [discriminate Hr | reflexivity].
  - (* the AT_REMOVEDIR list is a sub-list of unlinkat_errnos *)
    pose proof (nstep_fo_unlinkat_no_refusal _ _ _ _ _ _ Hst) as H0.
    destruct rmdir; [exact (mf_before_type_not _ H0) | exact H0].
Qed.

Lemma refusal_refused : forall n mo rsp mo' evs,
  fs_refusable n mo = true -> refusal (fs_errs n) mo rsp mo' evs -> refused n mo rsp = true.
Proof.
  intros n mo rsp mo' evs Hr (e & He & -> & _ & _). unfold refused. rewrite Hr. cbn [andb].
  unfold efferr, eff0. rewrite eff_ret_mkEffect. apply errno_in_errnos. exact He.
Qed.

Theorem refused_refusal : forall n mo rsp mo' evs,
  nstep n mo rsp mo' evs -> refused n mo rsp = true -> refusal (fs_errs n) mo rsp mo' evs.
Proof.
  intros n mo rsp mo' evs Hst Hd. apply nstep_mf_iff in Hst as [Hfo | [_ Hrf]]; [| exact Hrf].
  unfold refused in Hd. apply andb_prop in Hd as [Hr He].
  rewrite (fo_refusable_noerr _ _ _ _ _ Hr Hfo) in He. discriminate He.
Qed.

Theorem unrefused_fo : forall n mo rsp mo' evs,
  nstep n mo rsp mo' evs -> refused n mo rsp = false -> nstep_fo n mo rsp mo' evs.
Proof.
  intros n mo rsp mo' evs Hst Hd. apply nstep_mf_iff in Hst as [Hfo | [Hr Hrf]]; [exact Hfo|].
  rewrite (refusal_refused _ _ _ _ _ Hr Hrf) in Hd. discriminate Hd.
Qed.

(** A forced-only step carries no refusal. *)
Lemma fo_unrefused : forall n mo rsp mo' evs, nstep_fo n mo rsp mo' evs -> refused n mo rsp = false.
Proof.
  intros n mo rsp mo' evs Hst. unfold refused.
  destruct (fs_refusable n mo) eqn:Hr; [cbn [andb] | reflexivity].
  exact (fo_refusable_noerr _ _ _ _ _ Hr Hst).
Qed.

(* ------------------------------------------------------------------------- *)
(* Realizability                                                             *)
(* ------------------------------------------------------------------------- *)

(** gzio's file nodes. *)
Definition file_nodeb (n : node) : bool :=
  match n with NOpen _ | NOpenF _ _ | NUnlinkat _ _ => true | _ => false end.

Theorem refused_exists : forall n mo,
  fs_refusable n mo = true -> exists rsp mo' evs, nstep n mo rsp mo' evs /\ refused n mo rsp = true.
Proof.
  intros n mo Hr.
  (* the first errno of the node's list (for AT_REMOVEDIR, of the refusals before the type test) *)
  assert (Hin : exists e, In e (fs_errs n))
    by (destruct n; try discriminate Hr; try destruct rmdir; cbn; eexists; left; reflexivity).
  destruct Hin as (e & Hin).
  assert (Hrf : refusal (fs_errs n) mo (efferr e) mo []) by (exists e; repeat split; exact Hin).
  exists (efferr e), mo, []. split; [apply nstep_mf_iff; right; exact (conj Hr Hrf)|].
  exact (refusal_refused _ _ _ _ _ Hr Hrf).
Qed.

(** A safe file node has a forced-only step. *)
Lemma fo_exists : forall n mo,
  file_nodeb n = true -> nsafe n mo -> exists rsp mo' evs, nstep_fo n mo rsp mo' evs.
Proof.
  intros n mo Hf Hs.
  destruct n as [? ? | path | ? ? ? | ? | ? ? | | ? | ? | ? ? ? ? | ? ? | ? ? ? | path fl | ? ? | ? ? ? | ? | path rmdir | | ? ? ];
    try discriminate Hf.
  - (* NOpen *)
    setoid_rewrite nstep_fo_open.
    assert (Hres : forall ent, exists rsp mo', open_result_fo mo ent rsp mo').
    { intros ent. unfold open_result_fo. cbv zeta.
      destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))).
      - exists (efferr ENOMEM), mo, ENOMEM. split; [left; reflexivity | split; reflexivity].
      - do 2 eexists. split; reflexivity. }
    assert (Hk : forall ent, exists rsp mo' (evs : list event), evs = [] /\ open_result_fo mo ent rsp mo').
    { intros ent. destruct (Hres ent) as (rsp & mo' & H). exists rsp, mo', []. split; [reflexivity | exact H]. }
    destruct (path_max <=? length path)%nat; cbv beta iota.
    { exists (efferr ENAMETOOLONG), mo, []. split; [reflexivity | split; reflexivity]. }
    destruct path as [|c path']; cbv beta iota.
    { exists (efferr ENOENT), mo, []. split; [reflexivity | split; reflexivity]. }
    destruct (path_eqb (c :: path') dot_path); cbv beta iota; [apply Hk|].
    destruct (fs_lookup (m_fs mo) (c :: path')); cbv beta iota; [apply Hk|].
    exists (efferr ENOENT), mo, []. split; [reflexivity | split; reflexivity].
  - (* NOpenF *)
    setoid_rewrite nstep_fo_openf.
    assert (Hc : forall fs' ent, exists rsp mo' evs, create_res_fo mo fs' ent (Ok rsp mo' evs)).
    { intros fs' ent. unfold create_res_fo. cbv zeta.
      destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))).
      - exists (mkEffect (errno_ret ENOMEM) [] []), mo, [], ENOMEM. split; [left; reflexivity | reflexivity].
      - do 3 eexists. reflexivity. }
    unfold wcreate_res_fo. cbv beta zeta.
    destruct (Z.eqb (Z.ldiff fl open_ignored_flags) excl_append_create_flags);
      [| destruct (Z.eqb (Z.ldiff fl open_ignored_flags) append_create_flags);
         [| destruct (is_excl_create (Z.ldiff fl open_ignored_flags))]];
      destruct (fs_under (m_fs mo) path);
      try destruct (fs_lookup (m_fs mo) path);
      cbv beta iota;
      first [ apply Hc | do 3 eexists; reflexivity ].
  - (* a safe unlinkat is at a name no key lives under *)
    setoid_rewrite nstep_fo_unlinkat. cbn [nsafe] in Hs. destruct Hs as (_ & _ & _ & _ & Hu & Hk).
    unfold unlink_res_fo. cbv beta zeta. rewrite Hu. cbv beta iota.
    destruct (fs_lookup (m_fs mo) path); cbv beta iota; [| do 3 eexists; reflexivity].
    destruct rmdir; cbv beta iota in Hk |- *; [do 3 eexists; reflexivity|].
    rewrite Hk. cbv beta iota. do 3 eexists. reflexivity.
Qed.

Theorem unrefused_exists : forall n mo,
  file_nodeb n = true -> nsafe n mo -> exists rsp mo' evs, nstep n mo rsp mo' evs /\ refused n mo rsp = false.
Proof.
  intros n mo Hf Hs. destruct (fo_exists n mo Hf Hs) as (rsp & mo' & evs & H).
  exists rsp, mo', evs. split; [exact (nstep_fo_sub _ _ _ _ _ H) | exact (fo_unrefused _ _ _ _ _ H)].
Qed.

(* ------------------------------------------------------------------------- *)
(* E0's road (B): the machine's step at a node, with any admissible bit      *)
(* ------------------------------------------------------------------------- *)

(** A refusable node is a file node. *)
Lemma refusable_file : forall n mo, fs_refusable n mo = true -> file_nodeb n = true.
Proof. intros n mo H. destruct n; first [reflexivity | discriminate H]. Qed.

Theorem node_step_word : forall segs n ms mo b,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  (b = true -> fs_refusable n mo = true) ->
  exists rsp mo' evs, nstep n mo rsp mo' evs /\ refused n mo rsp = b
    /\ m_halted mo' = None /\ minv mo'
    /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')).
Proof.
  intros segs n ms mo b Hne Hat Hmi Hh Hs Hb.
  destruct (nonexit_node_facts segs n ms mo Hne Hat Hmi Hh Hs) as (_ & Hcpl & (rsp0 & mo0 & evs0 & H0)).
  assert (Hpick : exists rsp mo' evs, nstep n mo rsp mo' evs /\ refused n mo rsp = b).
  { destruct b.
    - destruct (refused_exists n mo (Hb eq_refl)) as (rsp & mo' & evs & H & Hr). exists rsp, mo', evs. split; assumption.
    - destruct (fs_refusable n mo) eqn:Hr.
      + exact (unrefused_exists n mo (refusable_file n mo Hr) Hs).
      + exists rsp0, mo0, evs0. split; [exact H0|]. unfold refused. rewrite Hr. reflexivity. }
  destruct Hpick as (rsp & mo' & evs & H & Hr).
  destruct (Hcpl rsp mo' evs H) as (Hh' & Hmi' & Hss).
  exists rsp, mo', evs. split; [exact H|]. split; [exact Hr|]. split; [exact Hh'|]. split; [exact Hmi'| exact Hss].
Qed.

(** And every machine step at such a node is an [nstep] step, whose refusal bit is read off its answer. *)
Theorem machine_step_node : forall segs n ms mo evs X,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
  exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs
    /\ (refused n mo rsp = true -> refusal (fs_errs n) mo rsp mo' evs).
Proof.
  intros segs n ms mo evs X Hne Hat Hmi Hh Hs Hss.
  destruct (nonexit_node_facts segs n ms mo Hne Hat Hmi Hh Hs) as (Hsnd & _ & _).
  destruct (Hsnd evs X Hss) as (rsp & mo' & -> & H).
  exists rsp, mo'. split; [reflexivity|]. split; [exact H|]. intros Hr. exact (refused_refusal _ _ _ _ _ H Hr).
Qed.
