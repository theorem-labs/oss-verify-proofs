(** * GzH.GzioNodesFO — gzio's syscall nodes at the forced-only configuration (lps-gzio-model, 2026-10-20).

    gzio's halts rows are graded at [Run.forced_only_cfg]: no failure family may fail unless the state
    forces it.  [Lib.Nodes.nodes_sound_fo] proves the node relation sound at [FOCore.alloc_forced_cfg]
    (memory forced-only, the file system may-fail), so its [nstep] keeps openat's and unlinkat's injected
    errnos ([openat_errnos], [unlinkat_errnos]) beside the answers they refuse.  This file proves the
    same theorem at [forced_only_cfg], beside the old one, which does not move:

    - [nstep_fo] is [nstep] less the outcomes the filter drops.  On [NOpen], [NOpenF] and [NUnlinkat]
      (gzio's two arms of [Run.injected_table] in family [FamFs]) that is an answer which is one of the
      arm's injected errnos while the node also admits an answer which is not: [Run.spurious_refusal_cfg]
      read on the node relation.  Every other node is filtered alike at both configurations (memory is
      forced-only in both; nothing else gzio issues injects), so [nstep_fo] is [nstep] there.
    - [nodes_sound_forced] is [nodes_sound_fo] at [forced_only_cfg] over [nstep_fo], with the same
      [at_node], [nexit], [minv] and [nsafe].  Its proof reads no node body: the filter moves between
      the spec and the node relation through each node's unfiltered [node_facts].
    - The filtered bodies ([open_result_fo], [create_res_fo], [wcreate_res_fo], [unlink_res_fo]) and their
      characterisations: with a free descriptor the opens answer no injected errno (mkstemp's open
      creates its file), with the table full they answer only those, and unlinkat never answers one.
    - [nstep_fo] is a sub-relation of [nstep], so every for-all fact about [nstep] holds of it
      ([tsafe_fo_of], [leaves_unreachable_m_fo_of], [nstep_eff0_fo]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree ITreeFO Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The filtered node relation                                                *)
(* ------------------------------------------------------------------------- *)

(** The injected errnos of the file-system nodes' arms ([Run.injected_table]: openat 56 and unlinkat 35,
    both [FamFs]); [None] for every other node. *)
Definition fs_node_errnos (n : node) : option (list Z) :=
  match n with
  | NOpen _ | NOpenF _ _ => Some openat_errnos
  | NUnlinkat _ _ => Some unlinkat_errnos
  (* mmap-port move297: c0dd863a's Run.injected_table has a write arm (64, FamFs, write_errnos = [ENOMEM]), so the
     two write nodes are file-system nodes too: forced-only filters their spurious ENOMEM, alloc-forced keeps it. *)
  | NWriteF _ _ | NWriteR _ _ => Some write_errnos
  | _ => None
  end.

(** [rsp] is a refusal of the file-system node [n] at [mo] while [n] admits an answer that is not one. *)
Definition fs_spurious (n : node) (mo : Model) (rsp : resp) : Prop :=
  match fs_node_errnos n with
  | Some es =>
      ret_in_errnos es (eff_ret rsp) = true /\
      exists rsp2 mo2 evs2, nstep n mo rsp2 mo2 evs2 /\ ret_in_errnos es (eff_ret rsp2) = false
  | None => False
  end.

Definition nstep_fo (n : node) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  nstep n mo rsp mo' evs /\ ~ fs_spurious n mo rsp.

Lemma nstep_fo_sub : forall n mo rsp mo' evs, nstep_fo n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs [H _]. exact H. Qed.

Lemma nstep_fo_plain : forall n mo rsp mo' evs,
  fs_node_errnos n = None -> nstep_fo n mo rsp mo' evs <-> nstep n mo rsp mo' evs.
Proof.
  intros n mo rsp mo' evs Hes. unfold nstep_fo, fs_spurious. rewrite Hes. tauto.
Qed.

(* ------------------------------------------------------------------------- *)
(* The kit over a configuration and a node relation                          *)
(* ------------------------------------------------------------------------- *)

Lemma spurious_refusal_cfg_congr : forall cfg1 cfg2 i m eff,
  injected_family_off cfg1 i = injected_family_off cfg2 i ->
  spurious_refusal_cfg cfg1 i m eff <-> spurious_refusal_cfg cfg2 i m eff.
Proof. intros cfg1 cfg2 i m eff E. unfold spurious_refusal_cfg. rewrite E. reflexivity. Qed.

Section Generic.
Variable segs : list Segment.

(** [Lib.Nodes.node_facts_fo] over a configuration [cfg] and a node relation [ns]. *)
Definition node_facts_c (cfg : SpuriousCfg) (ns : node -> Model -> resp -> Model -> list event -> Prop)
    (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) ->
     ~ spurious_refusal_cfg cfg (sys_input segs ms x8) mo eff -> ns n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, ns n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)
                  /\ ~ spurious_refusal_cfg cfg (sys_input segs ms x8) mo eff) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> m_halted mo' = None) /\
  (forall rsp mo' evs, ns n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

(** [Lib.Nodes.node_kit_cfg], proof for proof, over [cfg] and [ns]. *)
Lemma node_kit_c : forall cfg ns ms mo n,
  node_facts_c cfg ns ms mo n -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs cfg (mkCfg ms mo) evs X ->
     exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ ns n mo rsp mo' evs)
  /\ (forall rsp mo' evs, ns n mo rsp mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')))
  /\ (exists rsp mo' evs, ns n mo rsp mo' evs).
Proof.
  intros cfg ns ms mo n (x8 & Hsvc & Hc & Hs & Hnu & Hh0 & Hpres) Hh. split; [|split].
  - intros evs X Hst. destruct (sstep_cfg_svc_inv segs _ _ _ _ _ _ Hsvc Hst)
      as [(eff & mo' & mo'' & Hsp & Hns & Hh' & Hmat & ->)
         |[(eff & mo' & evs0 & Hsp & Hns & Hh' & Hmat & -> & ->)
         |[(eff & mo' & evs0 & code & Hsp & Hh' & Hk' & -> & ->)
         |[(eff & mo' & evs0 & sig & Hsp & Hk' & -> & ->)
         | (Hsp & -> & ->)]]]].
    + pose proof (Hc _ _ _ Hsp Hns) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. inversion Hmat; subst.
      exists (strip eff), mo''. split; [reflexivity| exact Hn].
    + exfalso. pose proof (Hc _ _ _ Hsp Hns) as Hn. destruct (Hpres _ _ _ Hn) as [_ Hminv'].
      rewrite (materialize_model_accesses_no_lazy _ _ (minv_lazy _ Hminv')) in Hmat. discriminate.
    + exfalso. pose proof (Hh0 _ _ _ Hsp) as Hh''. congruence.
    + exfalso. pose proof (Hh0 _ _ _ Hsp) as Hh''. exact (killed_not_running _ _ Hk' Hh'').
    + exfalso. exact (Hnu Hsp).
  - intros rsp mo' evs Hn. destruct (Hpres _ _ _ Hn) as [Hh' Hminv']. split; [exact Hh'|]. split; [exact Hminv'|].
    destruct (Hs _ _ _ Hn) as (eff & <- & Hsp & Hns). rewrite nret_strip.
    eapply sstep_cfg_syscall; [exact Hh | exact Hsvc | exact Hsp | exact Hns | exact Hh' |].
    apply materialize_model_accesses_no_lazy. exact (minv_lazy _ Hminv').
  - pose proof (receptive (sys_input segs ms x8) mo) as Hr.
    destruct (syscall_spec_witness (sys_input segs ms x8) mo) as [eff mo' evs|] eqn:E.
    + destruct (nonspurious_outcome_exists cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hs2 & Hns2).
      exists (strip eff2), mo2, evs2. exact (Hc _ _ _ Hs2 Hns2).
    + exfalso. exact (Hnu Hr).
Qed.

(** A node that is not a file-system node, whose syscall the two configurations filter alike, keeps its
    facts: [nstep_fo] is [nstep] there. *)
Lemma node_facts_c_of_fo : forall ms mo n,
  fs_node_errnos n = None ->
  (forall x8, ms_svc_pending ms = Some x8 ->
     injected_family_off forced_only_cfg (sys_input segs ms x8)
     = injected_family_off alloc_forced_cfg (sys_input segs ms x8)) ->
  node_facts_fo segs ms mo n -> node_facts_c forced_only_cfg nstep_fo ms mo n.
Proof.
  intros ms mo n Hes Hfam (x8 & Hsvc & Hsnd & Hcpl & Hnu & Hh0 & Hpres).
  pose proof (fun eff => spurious_refusal_cfg_congr forced_only_cfg alloc_forced_cfg
                           (sys_input segs ms x8) mo eff (Hfam x8 Hsvc)) as Hiff.
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hc Hns. apply (nstep_fo_plain n mo _ mo' evs Hes). apply (Hsnd _ _ _ Hc).
    intros Hsp. apply Hns. apply (Hiff eff). exact Hsp.
  - intros rsp mo' evs Hn. apply (nstep_fo_plain n mo rsp mo' evs Hes) in Hn.
    destruct (Hcpl _ _ _ Hn) as (eff & Hst & Hc & Hns).
    exists eff. split; [exact Hst|]. split; [exact Hc|].
    intros Hsp. apply Hns. apply (Hiff eff). exact Hsp.
  - exact Hnu.
  - exact Hh0.
  - intros rsp mo' evs Hn. exact (Hpres rsp mo' evs (proj1 (nstep_fo_plain n mo rsp mo' evs Hes) Hn)).
Qed.

(** A file-system node: the spec's filter at [forced_only_cfg] and [fs_spurious] are the same test, read
    through the node's unfiltered facts in each direction. *)
Lemma node_facts_c_fs : forall ms mo n x8 es,
  ms_svc_pending ms = Some x8 ->
  fs_node_errnos n = Some es ->
  injected_family_off forced_only_cfg (sys_input segs ms x8) = true ->
  (forall r, refusal_b (sys_input segs ms x8) mo r = ret_in_errnos es r) ->
  node_facts segs ms mo n -> node_facts_c forced_only_cfg nstep_fo ms mo n.
Proof.
  intros ms mo n x8 es Hsvc Hes Hoff Href (x8' & Hsvc' & Hsnd & Hcpl & Hnu & Hpres).
  rewrite Hsvc in Hsvc'. injection Hsvc' as <-.
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hc Hns. split; [exact (Hsnd _ _ _ Hc)|].
    unfold fs_spurious. rewrite Hes. intros (Hr & rsp2 & mo2 & evs2 & H2 & Hr2). apply Hns.
    destruct (Hcpl _ _ _ H2) as (eff2 & <- & Hc2).
    split; [exact Hoff|]. split; [rewrite Href; exact Hr|].
    exists eff2, mo2, evs2. split; [exact Hc2|]. rewrite Href. exact Hr2.
  - intros rsp mo' evs [Hn Hnsp]. destruct (Hcpl _ _ _ Hn) as (eff & <- & Hc).
    exists eff. split; [reflexivity|]. split; [exact Hc|].
    intros (_ & Hr & eff2 & mo2 & evs2 & Hc2 & Hr2). apply Hnsp. unfold fs_spurious. rewrite Hes.
    split; [rewrite <- Href; exact Hr|].
    exists (strip eff2), mo2, evs2. split; [exact (Hsnd _ _ _ Hc2)|]. rewrite <- Href. exact Hr2.
  - exact Hnu.
  - intros eff mo' evs Hc. exact (proj1 (Hpres _ _ _ (Hsnd _ _ _ Hc))).
  - intros rsp mo' evs [Hn _]. exact (Hpres _ _ _ Hn).
Qed.

(* mmap-port move297: c0dd863a's unlinkat arm injects unlinkat_errnos ++ unlink_before_type_errnos ++
   unlink_before_slashes_errnos (Run.injected_table); both extra lists lie inside unlinkat_errnos (Sys/Fs/Namei.v),
   so the refusal test is the same boolean. *)
Lemma unlinkat_refusal_same : forall r,
  ret_in_errnos (unlinkat_errnos ++ unlink_before_type_errnos ++ unlink_before_slashes_errnos) r
  = ret_in_errnos unlinkat_errnos r.
Proof.
  intros r. unfold ret_in_errnos, unlinkat_errnos, unlink_before_type_errnos, unlink_before_slashes_errnos.
  cbn [existsb app].
  destruct (bv_eqb r (errno_ret ENOMEM)), (bv_eqb r (errno_ret EACCES)), (bv_eqb r (errno_ret EPERM)),
           (bv_eqb r (errno_ret EROFS)), (bv_eqb r (errno_ret EBUSY)), (bv_eqb r (errno_ret EOVERFLOW));
    reflexivity.
Qed.

(** The file-system nodes' syscalls are filtered at [forced_only_cfg], each by its own arm's errnos. *)
Lemma fs_node_family : forall n ms x8 es,
  at_node segs n ms -> ms_svc_pending ms = Some x8 -> fs_node_errnos n = Some es ->
  injected_family_off forced_only_cfg (sys_input segs ms x8) = true /\
  forall mo r, refusal_b (sys_input segs ms x8) mo r = ret_in_errnos es r.
Proof.
  intros n ms x8 es Hat Hsvc Hes.
  destruct n; cbn [fs_node_errnos] in Hes; try discriminate Hes; injection Hes as <-;
    cbn [at_node] in Hat; rewrite (proj1 Hat) in Hsvc; injection Hsvc as <-;
    (split; [reflexivity | intros mo r;
      first [ reflexivity
            | (transitivity (ret_in_errnos (unlinkat_errnos ++ unlink_before_type_errnos
                                             ++ unlink_before_slashes_errnos) r);
               [reflexivity | apply unlinkat_refusal_same]) ] ]).
Qed.

(** Every other node but the exit is filtered alike at both configurations: its syscall injects nothing,
    or it is an allocation, which both configurations read as forced-only. *)
Lemma plain_node_family : forall n ms x8,
  match n with NExit _ => False | _ => True end -> fs_node_errnos n = None ->
  at_node segs n ms -> ms_svc_pending ms = Some x8 ->
  injected_family_off forced_only_cfg (sys_input segs ms x8)
  = injected_family_off alloc_forced_cfg (sys_input segs ms x8).
Proof.
  intros n ms x8 Hne Hes Hat Hsvc. unfold injected_family_off. rewrite in_sysno_si.
  destruct n; try contradiction; try discriminate Hes; cbn [at_node] in Hat;
    first [ rewrite (proj1 Hat) in Hsvc | rewrite Hat in Hsvc ]; injection Hsvc as <-; reflexivity.
Qed.

Lemma all_facts_forced : forall n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  node_facts_c forced_only_cfg nstep_fo ms mo n.
Proof.
  intros n ms mo Hne Hat Hminv Hh Hsafe.
  destruct (fs_node_errnos n) as [es|] eqn:Hes.
  - assert (Hf : node_facts segs ms mo n).
    { destruct n; cbn [fs_node_errnos] in Hes; try discriminate Hes;
        [apply open_facts | apply openf_facts | apply writef_facts | apply unlinkat_facts | apply writer_facts];
        assumption. }
    pose proof Hf as (x8 & Hsvc & _).
    destruct (fs_node_family n ms x8 es Hat Hsvc Hes) as [Hoff Href].
    exact (node_facts_c_fs ms mo n x8 es Hsvc Hes Hoff (Href mo) Hf).
  - apply (node_facts_c_of_fo ms mo n Hes).
    + intros x8 Hsvc. exact (plain_node_family n ms x8 Hne Hes Hat Hsvc).
    + exact (all_facts segs n ms mo Hne Hat Hminv Hh Hsafe).
Qed.

Lemma exit_node_facts_forced : forall ms mo c,
  at_node segs (NExit c) ms -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs forced_only_cfg (mkCfg ms mo) evs X ->
     X = SNext (mkCfg ms (with_halted (exit_code c) mo)) /\ evs = [ExitEv (exit_code c) (fs_observe (m_fs mo))])
  /\ sstep_cfg segs forced_only_cfg (mkCfg ms mo) [ExitEv (exit_code c) (fs_observe (m_fs mo))]
       (SNext (mkCfg ms (with_halted (exit_code c) mo))).
Proof.
  intros ms mo c Hat Hh.
  assert (Hx : exists x8, ms_svc_pending ms = Some x8).
  { destruct (proj1 Hat) as [H|H]; eexists; exact H. }
  destruct Hx as [x8 Hsvc].
  apply (exit_kit_cfg segs forced_only_cfg ms mo x8 (exit_code c) Hsvc Hh).
  exact (exit_char segs ms mo c x8 Hat Hsvc).
Qed.

Lemma nonexit_node_facts_forced : forall n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  (forall evs X, sstep_cfg segs forced_only_cfg (mkCfg ms mo) evs X ->
     exists eff mo', X = SNext (mkCfg (nret ms eff) mo') /\ nstep_fo n mo eff mo' evs)
  /\ (forall eff mo' evs, nstep_fo n mo eff mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs forced_only_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms eff) mo')))
  /\ (exists eff mo' evs, nstep_fo n mo eff mo' evs).
Proof.
  intros n ms mo Hne Hat Hminv Hh Hsafe.
  exact (node_kit_c forced_only_cfg nstep_fo ms mo n (all_facts_forced n ms mo Hne Hat Hminv Hh Hsafe) Hh).
Qed.

End Generic.

(** The node relation less its spurious file-system refusals is sound and complete for the filtered step
    relation at [forced_only_cfg], gzio's halts configuration; [Lib.Nodes.nodes_sound_fo] is the same at
    [alloc_forced_cfg] over [nstep]. *)
Theorem nodes_sound_forced : forall segs,
  node_sound_cfg forced_only_cfg node segs (at_node segs) nstep_fo nexit minv nsafe.
Proof.
  intros segs. constructor.
  -
    intros mo Hminv. exact (minv_lazy mo Hminv).
  -
    intros n ms Hat.
    assert (Hx : exists x8, ms_svc_pending ms = Some x8).
    { destruct n as [| | | | | |c| | | | | | | | | | | | | |]; cbn [at_node] in Hat;
        first [ destruct Hat as [[H|H] _]; eexists; exact H
              | destruct Hat as [H _]; eexists; exact H
              | eexists; exact Hat ]. }
    destruct Hx as [x8 ->]. discriminate.
  -
    intros n ms mo evs X Hat Hh Hminv Hsafe Hst.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + destruct (exit_node_facts_forced segs ms mo c Hat Hh) as [Hc _]. destruct (Hc _ _ Hst) as [-> ->].
      right. eexists _, _. split; [reflexivity|]. split; [split; reflexivity| reflexivity].
    + destruct (nonexit_node_facts_forced segs n ms mo Hne Hat Hminv Hh Hsafe) as (Hc & _ & _).
      left. exact (Hc _ _ Hst).
  -
    intros n ms mo rsp mo' evs Hat Hh Hminv Hsafe HP.
    assert (Hne : match n with NExit _ => False | _ => True end)
      by (destruct n; first [exact I | destruct HP as [HP _]; destruct HP]).
    destruct (nonexit_node_facts_forced segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & Hs & _).
    exact (Hs _ _ _ HP).
  -
    intros n ms mo code mo' Hat Hh Hminv Hsafe HX.
    destruct n as [| | | | | |c| | | | | | | | | | | | | |]; try contradiction. cbn [nexit] in HX. destruct HX as [-> ->].
    split; [reflexivity|]. exact (proj2 (exit_node_facts_forced segs ms mo c Hat Hh)).
  -
    intros n ms mo Hat Hh Hminv Hsafe.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + right. eexists _, _. split; reflexivity.
    + destruct (nonexit_node_facts_forced segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & _ & Hp).
      left. exact Hp.
Qed.

(* ------------------------------------------------------------------------- *)
(* For-all facts about [nstep] hold of [nstep_fo]                            *)
(* ------------------------------------------------------------------------- *)

Lemma tpath_fo_sub : forall {R} (t : itree node R) mo tr r mo',
  tpath nstep_fo t mo tr r mo' -> tpath nstep t mo tr r mo'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo tr r mo' H; cbn [tpath] in H |- *.
  - exact H.
  - destruct H as (rsp & mo1 & evs & tr' & Hst & Hp & ->).
    exists rsp, mo1, evs, tr'. split; [exact (nstep_fo_sub _ _ _ _ _ Hst)|]. split; [exact (IH _ _ _ _ _ Hp)|reflexivity].
  - destruct H as [bs Hp]. exists bs. exact (IH _ _ _ _ _ Hp).
Qed.

Lemma tsafe_fo_of : forall {R} (t : itree node R) mo, tsafe nstep nsafe t mo -> tsafe nstep_fo nsafe t mo.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo H; cbn [tsafe] in H |- *.
  - exact I.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH.
    exact (Hk _ _ _ (nstep_fo_sub _ _ _ _ _ Hst)).
  - intros bs. apply IH. exact (H bs).
Qed.

Lemma leaves_unreachable_m_fo_of : forall {R} (t : itree node R) mo,
  leaves_unreachable_m nstep t mo -> leaves_unreachable_m nstep_fo t mo.
Proof. intros R t mo H tr r mo' Hp. exact (H tr r mo' (tpath_fo_sub t mo tr r mo' Hp)). Qed.

(** Every fact of the shape "each answer the node admits ..." (the decoders' totality in [Lib.Decode], the
    drivers' case splits) transfers as is. *)
Lemma nstep_fo_forall : forall n mo (P : resp -> Model -> list event -> Prop),
  (forall rsp mo' evs, nstep n mo rsp mo' evs -> P rsp mo' evs) ->
  forall rsp mo' evs, nstep_fo n mo rsp mo' evs -> P rsp mo' evs.
Proof. intros n mo P H rsp mo' evs Hn. exact (H _ _ _ (nstep_fo_sub _ _ _ _ _ Hn)). Qed.

Lemma nstep_eff0_fo : forall n mo rsp mo' evs, file_node n -> nstep_fo n mo rsp mo' evs -> exists r, rsp = eff0 r.
Proof. intros n mo rsp mo' evs Hn H. exact (nstep_eff0 n mo rsp mo' evs Hn (nstep_fo_sub _ _ _ _ _ H)). Qed.

(* ------------------------------------------------------------------------- *)
(* The filtered bodies                                                       *)
(* ------------------------------------------------------------------------- *)

Lemma errno_ret_unsigned : forall e, 1 <= e <= 4095 -> bv_unsigned (errno_ret e) = 2^64 - e.
Proof.
  intros e He. unfold errno_ret. rewrite unsigned_lit_wrap.
  replace (- e) with ((2^64 - e) + (-1) * 2^64) by ring. rewrite Z.mod_add by lia.
  apply Z.mod_small. lia.
Qed.

(** A small value is none of the injected errnos. *)
Lemma small_not_in_errnos : forall es r,
  (forall e, In e es -> 1 <= e <= 4095) -> bv_unsigned r <= 4096 -> ret_in_errnos es r = false.
Proof.
  intros es r Hes Hr. unfold ret_in_errnos. apply Bool.not_true_iff_false. intros H.
  apply existsb_exists in H as (e & Hin & He). unfold bv_eqb in He. apply Z.eqb_eq in He.
  pose proof (Hes e Hin) as He'. rewrite (errno_ret_unsigned e He') in He. lia.
Qed.

Lemma openat_errnos_range : forall e, In e openat_errnos -> 1 <= e <= 4095.
Proof.
  intros e He. unfold openat_errnos, ENOMEM, EACCES, EMFILE, ENFILE in He.
  repeat (destruct He as [<- | He]; [lia|]). destruct He.
Qed.

Lemma unlinkat_errnos_range : forall e, In e unlinkat_errnos -> 1 <= e <= 4095.
Proof.
  (* mmap-port move297: c0dd863a's unlinkat_errnos adds EOVERFLOW (Sys/Fs/Namei.v l.272) *)
  intros e He. unfold unlinkat_errnos, ENOMEM, EACCES, EPERM, EROFS, EBUSY, EOVERFLOW in He.
  repeat (destruct He as [<- | He]; [lia|]). destruct He.
Qed.

Lemma errno_in_errnos : forall es e, In e es -> ret_in_errnos es (errno_ret e) = true.
Proof.
  intros es e He. unfold ret_in_errnos. apply existsb_exists. exists e. split; [exact He|].
  unfold bv_eqb. apply Z.eqb_refl.
Qed.

(** The descriptor an open mints, when the table has room, is none of openat's injected errnos. *)
Lemma alloc_fd_not_refusal : forall mo, ret_in_errnos openat_errnos (alloc_fd (m_fds mo)) = false.
Proof.
  intros mo. apply small_not_in_errnos; [exact openat_errnos_range | apply alloc_fd_le].
Qed.

(* ------------------------------------------------------------------------- *)
(* The file nodes at the forced-only configuration on #2049                  *)
(* ------------------------------------------------------------------------- *)

(**          h1 (#2049 port): the c0dd863a bodies [open_result_fo], [create_res_fo], [wcreate_res_fo] and
    [unlink_res_fo] and their characterisations ([open_result_fo_iff], [create_res_fo_iff], [nstep_fo_open],
    [nstep_fo_openf], [nstep_fo_unlinkat]) read the old path-keyed file system and go with it.  What stays, on
    the #2049 relations ([OpenShort.orel0x], [RelSpecF.orel], [RelSpecF.urel]): a SAFE file node admits an answer
    that is none of its arm's injected errnos, so the filter drops every injected errno it would answer
    ([nstep_fo_open_free], [nstep_fo_openf_free], [nstep_fo_unlinkat_no_refusal], each now with the node's
    [nsafe] as premise). *)

Lemma eff_ret_mkEffect : forall r ws zs, eff_ret (mkEffect r ws zs) = r.
Proof. reflexivity. Qed.

(** The filter keeps a body none of whose answers is an injected errno. *)
Lemma fo_keep_iff : forall es (P : resp -> Model -> list event -> Prop) rsp mo' evs,
  (forall rsp2 mo2 evs2, P rsp2 mo2 evs2 -> ret_in_errnos es (eff_ret rsp2) = false) ->
  (P rsp mo' evs /\ ~ (ret_in_errnos es (eff_ret rsp) = true /\
                      exists rsp2 mo2 evs2, P rsp2 mo2 evs2 /\ ret_in_errnos es (eff_ret rsp2) = false))
  <-> P rsp mo' evs.
Proof.
  intros es P rsp mo' evs Hall. split; [tauto|]. intros Hp. split; [exact Hp|].
  intros [Ht _]. rewrite (Hall _ _ _ Hp) in Ht. discriminate Ht.
Qed.

(** ... and a body with no answer. *)
Lemma fo_none_iff : forall es (P : resp -> Model -> list event -> Prop) rsp mo' evs,
  (forall rsp2 mo2 evs2, ~ P rsp2 mo2 evs2) ->
  (P rsp mo' evs /\ ~ (ret_in_errnos es (eff_ret rsp) = true /\
                      exists rsp2 mo2 evs2, P rsp2 mo2 evs2 /\ ret_in_errnos es (eff_ret rsp2) = false))
  <-> P rsp mo' evs.
Proof. intros es P rsp mo' evs Hn. split; [tauto|]. intros Hp. exfalso. exact (Hn _ _ _ Hp). Qed.

Lemma ok_not_unmodeled : forall (rsp : SyscallEffect) mo' evs, Ok rsp mo' evs <> Unmodeled.
Proof. intros rsp mo' evs H. discriminate H. Qed.

Lemma err_keep : forall es e mo rsp mo' evs,
  ret_in_errnos es (errno_ret e) = false ->
  (Ok rsp mo' evs = Ok (mkEffect (errno_ret e) [] []) mo [] /\
   ~ (ret_in_errnos es (eff_ret rsp) = true /\
      exists rsp2 mo2 evs2, Ok rsp2 mo2 evs2 = Ok (mkEffect (errno_ret e) [] []) mo []
                            /\ ret_in_errnos es (eff_ret rsp2) = false))
  <-> Ok rsp mo' evs = Ok (mkEffect (errno_ret e) [] []) mo [].
Proof.
  intros es e mo rsp mo' evs Hr.
  apply (fo_keep_iff es (fun rsp2 mo2 evs2 => Ok rsp2 mo2 evs2 = Ok (mkEffect (errno_ret e) [] []) mo [])).
  intros rsp2 mo2 evs2 H. apply Ok_inj in H as (-> & _ & _). rewrite eff_ret_mkEffect. exact Hr.
Qed.

(** The filter drops every injected errno of a file node that also admits an answer which is not one. *)
Lemma fo_no_refusal : forall n mo es rsp mo' evs,
  fs_node_errnos n = Some es ->
  (exists rsp2 mo2 evs2, nstep n mo rsp2 mo2 evs2 /\ ret_in_errnos es (eff_ret rsp2) = false) ->
  nstep_fo n mo rsp mo' evs -> ret_in_errnos es (eff_ret rsp) = false.
Proof.
  intros n mo es rsp mo' evs Hes Hx [_ Hns]. unfold fs_spurious in Hns. rewrite Hes in Hns.
  destruct (ret_in_errnos es (eff_ret rsp)) eqn:E; [|reflexivity]. exfalso. apply Hns. split; [reflexivity| exact Hx].
Qed.

Lemma free_fd_lookup : forall mo, lowest_fd_none (m_fds mo) = false ->
  fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None.
Proof. intros mo H. unfold lowest_fd_none in H. destruct (fd_lookup _ _); [discriminate H| reflexivity]. Qed.

Lemma open_ok_plain : forall mo ent unpin, fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  exists rsp2 mo2, open_ok_rel mo ent unpin rsp2 mo2 /\ ret_in_errnos openat_errnos (eff_ret rsp2) = false.
Proof.
  intros mo ent unpin Hlk. do 2 eexists. split; [right; split; [exact Hlk| split; reflexivity]|].
  rewrite eff_ret_mkEffect. apply alloc_fd_not_refusal.
Qed.

Lemma err_plain : forall (es : list Z) e (mo : Model), ret_in_errnos es (errno_ret e) = false ->
  exists (rsp2 : SyscallEffect) (mo2 : Model), (rsp2 = efferr_r e /\ mo2 = mo) /\ ret_in_errnos es (eff_ret rsp2) = false.
Proof. intros es e mo H. exists (efferr_r e), mo. split; [split; reflexivity| exact H]. Qed.

(** A safe read-word open admits an answer none of openat's injected errnos is. *)
Lemma open_has_plain_answer : forall path mo, nsafe (NOpen path) mo ->
  exists rsp2 mo2, orel0x path mo rsp2 mo2 /\ ret_in_errnos openat_errnos (eff_ret rsp2) = false.
Proof.
  intros path mo Hs. cbn [nsafe] in Hs.
  destruct (orel0x_cases path) as [(Hne & Hl) | Hsh].
  - destruct Hs as [[Hs|Hs] | (_ & _ & _ & Hm & Hfree)]; [congruence| lia|].
    pose proof (free_fd_lookup mo Hfree) as Hlk.
    assert (Hres : exists rsp2 mo2, resolved_rel mo (ores_of 0 mo path) rsp2 mo2
                                    /\ ret_in_errnos openat_errnos (eff_ret rsp2) = false).
    { revert Hm. destruct (ores_of 0 mo path) as [k e| | | | | |];
        [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
        cbn [res_modeled resolved_rel]; intros Hm; try contradiction;
        first [ exact (open_ok_plain mo _ _ Hlk) | apply err_plain; vm_compute; reflexivity ]. }
    destruct Hres as (rsp2 & mo2 & Hr & Hn). exists rsp2, mo2. split; [|exact Hn].
    apply (proj2 (orel0x_plain path mo rsp2 mo2 Hne Hl)). right. exact Hr.
  - destruct Hsh as [-> | Hl].
    + exists (efferr_r ENOENT), mo. split; [|vm_compute; reflexivity].
      change (oshort ENOENT mo (efferr_r ENOENT) mo). split; [left; reflexivity| reflexivity].
    + exists (efferr_r ENAMETOOLONG), mo. split; [|vm_compute; reflexivity].
      unfold orel0x. replace (path_max <=? length path)%nat with true by (symmetry; apply Nat.leb_le; exact Hl).
      split; [left; reflexivity| reflexivity].
Qed.

Lemma nstep_fo_open_free : forall path mo rsp mo' evs,
  nsafe (NOpen path) mo ->
  nstep_fo (NOpen path) mo rsp mo' evs -> ret_in_errnos openat_errnos (eff_ret rsp) = false.
Proof.
  intros path mo rsp mo' evs Hs H. refine (fo_no_refusal (NOpen path) mo openat_errnos rsp mo' evs eq_refl _ H).
  destruct (open_has_plain_answer path mo Hs) as (rsp2 & mo2 & Hr & Hn). exists rsp2, mo2, []. split; [|exact Hn].
  cbn [nstep]. split; [reflexivity| exact Hr].
Qed.

(** A safe write-create open admits an answer none of openat's injected errnos is. *)
Lemma openf_has_plain_answer : forall path fl mo, nsafe (NOpenF path fl) mo ->
  exists rsp2 mo2, orel (Z.ldiff fl open_ignored_flags) path mo rsp2 mo2
                   /\ ret_in_errnos openat_errnos (eff_ret rsp2) = false.
Proof.
  intros path fl mo Hs. cbn [nsafe] in Hs.
  destruct Hs as (_ & Hwc & _ & _ & _ & Hsafe & Hfree).
  pose proof (free_fd_lookup mo Hfree) as Hlk.
  set (w := Z.ldiff fl open_ignored_flags) in *.
  assert (Hw0 : Z.eqb w 0 = false).
  { destruct (Z.eqb w 0) eqn:E; [|reflexivity]. apply Z.eqb_eq in E. rewrite E in Hwc.
    vm_compute in Hwc. discriminate Hwc. }
  assert (Hres : exists rsp2 mo2, create_arm_rel (wc_app w) (wc_excl w) mo (ores_of w mo path) rsp2 mo2
                                  /\ ret_in_errnos openat_errnos (eff_ret rsp2) = false).
  { revert Hsafe. destruct (ores_of w mo path) as [k e| | | | | |];
      [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      cbn [ores_safe create_arm_rel]; intros Hsafe; try contradiction;
      destruct (wc_app w), (wc_excl w); cbv beta iota zeta;
      first [ apply err_plain; vm_compute; reflexivity
            | (do 2 eexists; split; [right; split; [exact Hlk| split; reflexivity]|];
               rewrite eff_ret_mkEffect; apply alloc_fd_not_refusal)
            | (do 2 eexists; split; [unfold txt_rel, wr_ok_rel; right; right; split; [exact Hlk| split; reflexivity]|];
               rewrite eff_ret_mkEffect; apply alloc_fd_not_refusal) ]. }
  destruct Hres as (rsp2 & mo2 & Hr & Hn). exists rsp2, mo2. split; [|exact Hn].
  right. unfold oarm_rel. rewrite Hw0. exact Hr.
Qed.

Lemma nstep_fo_openf_free : forall path fl mo rsp mo' evs,
  nsafe (NOpenF path fl) mo ->
  nstep_fo (NOpenF path fl) mo rsp mo' evs -> ret_in_errnos openat_errnos (eff_ret rsp) = false.
Proof.
  intros path fl mo rsp mo' evs Hs H.
  refine (fo_no_refusal (NOpenF path fl) mo openat_errnos rsp mo' evs eq_refl _ H).
  destruct (openf_has_plain_answer path fl mo Hs) as (rsp2 & mo2 & Hr & Hn). exists rsp2, mo2, []. split; [|exact Hn].
  cbn [nstep wcreate_res]. split; [reflexivity| exact Hr].
Qed.

(** A safe unlinkat admits an answer none of its injected errnos is. *)
Lemma unlink_has_plain_answer : forall path mo, nsafe (NUnlinkat path false) mo ->
  exists rsp2 mo2, urel path mo rsp2 mo2 /\ ret_in_errnos unlinkat_errnos (eff_ret rsp2) = false.
Proof.
  intros path mo Hs. cbn [nsafe] in Hs. destruct Hs as (_ & _ & _ & Hm). revert Hm. unfold urel.
  destruct (ures_of mo path) as [[r lk] ts]. intros Hm. cbv beta iota in Hm |- *.
  assert (Hres : exists rsp2 mo2, unlink_arm_rel mo r lk ts rsp2 mo2
                                  /\ ret_in_errnos unlinkat_errnos (eff_ret rsp2) = false).
  { destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      cbn [ures_modeled] in Hm; try contradiction; destruct lk; destruct ts;
      cbn [unlink_arm_rel unlink_nonnorm_errno]; cbv beta iota zeta;
      first [ (do 2 eexists; split; [split; reflexivity| vm_compute; reflexivity])
            | (do 2 eexists; split; [right; split; reflexivity| vm_compute; reflexivity]) ]. }
  destruct Hres as (rsp2 & mo2 & Hr & Hn). exists rsp2, mo2. split; [right; exact Hr| exact Hn].
Qed.

(** No safe unlinkat at [forced_only_cfg] answers one of its injected errnos. *)
Lemma nstep_fo_unlinkat_no_refusal : forall path rmdir mo rsp mo' evs,
  nsafe (NUnlinkat path rmdir) mo ->
  nstep_fo (NUnlinkat path rmdir) mo rsp mo' evs -> ret_in_errnos unlinkat_errnos (eff_ret rsp) = false.
Proof.
  intros path rmdir mo rsp mo' evs Hs H.
  assert (Hr0 : rmdir = false) by (cbn [nsafe] in Hs; exact (proj1 Hs)). subst rmdir.
  refine (fo_no_refusal (NUnlinkat path false) mo unlinkat_errnos rsp mo' evs eq_refl _ H).
  destruct (unlink_has_plain_answer path mo Hs) as (rsp2 & mo2 & Hr & Hn). exists rsp2, mo2, []. split; [|exact Hn].
  cbn [nstep unlink_res]. split; [reflexivity| exact Hr].
Qed.
