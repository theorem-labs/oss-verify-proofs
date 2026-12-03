(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Lib/Nodes.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 442 of its 552 lines of code are new or changed and 1741 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzH/GzioNodesFO.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree ITreeFO Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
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
  (* Run.injected_table has a write arm (64, FamFs, write_errnos = [ENOMEM]), so the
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

(* unlinkat arm injects unlinkat_errnos ++ unlink_before_type_errnos ++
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
     X = SNext (mkCfg ms (with_halted (exit_code c) mo)) /\ evs = [ExitEv (exit_code c) (m_fs mo)])
  /\ sstep_cfg segs forced_only_cfg (mkCfg ms mo) [ExitEv (exit_code c) (m_fs mo)]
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
    { destruct n as [| | | | | |c| | | | | | | | | | |]; cbn [at_node] in Hat;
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
    destruct n as [| | | | | |c| | | | | | | | | | |]; try contradiction. cbn [nexit] in HX. destruct HX as [-> ->].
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
  (* unlinkat_errnos adds EOVERFLOW (Sys/Fs/Namei.v l.272) *)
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

(** [open_result] without its spurious refusals: the lowest free descriptor while there is one, an
    injected errno only when the table is full. *)
Definition open_result_fo (mo : Model) (ent : FdEntry) (eff : resp) (mo' : Model) : Prop :=
  let fd := alloc_fd (m_fds mo) in
  match fd_lookup (m_fds mo) fd with
  | None => eff = eff0 fd /\ mo' = with_fds (fd_insert (m_fds mo) fd ent) mo
  | Some _ => exists e, In e openat_errnos /\ eff = efferr e /\ mo' = mo
  end.

(** [RelSpecF.create_res] without its spurious refusals. *)
Definition create_res_fo (m : Model) (fs' : Fs.Fs) (ent : FdEntry) (o : outcome SyscallEffect) : Prop :=
  let fd := alloc_fd (m_fds m) in
  match fd_lookup (m_fds m) fd with
  | None => o = Ok (mkEffect fd [] []) (with_fds (fd_insert (m_fds m) fd ent) (with_fs fs' m)) []
  | Some _ => exists e, In e openat_errnos /\ o = Ok (mkEffect (errno_ret e) [] []) m []
  end.

(** [RelSpecF.wcreate_res] with [create_res_fo] for [create_res]. *)
Definition wcreate_res_fo (fl : Z) (p : path) (m : Model) (o : outcome SyscallEffect) : Prop :=
  let err e := o = Ok (mkEffect (errno_ret e) [] []) m [] in
  if Z.eqb fl excl_append_create_flags then
    (if fs_under (m_fs m) p then err EEXIST
     else match fs_lookup (m_fs m) p with
          | Some _ => err EEXIST
          | None => create_res_fo m (append_open_fs (m_fs m) p) (FdFileA p (Z_to_bv 64 0)) o
          end)
  else if Z.eqb fl append_create_flags then
    (if fs_under (m_fs m) p then err EISDIR
     else create_res_fo m (append_open_fs (m_fs m) p) (FdFileA p (Z_to_bv 64 0)) o)
  else if is_excl_create fl then
    (if fs_under (m_fs m) p then err EEXIST
     else match fs_lookup (m_fs m) p with
          | Some _ => err EEXIST
          | None => create_res_fo m (fs_set (m_fs m) p []) (FdFileW p (Z_to_bv 64 0)) o
          end)
  else
    (if fs_under (m_fs m) p then err EISDIR
     else create_res_fo m (fs_set (m_fs m) p []) (FdFileW p (Z_to_bv 64 0)) o).

(** [RelSpecF.unlink_res] without its spurious refusals: a removal answers 0, never an injected errno. *)
Definition unlink_res_fo (rmdir : bool) (p : path) (m : Model) (o : outcome SyscallEffect) : Prop :=
  let err e := o = Ok (mkEffect (errno_ret e) [] []) m [] in
  if fs_under (m_fs m) p then
    (* declines unlinkat of an IMPLIED directory for every flags value, as the ported
       RelSpecF.unlink_res; the linux-process-semantics model in use has no rmdir arm. *)
    o = Unmodeled
  else match fs_lookup (m_fs m) p with
       | None => err ENOENT
       | Some _ =>
           if rmdir then err ENOTDIR
           else if fd_names_path (m_fds m) p then o = Unmodeled
           else o = Ok (mkEffect (Z_to_bv 64 0) [] []) (with_fs (fs_remove (m_fs m) p) m) []
       end.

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

Lemma open_result_fo_iff : forall mo ent rsp mo' (evs : list event),
  ((evs = [] /\ open_result mo ent rsp mo') /\
   ~ (ret_in_errnos openat_errnos (eff_ret rsp) = true /\
      exists rsp2 mo2 (evs2 : list event), (evs2 = [] /\ open_result mo ent rsp2 mo2)
                            /\ ret_in_errnos openat_errnos (eff_ret rsp2) = false))
  <-> evs = [] /\ open_result_fo mo ent rsp mo'.
Proof.
  intros mo ent rsp mo' evs. unfold open_result, open_result_fo. cbv zeta.
  destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))) as [e0|] eqn:Hfd.
  - split.
    + intros [[-> [(e & He & H) | (Hfree & _)]] _]; [split; [reflexivity|exists e; exact (conj He H)] | discriminate Hfree].
    + intros [-> (e & He & H)]. split; [split; [reflexivity|left; exists e; exact (conj He H)]|].
      intros (_ & rsp2 & mo2 & evs2 & (_ & [(e2 & He2 & -> & _) | (Hfree & _)]) & Hr2); [| discriminate Hfree].
      unfold efferr, eff0 in Hr2. rewrite eff_ret_mkEffect, (errno_in_errnos _ _ He2) in Hr2. discriminate Hr2.
  - split.
    + intros [[-> [(e & He & -> & ->) | (_ & H)]] Hns]; [|split; [reflexivity|exact H]].
      exfalso. apply Hns. split; [unfold efferr, eff0; rewrite eff_ret_mkEffect; apply errno_in_errnos; exact He|].
      exists (eff0 (alloc_fd (m_fds mo))), (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent) mo), [].
      split; [split; [reflexivity|right; split; [reflexivity|split; reflexivity]]|].
      unfold eff0. rewrite eff_ret_mkEffect. apply alloc_fd_not_refusal.
    + intros [-> [-> ->]]. split; [split; [reflexivity|right; split; [reflexivity|split; reflexivity]]|].
      intros [Hr _]. unfold eff0 in Hr. rewrite eff_ret_mkEffect, alloc_fd_not_refusal in Hr. discriminate Hr.
Qed.

Lemma create_res_fo_iff : forall m fs' ent rsp mo' evs,
  (create_res m fs' ent (Ok rsp mo' evs) /\
   ~ (ret_in_errnos openat_errnos (eff_ret rsp) = true /\
      exists rsp2 mo2 evs2, create_res m fs' ent (Ok rsp2 mo2 evs2)
                            /\ ret_in_errnos openat_errnos (eff_ret rsp2) = false))
  <-> create_res_fo m fs' ent (Ok rsp mo' evs).
Proof.
  intros m fs' ent rsp mo' evs. unfold create_res, create_res_fo. cbv zeta.
  destruct (fd_lookup (m_fds m) (alloc_fd (m_fds m))) as [e0|] eqn:Hfd.
  - split.
    + intros [[(e & He & H) | (Hfree & _)] _]; [exists e; exact (conj He H) | discriminate Hfree].
    + intros (e & He & H). split; [left; exists e; exact (conj He H)|].
      intros (_ & rsp2 & mo2 & evs2 & [(e2 & He2 & H2) | (Hfree & _)] & Hr2); [| discriminate Hfree].
      apply Ok_inj in H2 as (-> & _ & _). rewrite eff_ret_mkEffect, (errno_in_errnos _ _ He2) in Hr2.
      discriminate Hr2.
  - split.
    + intros [[(e & He & H) | (_ & H)] Hns]; [|exact H].
      exfalso. apply Hns. apply Ok_inj in H as (-> & _ & _).
      split; [rewrite eff_ret_mkEffect; apply errno_in_errnos; exact He|].
      exists (mkEffect (alloc_fd (m_fds m)) [] []),
             (with_fds (fd_insert (m_fds m) (alloc_fd (m_fds m)) ent) (with_fs fs' m)), [].
      split; [right; split; reflexivity|]. rewrite eff_ret_mkEffect. apply alloc_fd_not_refusal.
    + intros H. split; [right; split; [reflexivity|exact H]|].
      intros [Hr _]. apply Ok_inj in H as (-> & _ & _). rewrite eff_ret_mkEffect, alloc_fd_not_refusal in Hr.
      discriminate Hr.
Qed.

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

(** gzio's write-create opens at [forced_only_cfg]: [wcreate_res_fo]. *)
Lemma nstep_fo_openf : forall path fl mo rsp mo' evs,
  nstep_fo (NOpenF path fl) mo rsp mo' evs <->
  wcreate_res_fo (Z.ldiff fl open_ignored_flags) path mo (Ok rsp mo' evs).
Proof.
  intros path fl mo rsp mo' evs. unfold nstep_fo, fs_spurious. cbn [fs_node_errnos nstep].
  unfold wcreate_res, wcreate_res_fo. cbv beta zeta.
  destruct (Z.eqb (Z.ldiff fl open_ignored_flags) excl_append_create_flags);
    [| destruct (Z.eqb (Z.ldiff fl open_ignored_flags) append_create_flags);
       [| destruct (is_excl_create (Z.ldiff fl open_ignored_flags))]];
    destruct (fs_under (m_fs mo) path);
    try destruct (fs_lookup (m_fs mo) path);
    cbv beta iota;
    first [ apply err_keep; reflexivity | apply create_res_fo_iff ].
Qed.

(** The read open at [forced_only_cfg]: [open_result_fo] for [open_result]. *)
Lemma nstep_fo_open : forall path mo rsp mo' evs,
  nstep_fo (NOpen path) mo rsp mo' evs <->
  evs = [] /\
  if (path_max <=? length path)%nat then rsp = efferr ENAMETOOLONG /\ mo' = mo
  else match path with
       | [] => rsp = efferr ENOENT /\ mo' = mo
       | _ => if path_eqb path dot_path then open_result_fo mo FdDir rsp mo'
              else match fs_lookup (m_fs mo) path with
                   | None => rsp = efferr ENOENT /\ mo' = mo
                   | Some _ => open_result_fo mo (FdFile path (Z_to_bv 64 0)) rsp mo'
                   end
       end.
Proof.
  intros path mo rsp mo' evs. unfold nstep_fo, fs_spurious. cbn [fs_node_errnos nstep].
  assert (Hk : forall E, ret_in_errnos openat_errnos (errno_ret E) = false ->
            ((evs = [] /\ rsp = efferr E /\ mo' = mo) /\
             ~ (ret_in_errnos openat_errnos (eff_ret rsp) = true /\
                exists rsp2 mo2 (evs2 : list event), (evs2 = [] /\ rsp2 = efferr E /\ mo2 = mo)
                                      /\ ret_in_errnos openat_errnos (eff_ret rsp2) = false))
            <-> (evs = [] /\ rsp = efferr E /\ mo' = mo)).
  { intros E HE.
    apply (fo_keep_iff openat_errnos (fun rsp2 mo2 evs2 => evs2 = [] /\ rsp2 = efferr E /\ mo2 = mo)).
    intros rsp2 mo2 evs2 (_ & -> & _). exact HE. }
  destruct (path_max <=? length path)%nat; cbv beta iota; [apply Hk; reflexivity|].
  destruct path as [|c path']; cbv beta iota; [apply Hk; reflexivity|].
  destruct (path_eqb (c :: path') dot_path); cbv beta iota; [apply open_result_fo_iff|].
  destruct (fs_lookup (m_fs mo) (c :: path')); cbv beta iota; [apply open_result_fo_iff | apply Hk; reflexivity].
Qed.

(** With a free descriptor, no open at [forced_only_cfg] answers one of openat's injected errnos: mkstemp's
    open creates its file (or the state forces -EEXIST / -EISDIR). *)
Lemma nstep_fo_openf_free : forall path fl mo rsp mo' evs,
  fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  nstep_fo (NOpenF path fl) mo rsp mo' evs -> ret_in_errnos openat_errnos (eff_ret rsp) = false.
Proof.
  intros path fl mo rsp mo' evs Hfree H. apply nstep_fo_openf in H.
  unfold wcreate_res_fo, create_res_fo in H. cbv beta zeta in H. rewrite Hfree in H.
  assert (Hok : forall r m', Ok rsp mo' evs = Ok (mkEffect r [] []) m' [] -> eff_ret rsp = r).
  { intros r m' E. apply Ok_inj in E as (-> & _ & _). reflexivity. }
  destruct (Z.eqb (Z.ldiff fl open_ignored_flags) excl_append_create_flags);
    [| destruct (Z.eqb (Z.ldiff fl open_ignored_flags) append_create_flags);
       [| destruct (is_excl_create (Z.ldiff fl open_ignored_flags))]];
    destruct (fs_under (m_fs mo) path);
    try destruct (fs_lookup (m_fs mo) path);
    cbv beta iota in H;
    rewrite (Hok _ _ H); first [ reflexivity | apply alloc_fd_not_refusal ].
Qed.

Lemma nstep_fo_open_free : forall path mo rsp mo' evs,
  fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  nstep_fo (NOpen path) mo rsp mo' evs -> ret_in_errnos openat_errnos (eff_ret rsp) = false.
Proof.
  intros path mo rsp mo' evs Hfree H. apply nstep_fo_open in H as [_ H].
  unfold open_result_fo in H. cbv zeta in H. rewrite Hfree in H.
  destruct (path_max <=? length path)%nat; [destruct H as [-> _]; reflexivity|].
  destruct path as [|c path']; cbv beta iota in H; [destruct H as [-> _]; reflexivity|].
  destruct (path_eqb (c :: path') dot_path);
    [| destruct (fs_lookup (m_fs mo) (c :: path')); [| destruct H as [-> _]; reflexivity]];
    cbv beta iota in H;
    destruct H as [-> _]; unfold eff0; rewrite eff_ret_mkEffect; apply alloc_fd_not_refusal.
Qed.

(** unlinkat at [forced_only_cfg]: [unlink_res_fo]. *)
Lemma nstep_fo_unlinkat : forall path rmdir mo rsp mo' evs,
  nstep_fo (NUnlinkat path rmdir) mo rsp mo' evs <-> unlink_res_fo rmdir path mo (Ok rsp mo' evs).
Proof.
  intros path rmdir mo rsp mo' evs. unfold nstep_fo, fs_spurious. cbn [fs_node_errnos nstep].
  unfold unlink_res, unlink_res_fo. cbv beta zeta.
  destruct (fs_under (m_fs mo) path);
    [ idtac
    | destruct (fs_lookup (m_fs mo) path); [ destruct rmdir; [| destruct (fd_names_path (m_fds mo) path)] | ] ];
    cbv beta iota;
    first
      [ apply err_keep; reflexivity
      | (* declined: no answer either side *)
        split; [intros [H _]; exact H | intros H; discriminate H]
      | (* rmdir of a file: -ENOTDIR; refusals before the type test drop *)
        split;
        [ intros [[(e & He & E) | E] Hns]; [| exact E];
          exfalso; apply Hns; apply Ok_inj in E as (-> & _ & _);
          assert (He' : In e unlinkat_errnos)
            by (unfold unlink_before_type_errnos in He; unfold unlinkat_errnos; cbn in He |- *; intuition);
          split; [rewrite eff_ret_mkEffect; apply errno_in_errnos; exact He'|];
          exists (mkEffect (errno_ret ENOTDIR) [] []), mo, [];
          split; [right; reflexivity | reflexivity]
        | intros E; split; [right; exact E|]; intros [Ht _];
          apply Ok_inj in E as (-> & _ & _); vm_compute in Ht; discriminate Ht ]
      | (* the plain removal: its injected errnos drop beside the 0 *)
        split;
        [ intros [[(e & He & E) | E] Hns]; [| exact E];
          exfalso; apply Hns; apply Ok_inj in E as (-> & _ & _);
          split; [rewrite eff_ret_mkEffect; apply errno_in_errnos; exact He|];
          exists (mkEffect (Z_to_bv 64 0) [] []), (with_fs (fs_remove (m_fs mo) path) mo), [];
          split; [right; reflexivity | reflexivity]
        | intros E; split; [right; exact E|]; intros [Ht _];
          apply Ok_inj in E as (-> & _ & _); vm_compute in Ht; discriminate Ht ] ].
Qed.

(** No unlinkat at [forced_only_cfg] answers one of its injected errnos. *)
Lemma nstep_fo_unlinkat_no_refusal : forall path rmdir mo rsp mo' evs,
  nstep_fo (NUnlinkat path rmdir) mo rsp mo' evs -> ret_in_errnos unlinkat_errnos (eff_ret rsp) = false.
Proof.
  intros path rmdir mo rsp mo' evs H. apply nstep_fo_unlinkat in H.
  unfold unlink_res_fo in H. cbv beta zeta in H.
  destruct (fs_under (m_fs mo) path);
    [ idtac
    | destruct (fs_lookup (m_fs mo) path); [ destruct rmdir; [| destruct (fd_names_path (m_fds mo) path)] | ] ];
    cbv beta iota in H;
    first [ discriminate H
          | destruct H as [H | H]; apply Ok_inj in H as (-> & _ & _); reflexivity
          | apply Ok_inj in H as (-> & _ & _); reflexivity ].
Qed.
