(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Lib.NodesRt — Lib/Nodes' node relation with the open of a long name (#2049 edition,          ,           ).

    The harness opens a name the input gives, of any length.  Lib/Nodes' NOpen ([open_rel], the #2049 open of a
    one-component name) needs a name below PATH_MAX; on lps #2049 every dirref name ("." and "..") is already a
    directory open there, so the old override for those names is gone.  What stays is the long name: a name of
    PATH_MAX bytes or more without a NUL in its first PATH_MAX bytes answers -ENAMETOOLONG ([getname]'s fetch) or
    the injected -ENOMEM of [getname_refusals], and changes nothing.  [nstep_rt] / [nsafe_rt] are Lib/Nodes'
    relation and safety except at a long NOpen name; their soundness at the zlib re-issue's configuration is
    [nodes_sound_fo_rt] (Lib/Nodes' facts for every other node and for a short name; [open_long_facts] for a long
    one).  Nothing in Lib/Nodes moves. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File DPath.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITreeFO.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.RelSpec
  ubsan_halts.Lib.Nodes.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

(** The node relation: Lib/Nodes' [nstep], except that NOpen of a name of PATH_MAX bytes or more is the refusal
    of the name fetch. *)
Definition nstep_rt (n : node) (mo : Model) (eff : resp) (mo' : Model) (evs : list event) : Prop :=
  match n with
  | NOpen path =>
      if (path_max <=? length path)%nat
      then evs = [] /\ mo' = mo /\ (eff = efferr ENAMETOOLONG \/ eff = efferr ENOMEM)
      else nstep (NOpen path) mo eff mo' evs
  | _ => nstep n mo eff mo' evs
  end.

(** Safety: Lib/Nodes' [nsafe], except that a long NOpen name is always safe. *)
Definition nsafe_rt (n : node) (mo : Model) : Prop :=
  match n with
  | NOpen path => if (path_max <=? length path)%nat then True else nsafe (NOpen path) mo
  | _ => nsafe n mo
  end.

Lemma enomem_ne_toolong : errno_ret ENOMEM <> errno_ret ENAMETOOLONG.
Proof. intros H. apply (f_equal bv_unsigned) in H. vm_compute in H. discriminate H. Qed.

(** Facts about a fetch that finds no NUL in PATH_MAX bytes.  Each rewrites in its goal, never in a hypothesis
    it has just unfolded: [unfold X in H; rewrite Hc in H] costs about 30 s at Qed here (kernel conversion). *)
Lemma walk_reached_long : forall md i m pathp,
  read_cstr (in_mem i) pathp = CstrTooLong -> walk_reached md i m pathp = None.
Proof. intros md i m pathp H. unfold walk_reached. rewrite H. reflexivity. Qed.

Lemma body_long : forall i m dirfd pathp flags o, read_cstr (in_mem i) pathp = CstrTooLong ->
  (openat_body_spec i m dirfd pathp flags i m o <-> err_ret ENAMETOOLONG i m o).
Proof. intros i m dirfd pathp flags o H. unfold openat_body_spec. rewrite H. reflexivity. Qed.

Lemma with_copyins_ret_ne : forall R1 R2 e1 e2, errno_ret e1 <> errno_ret e2 ->
  with_copyins R1 (mkEffect (errno_ret e1) [] []) <> with_copyins R2 (mkEffect (errno_ret e2) [] []).
Proof. intros R1 R2 e1 e2 Hne H. apply Hne. exact (f_equal eff_ret H). Qed.

(** The open of a name with no NUL in its first PATH_MAX bytes, at the v5 flag words. *)
Section OpenLong.
  Variables (dirfd pathp flags : word) (i : SyscallInput) (m : Model).
  Hypotheses (Hfl : open_v5_flags flags) (Hc : read_cstr (in_mem i) pathp = CstrTooLong).

  Lemma long_core : forall o,
    openat_core_spec dirfd pathp flags i m o <-> o = Ok (mkEffect (errno_ret ENAMETOOLONG) [] []) m [].
  Proof using dirfd pathp flags i m Hfl Hc.
    intros o. destruct (open_v5_flags_shape _ Hfl) as (Hmod & _ & _).
    assert (Hf : openat_name_fetched i pathp = false) by (unfold openat_name_fetched; rewrite Hc; reflexivity).
    unfold openat_core_spec. split; intros H.
    - apply bind_input_model in H. rewrite Hmod, Hf in H. cbn [negb andb] in H.
      unfold walk_refusals in H. cbv beta in H. destruct H as [H | (_ & es & e & Hw & _)].
      + apply (body_long _ _ _ _ _ _ Hc) in H. apply err_ret_outcome in H. exact H.
      + rewrite (walk_reached_long _ _ _ _ Hc) in Hw. discriminate Hw.
    - apply bind_input_model. rewrite Hmod, Hf. cbn [negb andb]. unfold walk_refusals. cbv beta. left.
      unfold openat_body_spec. rewrite Hc. apply err_ret_outcome. exact H.
  Qed.

  Lemma long_sound : forall eff m' evs, openat_spec dirfd pathp flags i m (Ok eff m' evs) ->
    evs = [] /\ m' = m /\ (strip eff = efferr ENAMETOOLONG \/ strip eff = efferr ENOMEM).
  Proof using dirfd pathp flags i m Hfl Hc.
    intros eff m' evs H. unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H.
    unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & He & Ho & _)].
    - apply record_copyins_iff in H. destruct H as (ce & Hce & ->). apply long_core in Hce.
      apply Ok_inj in Hce as (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|]. left.
      rewrite strip_with_copyins. reflexivity.
    - apply Ok_inj in Ho as (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|]. right.
      cbn [In getname_errnos] in He. destruct He as [<- | []]. rewrite strip_with_copyins. reflexivity.
  Qed.

  Lemma long_complete_toolong : openat_spec dirfd pathp flags i m
    (Ok (with_copyins ([(pathp, cstr_access_len_aux (in_mem i) pathp path_max)] ++ [])
                      (mkEffect (errno_ret ENAMETOOLONG) [] [])) m []).
  Proof using dirfd pathp flags i m Hfl Hc.
    unfold openat_spec. apply bind_input_iff. cbv beta. unfold getname_refusals. left.
    apply record_copyins_iff. unfold after_copyins. exists (mkEffect (errno_ret ENAMETOOLONG) [] []). split.
    - apply long_core. reflexivity.
    - reflexivity.
  Qed.

  Lemma long_complete_nomem : openat_spec dirfd pathp flags i m
    (Ok (with_copyins [] (mkEffect (errno_ret ENOMEM) [] [])) m []).
  Proof using dirfd pathp flags i m Hfl Hc.
    unfold openat_spec. apply bind_input_iff. cbv beta. unfold getname_refusals. right. split.
    - intros H. apply record_copyins_iff in H. cbn [after_copyins] in H. apply long_core in H. discriminate H.
    - exists [], ENOMEM. split; [unfold getname_alloc_reads; apply in_eq|].
      (* never [left] here: the kernel then unfolds [In] over [getname_recopies] of the unknown memory, ~30 s *)
      split; [cbn [In getname_errnos]; left; reflexivity|]. split; [reflexivity|].
      intros m1 evs1 H. apply record_copyins_iff in H. destruct H as (ce & Hce & Heq).
      apply long_core in Hce. apply Ok_inj in Hce as (-> & _ & _).
      exact (with_copyins_ret_ne _ _ _ _ enomem_ne_toolong Heq).
  Qed.

  Lemma long_modeled : ~ openat_spec dirfd pathp flags i m Unmodeled.
  Proof using dirfd pathp flags i m Hfl Hc.
    intros H. unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H. unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & _ & Ho & _)]; [|discriminate Ho].
    apply record_copyins_iff in H. cbn [after_copyins] in H. apply long_core in H. discriminate H.
  Qed.
End OpenLong.

Section Generic.
Variable segs : list Segment.

Definition node_facts_rt (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> nstep_rt n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep_rt n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall rsp mo' evs, nstep_rt n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

Definition node_facts_fo_rt (ms : machine_state) (mo : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) ->
     ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff -> nstep_rt n mo (strip eff) mo' evs) /\
  (forall rsp mo' evs, nstep_rt n mo rsp mo' evs ->
      exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs)
                  /\ ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff) /\
  (~ syscall_spec (sys_input segs ms x8) mo Unmodeled) /\
  (forall eff mo' evs, syscall_spec (sys_input segs ms x8) mo (Ok eff mo' evs) -> m_halted mo' = None) /\
  (forall rsp mo' evs, nstep_rt n mo rsp mo' evs -> m_halted mo' = None /\ minv mo').

(** Lib/Nodes' [node_kit_cfg], at [nstep_rt]. *)
Lemma node_kit_cfg_rt : forall ms mo n,
  node_facts_fo_rt ms mo n -> m_halted mo = None ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep_rt n mo rsp mo' evs)
  /\ (forall rsp mo' evs, nstep_rt n mo rsp mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')))
  /\ (exists rsp mo' evs, nstep_rt n mo rsp mo' evs).
Proof.
  intros ms mo n (x8 & Hsvc & Hc & Hs & Hnu & Hh0 & Hpres) Hh. split; [|split].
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
    + destruct (nonspurious_outcome_exists alloc_forced_cfg _ _ _ _ _ Hr) as (eff2 & mo2 & evs2 & Hs2 & Hns2).
      exists (strip eff2), mo2, evs2. exact (Hc _ _ _ Hs2 Hns2).
    + exfalso. exact (Hnu Hr).
Qed.

(** Lib/Nodes' [node_facts_fo_of_node_facts], at [nstep_rt]. *)
Lemma node_facts_fo_rt_of_rt : forall ms mo n,
  (forall x8, ms_svc_pending ms = Some x8 -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = false) ->
  node_facts_rt ms mo n -> node_facts_fo_rt ms mo n.
Proof.
  intros ms mo n Hon (x8 & Hsvc & Hsnd & Hcpl & Hnu & Hpres).
  pose proof (Hon x8 Hsvc) as Hoff.
  exists x8. split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hc _. exact (Hsnd _ _ _ Hc).
  - intros rsp mo' evs HP. destruct (Hcpl _ _ _ HP) as (eff & Hst & Hc).
    exists eff. split; [exact Hst|]. split; [exact Hc|]. apply spurious_refusal_family_on. exact Hoff.
  - exact Hnu.
  - intros eff mo' evs Hc. exact (proj1 (Hpres _ _ _ (Hsnd _ _ _ Hc))).
  - exact Hpres.
Qed.

(** Away from NOpen the two relations are one: Lib/Nodes' facts are this file's. *)
Lemma fo_rt_of_fo : forall ms mo n, match n with NOpen _ => False | _ => True end ->
  node_facts_fo segs ms mo n -> node_facts_fo_rt ms mo n.
Proof. intros ms mo n Hn H. destruct n; try contradiction; exact H. Qed.

(** Lib/Nodes' [facts_det], at [nstep_rt]. *)
Lemma facts_det_rt : forall ms mo n x8 E mo1 evs1,
  ms_svc_pending ms = Some x8 ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o <-> o = Ok E mo1 evs1) ->
  (forall rsp mo' evs, nstep_rt n mo rsp mo' evs <-> (rsp = strip E /\ mo' = mo1 /\ evs = evs1)) ->
  m_halted mo1 = None -> minv mo1 ->
  node_facts_rt ms mo n.
Proof.
  intros ms mo n x8 E mo1 evs1 Hsvc Hchar Hn Hh1 Hm1. exists x8. split; [exact Hsvc|]. split; [|split; [|split]].
  - intros eff mo' evs Hsp. apply Hchar in Hsp. apply Ok_inj in Hsp as (-> & -> & ->). apply Hn. repeat split; reflexivity.
  - intros rsp mo' evs Hns. apply Hn in Hns as (-> & -> & ->). exists E. split; [reflexivity|]. apply Hchar. reflexivity.
  - intros Hsp. apply Hchar in Hsp. discriminate Hsp.
  - intros rsp mo' evs Hns. apply Hn in Hns as (-> & -> & ->). auto.
Qed.

(** NOpen at [nstep_rt]: Lib/Nodes' [open_facts] for a name below PATH_MAX; the fetch refusal for a longer one. *)
Lemma open_facts_rt : forall ms mo path,
  at_node segs (NOpen path) ms -> minv mo -> m_halted mo = None -> nsafe_rt (NOpen path) mo ->
  node_facts_rt ms mo (NOpen path).
Proof.
  intros ms mo path Hat Hminv Hh Hsafe.
  destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hshort].
  - assert (Hb : (path_max <=? length path)%nat = true) by (apply Nat.leb_le; exact Hlong).
    destruct Hat as (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo).
    pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
    set (i := sys_input segs ms (Z_to_bv 64 56)).
    assert (Hsp : forall o, syscall_spec i mo o <-> openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) i mo o).
    { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
      rewrite AT_FDCWD32_eq. reflexivity. }
    assert (Hmem : in_mem i = ms_read_byte ms) by reflexivity.
    rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp.
    assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrTooLong).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_toolong_bytes_in path_max path); [exact Hlong|exact Hnz| |].
      - intros _. unfold TASK_SIZE. lia.
      - apply bytes_in_app in Hin as [Hin _]. exact Hin. }
    exists (Z_to_bv 64 56). split; [exact Hsvc|]. split; [|split; [|split]].
    + intros eff mo' evs H. apply Hsp in H. destruct (long_sound _ _ _ _ _ Hfl Hc _ _ _ H) as (-> & -> & Hr).
      cbn [nstep_rt]. rewrite Hb. cbv beta iota. split; [reflexivity|]. split; [reflexivity|]. exact Hr.
    + intros rsp mo' evs H. cbn [nstep_rt] in H. rewrite Hb in H. cbv beta iota in H.
      destruct H as (-> & -> & [-> | ->]).
      * eexists. split; [|apply Hsp; exact (long_complete_toolong _ _ _ _ mo Hfl Hc)]. reflexivity.
      * eexists. split; [|apply Hsp; exact (long_complete_nomem _ _ _ _ mo Hfl Hc)]. reflexivity.
    + intros H. apply Hsp in H. exact (long_modeled _ _ _ _ _ Hfl Hc H).
    + intros rsp mo' evs H. cbn [nstep_rt] in H. rewrite Hb in H. cbv beta iota in H.
      destruct H as (_ & -> & _). split; [exact Hh|exact Hminv].
  - assert (Hb : (path_max <=? length path)%nat = false) by (apply Nat.leb_gt; lia).
    assert (Hs : nsafe (NOpen path) mo) by (cbn [nsafe_rt] in Hsafe; rewrite Hb in Hsafe; exact Hsafe).
    destruct (open_facts segs ms mo path Hat Hminv Hh Hs) as (x8 & Hsvc & Hc & Hcp & Hnu & Hpres).
    exists x8. split; [exact Hsvc|]. cbn [nstep_rt]. rewrite Hb. exact (conj Hc (conj Hcp (conj Hnu Hpres))).
Qed.

(** Every node but NExit: its facts at the re-issue's configuration ([all_facts] off NOpen). *)
Lemma all_facts_rt : forall n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe_rt n mo -> node_facts_fo_rt ms mo n.
Proof.
  intros n ms mo Hne Hat Hminv Hh Hsafe.
  (* 21 branches here and in nodes_sound_fo_rt (#2049 Lib/Nodes: the donor's eight gzio / madvise nodes after
     NMprotect, then NFstat and NGetcwd last;          ) *)
  destruct n as [| path | | | | | | | | | | | | | | | | | | | |].
  2: { apply node_facts_fo_rt_of_rt; [| exact (open_facts_rt ms mo path Hat Hminv Hh Hsafe)].
       intros x8 Hsvc. exact (nonalloc_family_on segs (NOpen path) ms x8 I Hat Hsvc). }
  all: apply fo_rt_of_fo; [exact I|]; eapply all_facts; eassumption.
Qed.

Lemma nonexit_node_facts_rt : forall n ms mo,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe_rt n mo ->
  (forall evs X, sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
     exists eff mo', X = SNext (mkCfg (nret ms eff) mo') /\ nstep_rt n mo eff mo' evs)
  /\ (forall eff mo' evs, nstep_rt n mo eff mo' evs ->
        m_halted mo' = None /\ minv mo'
        /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms eff) mo')))
  /\ (exists eff mo' evs, nstep_rt n mo eff mo' evs).
Proof.
  intros n ms mo Hne Hat Hminv Hh Hsafe.
  exact (node_kit_cfg_rt ms mo n (all_facts_rt n ms mo Hne Hat Hminv Hh Hsafe) Hh).
Qed.

End Generic.

(** Lib/Nodes' [nodes_sound_fo], at [nstep_rt] / [nsafe_rt]. *)
Theorem nodes_sound_fo_rt : forall segs,
  node_sound_cfg alloc_forced_cfg node segs (at_node segs) nstep_rt nexit minv nsafe_rt.
Proof.
  intros segs. constructor.
  - intros mo Hminv. exact (minv_lazy mo Hminv).
  - intros n ms Hat.
    assert (Hx : exists x8, ms_svc_pending ms = Some x8).
    { destruct n as [| | | | | |c| | | | | | | | | | | | | | |]; cbn [at_node] in Hat;
        first [ destruct Hat as [[H|H] _]; eexists; exact H
              | destruct Hat as [H _]; eexists; exact H
              | eexists; exact Hat ]. }
    destruct Hx as [x8 ->]. discriminate.
  - intros n ms mo evs X Hat Hh Hminv Hsafe Hst.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + destruct (exit_node_facts_fo segs ms mo c Hat Hh) as [Hc _]. destruct (Hc _ _ Hst) as [-> ->].
      right. eexists _, _. split; [reflexivity|]. split; [split; reflexivity| reflexivity].
    + destruct (nonexit_node_facts_rt segs n ms mo Hne Hat Hminv Hh Hsafe) as (Hc & _ & _). left. exact (Hc _ _ Hst).
  - intros n ms mo rsp mo' evs Hat Hh Hminv Hsafe HP.
    assert (Hne : match n with NExit _ => False | _ => True end) by (destruct n; first [exact I | destruct HP]).
    destruct (nonexit_node_facts_rt segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & Hs & _). exact (Hs _ _ _ HP).
  - intros n ms mo code mo' Hat Hh Hminv Hsafe HX.
    destruct n as [| | | | | |c| | | | | | | | | | | | | | |]; try contradiction. cbn [nexit] in HX. destruct HX as [-> ->].
    split; [reflexivity|]. exact (proj2 (exit_node_facts_fo segs ms mo c Hat Hh)).
  - intros n ms mo Hat Hh Hminv Hsafe.
    assert (Hcase : (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end).
    { destruct n; first [left; eexists; reflexivity | right; exact I]. }
    destruct Hcase as [[c ->] | Hne].
    + right. eexists _, _. split; reflexivity.
    + destruct (nonexit_node_facts_rt segs n ms mo Hne Hat Hminv Hh Hsafe) as (_ & _ & Hp). left. exact Hp.
Qed.
