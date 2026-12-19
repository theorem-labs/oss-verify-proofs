(** * MgEq.MgPDNodes — gzio's GzEq/PDNodes with errno words (       , 2026-11-03; S5 P2)

    GzEq/PDNodes (learnings-courier, 2026-10-21; md5 4e2d7ffc) over MgEq/MgPDW's word logic ([rword]) and MgEq's
    refusable nodes (MgRefuse / MgNodesMF), word for word but for the imports and one dropped lemma.
    The no-ENOMEM fact a step may assume is [no_enomemG] (submission 5's [no_enomem]: an mmap that is not
    MAP_FIXED, and an mprotect, answer no errno); [PnG] is [Pn no_enomemG].
    - A node that is not a file node ([MgNodesMF.file_nodeb]) is not refusable, so its step reads no letter ([wbit]
      is True) and keeps the word ([wrest_plain]); its facts are submission 5's.
    - PDNodes' [stepW_open] (gzio's driver open, a bool letter) is not ported: minigzip's opens are S5's file
      fields.  The driver's open facts are the errno answers of the read open ([open_errno_in]: each is one of
      MgRefuse's [node_errs_c]) and that the lowest free descriptor is no errno ([alloc_fd_not_efferr]).
    - PDNodes' [stepG_read_file] / [stepG_read_dir] are not ported (this lps's read has R1's EINVAL arm). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgPDW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** Submission 5's no-ENOMEM fact at a node. *)
Definition no_enomemG (n : node) (mo : Model) : Prop :=
  match n with
  | NMmap _ _ _ flags => Z.land flags MAP_FIXED_Z = 0%Z ->
      forall rsp mo' evs, nstep n mo rsp mo' evs -> errno_of (eff_ret rsp) = None
  | NMprotect _ _ _ => forall rsp mo' evs, nstep n mo rsp mo' evs -> errno_of (eff_ret rsp) = None
  | _ => True
  end.

Notation PnG := (Pn no_enomemG).
Notation stepG := (stepW no_enomemG).

Definition ans_ok (n : node) (rsp : resp) : Prop :=
  match n with
  | NMmap _ _ _ flags => Z.land flags MAP_FIXED_Z = 0%Z -> errno_of (eff_ret rsp) = None
  | NMprotect _ _ _ => errno_of (eff_ret rsp) = None
  | _ => True
  end.

Lemma ans_ok_of_no_enomem : forall n mo rsp mo' evs, no_enomemG n mo -> nstep n mo rsp mo' evs -> ans_ok n rsp.
Proof.
  intros n mo rsp mo' evs Hn Hst. destruct n; cbn in *; try exact I.
  - intros Hf. exact (Hn Hf _ _ _ Hst).
  - exact (Hn _ _ _ Hst).
Qed.

Lemma stepG_ans_ok : forall n mo w rsp mo' evs, stepG n mo w rsp mo' evs -> ans_ok n rsp.
Proof. intros n mo w rsp mo' evs ((_ & Hn & _) & Hst & _). eapply ans_ok_of_no_enomem; eassumption. Qed.

(** lps's model invariant and halting flag along a tree that is safe at [nsafe] and [no_enomemG]. *)
Lemma tsafe_PnG : forall {R} (t : itree node R) mo,
  tsafe nstep nsafe t mo -> tsafe nstep no_enomemG t mo -> minv mo -> m_halted mo = None -> tsafe nstep PnG t mo.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo H1 H2 Hmi Hh; cbn in *; [exact I| |].
  - destruct H1 as [Hs1 Hk1]. destruct H2 as [Hs2 Hk2].
    split; [split; [exact Hs1| split; [exact Hs2| split; assumption]]|].
    intros rsp mo' evs Hst. destruct (minv_preserved n mo rsp mo' evs Hmi Hh Hs1 Hst) as [Hh' Hmi'].
    apply IH; eauto.
  - intros bs. apply IH; auto.
Qed.

(* ------------------------------------------------------------------------- *)
(* Nodes that read no bit                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma plain_refusable : forall n mo, file_nodeb n = false -> fs_refusable n mo = false.
Proof.
  intros n mo H. destruct (fs_refusable n mo) eqn:E; [|reflexivity].
  rewrite (refusable_file n mo E) in H. discriminate H.
Qed.

Lemma wrest_plain : forall n mo w, file_nodeb n = false -> wrest n mo w = w.
Proof. intros n mo w H. unfold wrest. rewrite (plain_refusable n mo H). reflexivity. Qed.

Definition is_mm (n : node) : Prop :=
  match n with NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ => True | _ => False end.

Lemma errno_of_efferr : forall e, 1 <= e <= 4095 -> errno_of (eff_ret (efferr e)) = Some e.
Proof. intros e He. unfold efferr, eff0. cbn [eff_ret]. apply errno_of_errno_ret. exact He. Qed.

(* ------------------------------------------------------------------------- *)
(* The Hoare rules for one node                                              *)
(* ------------------------------------------------------------------------- *)

Lemma msysW_node {St A} X n (dec : resp -> option A) (P : assnW (St:=St)) (Q : A -> assnW) :
  match n with NExit _ => False | _ => True end ->
  (forall s mo w tr rsp mo' evs a, P s mo w tr -> stepG n mo w rsp mo' evs -> dec rsp = Some a ->
     Q a s mo' (wrest n mo w) (tr ++ evs)) ->
  mspecW no_enomemG X P (msys n dec) Q.
Proof.
  intros Hn Hk. apply mspecW_sys. intros s mo w tr HP. split.
  - intros code mo' Hex. destruct n; try contradiction; destruct Hex.
  - intros rsp mo' evs a Hst Hd. exact (Hk s mo w tr rsp mo' evs a HP Hst Hd).
Qed.

(** The same at a node that reads no bit: the word goes on unchanged. *)
Lemma msysW_plain {St A} X n (dec : resp -> option A) (P : assnW (St:=St)) (Q : A -> assnW) :
  match n with NExit _ => False | _ => True end -> file_nodeb n = false ->
  (forall s mo w tr rsp mo' evs a, P s mo w tr -> stepG n mo w rsp mo' evs -> dec rsp = Some a ->
     Q a s mo' w (tr ++ evs)) ->
  mspecW no_enomemG X P (msys n dec) Q.
Proof.
  intros Hn Hf Hk. apply msysW_node; [exact Hn|].
  intros s mo w tr rsp mo' evs a HP Hst Hd. rewrite (wrest_plain n mo w Hf). exact (Hk s mo w tr rsp mo' evs a HP Hst Hd).
Qed.

Lemma msysW_exit {St A} X c (P : assnW (St:=St)) (Q : A -> assnW) :
  (forall s mo w tr, P s mo w tr -> X (tr ++ [ExitEv (exit_code c) (fs_observe (m_fs mo))])) ->
  mspecW no_enomemG X P (msys (NExit c) (fun _ => @None A)) Q.
Proof.
  intros H. apply mspecW_sys. intros s mo w tr HP. split.
  - intros code mo' (-> & ->). rewrite m_fs_with_halted. exact (H s mo w tr HP).
  - intros rsp mo' evs a _ Hd. discriminate Hd.
Qed.

(* ------------------------------------------------------------------------- *)
(* What a step does                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma stepG_mm : forall n mo w rsp mo' evs, is_mm n -> stepG n mo w rsp mo' evs ->
  evs = [] /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ ans_ok n rsp.
Proof.
  intros n mo w rsp mo' evs Hn Hst. pose proof (stepG_ans_ok _ _ _ _ _ _ Hst) as Hok.
  destruct Hst as ((Hs & _) & Hst & _).
  assert (Hn' : match n with NBrk _ | NMunmap _ _ | NMprotect _ _ _ => True
             | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false | _ => False end).
  { destruct n; try exact I; try contradiction. cbn [nsafe] in Hs. eapply mmap_safe_noreserve. exact (proj1 Hs). }
  destruct (nstep_mm_vm_only n mo rsp mo' evs Hn' Hst) as ((Hfd & Hfs & _) & -> & _). auto.
Qed.

Lemma concat_to_bytes : forall iovs, concat (map to_bytes iovs) = to_bytes (concat iovs).
Proof. intros. unfold to_bytes. rewrite concat_map. reflexivity. Qed.

Lemma evw_to_bytes : forall fd l, map (WriteEv (Z_to_bv 64 fd)) (to_bytes l) = evw fd l.
Proof. intros. unfold to_bytes, evw. rewrite map_map. reflexivity. Qed.

Lemma length_concat_to_bytes : forall iovs, length (concat (map to_bytes iovs)) = length (concat iovs).
Proof. intros. rewrite concat_to_bytes. unfold to_bytes. apply length_map. Qed.

Lemma stepG_writev : forall fd iovs mo w rsp mo' evs k,
  zlength (concat iovs) < 2^64 ->
  stepG (NWritev fd (map to_bytes iovs)) mo w rsp mo' evs -> dec_writev (iov_total iovs) rsp = Some k ->
  mo' = mo /\ ((iov_total iovs = 0 /\ k = 0) \/ (1 <= k <= iov_total iovs))
  /\ evs = evw fd (firstn (Z.to_nat k) (concat iovs)).
Proof.
  intros fd iovs mo w rsp mo' evs k Hl (_ & Hst & _) Hd.
  assert (Hl' : Z.of_nat (length (concat (map to_bytes iovs))) < 2^64).
  { rewrite length_concat_to_bytes. exact Hl. }
  destruct (nstep_dec_writev fd _ mo rsp mo' evs Hl' Hst) as (-> & k0 & Hd0 & Hk0 & Hz & ->).
  rewrite length_concat_to_bytes in Hd0. change (Z.of_nat (length (concat iovs))) with (iov_total iovs) in Hd0.
  rewrite Hd in Hd0. injection Hd0 as ->. split; [reflexivity|].
  rewrite length_concat_to_bytes in Hk0.
  split.
  - unfold iov_total, zlength in *. destruct (Nat.eq_dec k0 0) as [->|NE].
    + left. split; [|reflexivity]. destruct Hz as [Hz _]. specialize (Hz eq_refl).
      rewrite concat_to_bytes in Hz. unfold to_bytes in Hz. apply map_eq_nil in Hz. rewrite Hz. reflexivity.
    + right. lia.
  - rewrite Nat2Z.id. rewrite concat_to_bytes. unfold to_bytes at 1. rewrite firstn_map. apply evw_to_bytes.
Qed.

Lemma stepG_ioctl : forall fd req mo w rsp mo' evs a,
  stepG (NIoctl fd req) mo w rsp mo' evs -> dec_ioctl rsp = Some a -> a = SErr ENOTTY /\ mo' = mo /\ evs = [].
Proof.
  intros fd req mo w rsp mo' evs a (_ & Hst & _) Hd.
  destruct (nstep_dec_ioctl fd req mo rsp mo' evs Hst) as (Hd' & -> & ->). rewrite Hd in Hd'. injection Hd' as ->. auto.
Qed.

Lemma stepG_set_tid : forall mo w rsp mo' evs,
  stepG NSetTid mo w rsp mo' evs -> evs = [] /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo.
Proof.
  intros mo w rsp mo' evs (_ & (-> & t & _ & H) & _). split; [reflexivity|].
  destruct (m_tid mo); destruct H as [_ ->]; [auto|]. rewrite m_fds_with_tid, m_fs_with_tid. auto.
Qed.

Lemma stepG_close : forall fd mo w rsp mo' evs,
  stepG (NClose fd) mo w rsp mo' evs -> evs = [] /\ m_fs mo' = m_fs mo.
Proof.
  intros fd mo w rsp mo' evs (_ & (-> & _ & H) & _). split; [reflexivity|].
  destruct (fd_lookup _ _); destruct H as [_ ->]; [|reflexivity]. apply m_fs_with_fds.
Qed.

(** The close of a descriptor that is open: the fd table loses it. *)
Lemma stepG_close_open : forall fd mo w rsp mo' evs,
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) <> None ->
  stepG (NClose fd) mo w rsp mo' evs -> evs = [] /\ mo' = with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo.
Proof.
  intros fd mo w rsp mo' evs Hlk (_ & (-> & _ & H) & _). split; [reflexivity|].
  destruct (fd_lookup _ _); [destruct H as [_ ->]; reflexivity| contradiction].
Qed.

(** PDNodes' [stepG_read_file] / [stepG_read_dir] are not ported: this lps's [nstep_dec_read] has R1's EINVAL arm
    (an offset past 2^63 - 1), and minigzip's reads go through GzStW's [read_resW] / [dec_rdW_lps]. *)

(* ------------------------------------------------------------------------- *)
(* The driver's open                                                         *)
(* ------------------------------------------------------------------------- *)

Lemma eff0_not_efferr : forall v e, 0 <= v <= 2^64 - 4096 -> 1 <= e <= 4095 -> eff0 (Z_to_bv 64 v) <> efferr e.
Proof.
  intros v e Hv He E. apply (f_equal (fun r => errno_of (eff_ret r))) in E.
  rewrite errno_of_efferr in E by exact He. cbn [eff_ret eff0] in E. rewrite errno_of_lit in E by lia. discriminate E.
Qed.

(** Two errno answers in range are the same answer only for the same errno. *)
Lemma efferr_inj : forall e e', 1 <= e <= 4095 -> 1 <= e' <= 4095 -> efferr e = efferr e' -> e = e'.
Proof.
  intros e e' He He' E. apply (f_equal (fun r => errno_of (eff_ret r))) in E.
  rewrite !errno_of_efferr in E by assumption. injection E as ->. reflexivity.
Qed.

(** The lowest free descriptor is no errno answer. *)
Lemma alloc_fd_not_efferr : forall fds e, 1 <= e <= 4095 -> mkEffect (alloc_fd fds) [] [] <> efferr e.
Proof.
  intros fds e He E. pose proof (LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Open.alloc_fd_le fds) as L.
  pose proof (bv_unsigned_in_range _ (alloc_fd fds)) as R.
  apply (eff0_not_efferr (bv_unsigned (alloc_fd fds)) e); [lia| exact He|].
  rewrite Z_to_bv_bv_unsigned. exact E.
Qed.

(** An errno answer of the read open ([OpenShort.orel0x]) is one of the node's errnos ([MgRefuse.node_errs_c]):
    getname's own, the walk's ([Namei.walk_errnos]) or the resolved arm's ([RelSpec.resolved_rel]). *)
Lemma open_errno_in : forall p mo e mo' evs, 1 <= e <= 4095 -> nstep (NOpen p) mo (efferr e) mo' evs ->
  In e (node_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) (NOpen p)).
Proof.
  intros p mo e mo' evs He [_ H]. cbn [node_errs_c]. unfold OpenShort.orel0x in H.
  assert (Hone : forall e0, efferr e = RelSpec.efferr_r e0 -> 1 <= e0 <= 4095 -> e = e0).
  { intros e0 E He0. exact (efferr_inj e e0 He He0 E). }
  destruct (path_max <=? length p)%nat.
  { unfold OpenShort.oshort in H. destruct H as [[E|E] _].
    - rewrite (Hone _ E ltac:(unfold ENAMETOOLONG; lia)). left; reflexivity.
    - rewrite (Hone _ E ltac:(unfold ENOMEM; lia)). right; left; reflexivity. }
  destruct p as [|b q].
  { unfold OpenShort.oshort in H. destruct H as [[E|E] _].
    - rewrite (Hone _ E ltac:(unfold ENOENT; lia)). left; reflexivity.
    - rewrite (Hone _ E ltac:(unfold ENOMEM; lia)). right; left; reflexivity. }
  unfold open_errs_c, oarm_errs. cbn [Z.eqb]. apply in_app_iff.
  unfold RelSpecF.orel in H. destruct H as [(e' & Hin & E & _) | H].
  - left. unfold RelSpecF.oerrs in Hin. rewrite (Hone e' E (errs_small_range e' (walk_small _ _ _ Hin))). exact Hin.
  - right. unfold RelSpecF.oarm_rel in H. cbn [Z.eqb] in H. unfold RelSpecF.ores_of in H.
    destruct (Fs.wr_res (Fs.resolve_res (oword_md 0) (m_fs mo) (m_cwd mo) (b :: q))) as [k ent| | | | | |];
      [destruct ent as [i| |d|bb]; [| |destruct d|]|..]; cbn [RelSpec.resolved_rel rd_arm_errs] in H |- *;
      first
        [ contradiction
        | unfold RelSpec.open_ok_rel in H; destruct H as [(e' & Hin & E & _) | (_ & E & _)];
          [ rewrite (Hone e' E (openat_errnos_range e' Hin)); exact Hin
          | exfalso; exact (alloc_fd_not_efferr _ e He (eq_sym E)) ]
        | destruct H as [E _]; left; symmetry; apply Hone; [exact E| unfold ELOOP, ENOENT, ENOTDIR; lia] ].
Qed.

(** The start's set_tid keeps the working folder. *)
Lemma stepG_set_tid_cwd : forall mo w rsp mo' evs, stepG NSetTid mo w rsp mo' evs -> m_cwd mo' = m_cwd mo.
Proof.
  intros mo w rsp mo' evs (_ & (_ & t & _ & H) & _). destruct (m_tid mo); destruct H as [_ ->]; reflexivity.
Qed.
