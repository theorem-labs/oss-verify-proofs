(*        (edition tl1): no node step of the #2049 Lib/Nodes emits a kill event. A NEW file beside the shared
   Lib/Nodes (that file stays byte-equal to the published         ). Used by TopLevel.nstep_no_kill. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Stat.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem ITree Nodes.

Import ListNotations.

Lemma check_fstat_evs : forall i fd sb eff mo mo' evs,
  check_fstat i fd sb eff mo = CheckOk mo' evs -> evs = [].
Proof.
  intros i fd sb eff mo mo' evs H. unfold check_fstat in H.
  destruct (fd_lookup (m_fds mo) fd) as [e|];
    [|apply check_ret_only_ok_iff in H as (_ & _ & ->); reflexivity].
  destruct e; try discriminate H;
  unfold check_fstat_devnull, check_fstat_urandom, check_fstat_devfd, check_fstat_chrdev,
    check_fstat_pinned, check_fstat_file, check_fstat_dir in H;
  repeat match type of H with
    | context [if ?b then _ else _] => destruct b
    | context [match read_bytes_map ?w ?a ?n with _ => _ end] => destruct (read_bytes_map w a n)
    | context [match statpin_lookup ?pins ?id with _ => _ end] => destruct (statpin_lookup pins id)
  end;
  first [ discriminate H
        | apply check_ret_only_ok_iff in H as (_ & _ & ->); reflexivity
        | apply check_fstat_deliver_gen_ok in H as (bs & _ & -> & _); reflexivity ].
Qed.

(*        (edition sp1): the plain io nodes of the driver Spec (RSimProg's io_node set), for which the #2049
   minv_preserved_gen needs no nsafe fact (no_noreserve holds and the node is not NOpenR). *)
Definition plain_node (n : node) : Prop :=
  match n with
  | NWrite _ _ | NWritev _ _ | NOpen _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NSetTid | NExit _ => True
  | _ => False
  end.

Lemma minv_preserved_plain : forall n mo eff mo' evs,
  plain_node n -> minv mo -> m_halted mo = None -> nstep n mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros n mo eff mo' evs Hp Hmi Hh Hst.
  apply (minv_preserved_gen n mo eff mo' evs Hmi Hh); [| | exact Hst].
  - destruct n; cbn in Hp |- *; first [exact I | contradiction].
  - intros p -> _ _. cbn in Hp. contradiction.
Qed.

(* the same with the step before the node fact, so [I] checks once the step has fixed the node *)
Lemma minv_preserved_plain2 : forall n mo eff mo' evs,
  minv mo -> m_halted mo = None -> nstep n mo eff mo' evs -> plain_node n -> m_halted mo' = None /\ minv mo'.
Proof. intros n mo eff mo' evs Hmi Hh Hst Hp. exact (minv_preserved_plain n mo eff mo' evs Hp Hmi Hh Hst). Qed.

(*        (edition sp1): the file-system subsystem (image and working folder) as one agreement. The #2049 open
   reads both ([open_res_of] / [open_errs] resolve against [m_cwd]); vm_only carries both. *)
Lemma m_fsys_eq : forall a b, m_fs a = m_fs b -> m_cwd a = m_cwd b -> m_fsys a = m_fsys b.
Proof.
  intros a b H1 H2. unfold m_fs, m_cwd in *. destruct (m_fsys a) as [ia ca], (m_fsys b) as [ib cb].
  cbn in *. subst. reflexivity.
Qed.

Lemma m_fs_of_fsys : forall a b, m_fsys a = m_fsys b -> m_fs a = m_fs b.
Proof. intros a b H. unfold m_fs. rewrite H. reflexivity. Qed.

Lemma m_cwd_of_fsys : forall a b, m_fsys a = m_fsys b -> m_cwd a = m_cwd b.
Proof. intros a b H. unfold m_cwd. rewrite H. reflexivity. Qed.

Lemma m_fsys_with_tid : forall t m, m_fsys (with_tid t m) = m_fsys m.
Proof. reflexivity. Qed.

Lemma m_fsys_with_fds : forall f m, m_fsys (with_fds f m) = m_fsys m.
Proof. reflexivity. Qed.

Lemma m_fsys_with_fd_unpinned : forall n m, m_fsys (with_fd_unpinned n m) = m_fsys m.
Proof. reflexivity. Qed.

Lemma vm_only_fsys : forall m m', vm_only m m' -> m_fsys m' = m_fsys m.
Proof.
  intros m m' (_ & Hfs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcw & _). apply m_fsys_eq; assumption.
Qed.

(*        (edition sp1): two conjuncts of the #2049 valid_input_either read back by name (third: the image;
   eleventh: the channel reader), so callers do not count conjuncts. *)
Lemma vie_image : forall inp, valid_input_either inp -> valid_image inp.
Proof. intros inp H. red in H. destruct H as (_ & _ & H & _). exact H. Qed.

Lemma vie_reader : forall inp, valid_input_either inp -> in_channel_reader inp = true.
Proof. intros inp H. red in H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.

Lemma wev_no_kill : forall fd l sig fs, ~ In (KillEv sig fs) (map (WriteEv fd) l).
Proof.
  intros fd l sig fs Hin. apply in_map_iff in Hin as (x & Hx & _). discriminate Hx.
Qed.

Lemma nstep_no_kill_evs : forall n mo eff mo' evs,
  nstep n mo eff mo' evs -> forall sig fs, ~ In (KillEv sig fs) evs.
Proof.
  intros n mo eff mo' evs Hst sig fs.
  destruct n; cbn [nstep] in Hst;
  solve
    [ destruct Hst as (-> & _); intros []
    | destruct Hst
    | destruct Hst as (_ & [(_ & _ & ->) | (k & _ & _ & ->)]); [intros [] | apply wev_no_kill]
    | destruct Hst as (k & _ & _ & _ & ->); apply wev_no_kill
    | destruct Hst as (e & _ & H); rewrite (check_fstat_evs _ _ _ _ _ _ _ H); intros []
    | cbn [wcreate_res] in Hst; destruct Hst as (-> & _); intros []
    | unfold unlink_res in Hst; destruct rmdir; [destruct Hst| destruct Hst as (-> & _); intros []] ].
Qed.
