(*        (edition or1): the #2049 read-only open (node NOpenR: openat(AT_FDCWD, path, O_RDONLY), the api
   driver's open of argv[1]) decoded, as            decodes NOpen. Ported from                                 
   Lib/Decode.v l.466-535 (minigzip p5h1's read-word open lemmas there), with this tree's dec_plain_err /
   dec_plain_val (they take the copy-in list). A NEW file beside Lib/Decode so Decode's dependents keep their
   builds. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem ITree Nodes Decode.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Lemma oerrs_range : forall fl mo path e, In e (oerrs fl mo path) -> (1 <= e <= 4095)%Z.
Proof.
  intros fl mo path e H. apply oerrs_small in H. cbn in H.
  unfold ENOMEM, EACCES, ELOOP, ENOENT, ENAMETOOLONG in H. lia.
Qed.

(** the descriptor a read-only open binds on a resolution [ores_safe] admits: the directory's key, or the file's
    inode at offset 0. *)
Definition open_ent (r : Fs.Resolved) (ent : FdEntry) : Prop :=
  match r with
  | Fs.RFound k Fs.EDir => ent = FdDir k
  | Fs.RFound _ (Fs.EFile ino) => ent = FdFile ino (Z_to_bv 64 0)
  | _ => False
  end.

Lemma nstep_dec_openr : forall path mo rsp mo' evs,
  minv mo -> (path <> [] -> (length path < path_max)%nat -> ores_safe (ores_of 0 mo path)) ->
  nstep (NOpenR path) mo rsp mo' evs ->
  evs = [] /\
  exists a, dec_open rsp = Some a /\
  match a with
  | SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
  | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z
      /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
      /\ exists ent, open_ent (ores_of 0 mo path) ent
         /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo
  end.
Proof.
  intros path mo rsp mo' evs Hminv Hsafe [-> H]. split; [reflexivity|].
  assert (Herr : forall e, (1 <= e <= 4095)%Z -> rsp = efferr_r e -> mo' = mo ->
            exists a, dec_open rsp = Some a /\
            match a with SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
            | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
                /\ exists ent, open_ent (ores_of 0 mo path) ent
                   /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo end).
  { intros e He -> ->. exists (SErr e). split; [apply (dec_plain_err _ []); exact He| auto]. }
  assert (Hok : forall ent, open_ent (ores_of 0 mo path) ent -> open_ok_rel mo ent false rsp mo' ->
            exists a, dec_open rsp = Some a /\
            match a with SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
            | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
                /\ exists ent, open_ent (ores_of 0 mo path) ent
                   /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent) mo end).
  { intros ent Hent [(e & HIn & -> & ->) | (Hlk & -> & ->)].
    - apply (Herr e); [apply openat_errnos_range; exact HIn | reflexivity | reflexivity].
    - pose proof (alloc_fd_range mo Hminv Hlk) as Hr.
      exists (SVal (bv_unsigned (alloc_fd (m_fds mo)))). split.
      + unfold dec_open. rewrite <- (Z_to_bv_bv_unsigned (alloc_fd (m_fds mo))) at 1.
        apply (dec_plain_val _ []); [lia|]. apply andb_true_intro; split; apply Z.leb_le; lia.
      + rewrite Z_to_bv_bv_unsigned. split; [reflexivity|]. split; [lia|]. split; [exact Hlk|].
        exists ent. split; [exact Hent| reflexivity]. }
  destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
  2:{ destruct (orel0x_short path mo rsp mo' Hs H) as [-> (e & -> & He)].
      apply (Herr e); [exact (orel0x_short_range e He)| reflexivity| reflexivity]. }
  apply orel0x_plain in H; [|exact Hne|exact Hl]. specialize (Hsafe Hne Hl).
  destruct H as [(e & HIn & -> & ->) | H].
  { apply (Herr e); [apply (oerrs_range 0 mo path e HIn) | reflexivity | reflexivity]. }
  change (resolved_rel mo (ores_of 0 mo path) rsp mo') in H.
  revert Hsafe H Herr Hok.
  destruct (ores_of 0 mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    cbn [resolved_rel ores_safe open_ent]; intros Hsafe H Herr Hok; try contradiction.
  all: first
    [ eapply Hok; [reflexivity| exact H]
    | destruct H as [-> ->]; eapply Herr; [| reflexivity | reflexivity]; unfold ELOOP, ENOENT, ENOTDIR; lia ].
Qed.
