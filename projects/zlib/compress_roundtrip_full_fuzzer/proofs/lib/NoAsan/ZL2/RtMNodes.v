(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtMNodes — M1, piece (b): the harness's three fs nodes in the Spec instance at the rt node pair
      (              ,           ). NEW.

    RtMSpec's s_open / s_read / s_close under MSafeFORt.mspec_fo (Lib/NodesRt's nstep_rt / nsafe_rt,             ):
    what each answers on the model's descriptors and files, in the form the node-tree facts read them (the RtLoop fs
    oracle of the run's file).  The open of a dirref name ("." or "..") is a directory, and an open may also answer
    an openat errno.
    r1 (          ,                     cure (a)): a refused open answers -1 to the program, as musl's open does
    (RtMSpec r1); the errno goes to errno, which the model does not track.
    r2 (lps #2049, the harness's v6 file pass): the open is Lib/RelSpec's [open_rel] (the name resolved from the
    working directory; a folder key, a file's inode, a device; a final link refused under O_NOFOLLOW), and the two
    new effects: fstat with the S_ISREG test ([s_fstat_fo]) and getcwd(buf, 2) ([s_getcwd_fo]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Fs Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import DPath.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Stat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.RelSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.MSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.MSafeFORt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import NoAsan.ZL2.RtMSpec.
Import ListNotations.
Local Open Scope Z_scope.

Section Nodes.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.

(** the bytes read: [file_read], as the harness's Z list *)
Definition rd_bytes (data : list byte) (off : word) (want : Z) : list byte := file_read data off (Z_to_bv 64 want).

(** the decoder compares the delivered address as a word, so any buffer address is fine *)
Lemma dec_read_ok : forall buf count (bs : list byte),
  Z.of_nat (length bs) <= count -> Z.of_nat (length bs) < 2 ^ 64 ->
  dec_read buf count (mkEffect (Z_to_bv 64 (Z.of_nat (length bs))) (delivered_writes (Z_to_bv 64 buf) bs) [])
  = Some (RdData bs).
Proof.
  intros buf count [|b bs'] Hc Hl.
  - cbn [delivered_writes length Z.of_nat]. unfold dec_read. rewrite errno_of_lit by lia.
    rewrite unsigned_lit by lia. reflexivity.
  - unfold delivered_writes, dec_read.
    rewrite (@bv_eqb_refl 64). cbn [andb].
    replace (1 <=? Z.of_nat (length (b :: bs'))) with true by (symmetry; apply Z.leb_le; cbn [length]; lia).
    replace (Z.of_nat (length (b :: bs')) <=? count) with true by (symmetry; apply Z.leb_le; lia).
    rewrite unsigned_lit by lia. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma rd_bytes_len : forall data off want, 0 <= want < 2 ^ 64 ->
  Z.of_nat (length (rd_bytes data off want)) <= want.
Proof.
  intros data off want Hw. unfold rd_bytes. rewrite file_read_unguarded.
  pose proof (firstn_le_length (word_to_nat (Z_to_bv 64 want)) (skipn (word_to_nat off) data)) as L.
  unfold word_to_nat in *. rewrite unsigned_lit in * by lia. lia.
Qed.

(** read(fd, buf, want) on a regular file the descriptor reads, within lps's position bound: the bytes file_read
    gives from the inode's data (Fs.fs_ino_data), the offset moved by their count *)
Lemma s_read_fo : forall fd buf want (P : @assn St) (Q : option (list Z) -> @assn St),
  (forall s mo, P s mo ->
     0 <= want < 2 ^ 64 /\
     exists p off data, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off)
       /\ fs_ino_data (m_fs mo) p = data
       /\ rw_pos_einvalb off want = false
       /\ Q (Some (map bv_unsigned (rd_bytes data off want))) s
            (with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) (FdFile p (off + len_word (rd_bytes data off want))%bv)) mo)) ->
  mspec_fo P (s_read fd buf want) Q.
Proof.
  intros fd buf want P Q H. unfold s_read.
  eapply (mspec_fo_bind _ _ _
            (fun a s mo => Q (match a with RdData bs => Some (map bv_unsigned bs) | RdErr _ => None end) s mo)).
  - apply mspec_fo_sys. intros s mo HP.
    destruct (H s mo HP) as (Hw & p & off & data & Hfd & Hfs & Hpos & HQ).
    split; [cbn [nsafe_rt nsafe]; rewrite Hfd; exact I|].
    intros rsp mo' evs Hst.
    cbn [nstep_rt nstep] in Hst. destruct Hst as [_ Hst]. rewrite Hfd, Hpos in Hst. cbv zeta in Hst. rewrite Hfs in Hst.
    destruct Hst as [-> ->].
    exists (RdData (rd_bytes data off want)). split.
    + unfold len_word. apply dec_read_ok; [apply rd_bytes_len; exact Hw| pose proof (rd_bytes_len data off want Hw); lia].
    + exact HQ.
  - intros a. apply mspec_fo_ret. intros s mo HQ. exact HQ.
Qed.

(** read on a directory descriptor ("." opened): -EISDIR, nothing moves *)
Lemma s_read_dir_fo : forall fd buf want (P : @assn St) (Q : option (list Z) -> @assn St),
  (forall s mo, P s mo -> (exists d, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdDir d)) /\ Q None s mo) ->
  mspec_fo P (s_read fd buf want) Q.
Proof.
  intros fd buf want P Q H. unfold s_read.
  eapply (mspec_fo_bind _ _ _
            (fun a s mo => Q (match a with RdData bs => Some (map bv_unsigned bs) | RdErr _ => None end) s mo)).
  - apply mspec_fo_sys. intros s mo HP. destruct (H s mo HP) as ((d & Hfd) & HQ).
    split; [cbn [nsafe_rt nsafe]; rewrite Hfd; exact I|].
    intros rsp mo' evs Hst.
    cbn [nstep_rt nstep] in Hst. destruct Hst as [_ Hst]. rewrite Hfd in Hst. destruct Hst as [-> ->].
    exists (RdErr EISDIR). split; [| exact HQ].
    unfold efferr, eff0, dec_read. rewrite errno_of_errno_ret by (unfold EISDIR; lia). reflexivity.
  - intros a. apply mspec_fo_ret. intros s mo HQ. exact HQ.
Qed.

(** read on a file descriptor past lps's position cap (offset plus count above 2^63 - 1): -EINVAL, nothing moves *)
Lemma s_read_einval_fo : forall fd buf want (P : @assn St) (Q : option (list Z) -> @assn St),
  (forall s mo, P s mo -> exists p off, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile p off)
     /\ rw_pos_einvalb off want = true /\ Q None s mo) ->
  mspec_fo P (s_read fd buf want) Q.
Proof.
  intros fd buf want P Q H. unfold s_read.
  eapply (mspec_fo_bind _ _ _
            (fun a s mo => Q (match a with RdData bs => Some (map bv_unsigned bs) | RdErr _ => None end) s mo)).
  - apply mspec_fo_sys. intros s mo HP. destruct (H s mo HP) as (p & off & Hfd & Hpos & HQ).
    split; [cbn [nsafe_rt nsafe]; rewrite Hfd; exact I|].
    intros rsp mo' evs Hst.
    cbn [nstep_rt nstep] in Hst. destruct Hst as [_ Hst]. rewrite Hfd, Hpos in Hst. destruct Hst as [-> ->].
    exists (RdErr EINVAL). split; [| exact HQ].
    unfold efferr, eff0, dec_read. rewrite errno_of_errno_ret by (unfold EINVAL; lia). reflexivity.
  - intros a. apply mspec_fo_ret. intros s mo HQ. exact HQ.
Qed.

(** (void)close(fd) of an open descriptor: removed from the table *)
Lemma s_close_fo : forall fd (P : @assn St) (Q : unit -> @assn St),
  (forall s mo, P s mo -> 3 <= fd < 2 ^ 32 /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) <> None
     /\ Q tt s (with_fds (fd_remove (m_fds mo) (Z_to_bv 64 fd)) mo)) ->
  mspec_fo P (s_close fd) Q.
Proof.
  intros fd P Q H. unfold s_close.
  eapply (mspec_fo_bind _ _ _ (fun _ s mo => Q tt s mo)).
  - apply mspec_fo_sys. intros s mo HP. destruct (H s mo HP) as (Hr & Hfd & HQ).
    split; [exact I|].
    intros rsp mo' evs Hst.
    cbn [nstep_rt nstep] in Hst. destruct Hst as (_ & _ & Hst).
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|]; [| contradiction].
    destruct Hst as [-> ->]. exists (SVal 0). split; [| exact HQ].
    unfold dec_close. apply dec_plain_val; [lia| reflexivity].
  - intros a. apply mspec_fo_ret. intros s mo HQ. exact HQ.
Qed.

(** every openat errno is a plain errno *)
Lemma openat_errnos_rng : forall e, In e openat_errnos -> 1 <= e <= 4095.
Proof.
  intros e H.
  assert (B : forallb (fun x => (1 <=? x) && (x <=? 4095)) openat_errnos = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in B. apply B in H. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

(** an open the rt node lets refuse (any openat errno, the state unchanged; the C function answers -1, r1) or give
    the lowest free descriptor; [unpin]: the device kinds' fresh descriptor drops its stat pin (RelSpec.open_ok_rel) *)
Definition open_or (ent : FdEntry) (unpin : bool) (Q : Z -> @assn St) (s : St) (mo : Model) : Prop :=
  (forall e, In e openat_errnos -> Q (-1) s mo) /\
  (fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
     Q (bv_unsigned (alloc_fd (m_fds mo))) s
       (with_fds (fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent)
          (if unpin then with_fd_unpinned (alloc_fd (m_fds mo)) mo else mo))).

(** open(name, O_RDONLY | O_NOFOLLOW | O_NONBLOCK) at nstep_rt (lps #2049, Lib/RelSpec.open_rel): a name of PATH_MAX
    bytes or more is refused; otherwise a refusal of the walk ([open_errs]), or the answer of what the name resolves
    to from the working directory ([open_res_of]): a folder, a file (its inode, at offset 0), a device, or a refusal
    (a final link is -ELOOP under O_NOFOLLOW).  Every refusal answers -1 to the program (r1). *)
Definition open_post (name : list byte) (Q : Z -> @assn St) (s : St) (mo : Model) : Prop :=
  if (path_max <=? length name)%nat then Q (-1) s mo
  else (forall e, In e (open_errs mo name) -> Q (-1) s mo) /\
       match open_res_of mo name with
       | Fs.RFound k Fs.EDir => open_or (FdDir k) false Q s mo
       | Fs.RFound _ (Fs.EFile ino) => open_or (FdFile ino (Z_to_bv 64 0)) false Q s mo
       | Fs.RFound _ (Fs.EDev Fs.DevNull) => open_or (FdDevNull true false) true Q s mo
       | Fs.RFound _ (Fs.EDev Fs.DevUrandom) => open_or (FdUrandom true false) true Q s mo
       | Fs.ROutside | Fs.RParent _ _ => True
       | _ => Q (-1) s mo
       end.

Lemma open_errs_rng : forall mo p e, In e (open_errs mo p) -> 1 <= e <= 4095.
Proof.
  intros mo p e H. apply open_errs_small in H. cbn [In] in H.
  unfold ENOMEM, EACCES, ELOOP, ENOENT, ENAMETOOLONG in H. lia.
Qed.

Lemma s_open_fo : forall name (P : @assn St) (Q : Z -> @assn St),
  (forall s mo, P s mo ->
     nsafe_rt (NOpen (map (Z_to_bv 8) name)) mo /\ 3 <= bv_unsigned (alloc_fd (m_fds mo)) <= 4096
     /\ open_post (map (Z_to_bv 8) name) Q s mo) ->
  mspec_fo P (s_open name) Q.
Proof.
  intros name P Q H. unfold s_open.
  eapply (mspec_fo_bind _ _ _ (fun a s mo => Q (match a with SVal v => v | SErr _ => -1 end) s mo)).
  - apply mspec_fo_sys. intros s mo HP. destruct (H s mo HP) as (Hsafe & Hrng & HQ).
    split; [exact Hsafe|].
    intros rsp mo' evs Hst. cbn [nstep_rt] in Hst.
    unfold open_post in HQ.
    set (bs := map (Z_to_bv 8) name) in *.
    assert (Herr : forall E, 1 <= E <= 4095 -> rsp = efferr E -> Q (-1) s mo' ->
              exists a, dec_open rsp = Some a /\ Q (match a with SVal v => v | SErr _ => -1 end) s mo').
    { intros E HE -> HQE. exists (SErr E). split; [| exact HQE]. unfold dec_open. apply dec_plain_err. exact HE. }
    assert (Hor : forall ent unpin, open_ok_rel mo ent unpin rsp mo' -> open_or ent unpin Q s mo ->
              exists a, dec_open rsp = Some a /\ Q (match a with SVal v => v | SErr _ => -1 end) s mo').
    { intros ent unpin Hr [HR HS]. destruct Hr as [(e & He & E1 & ->) | (Hfree & -> & ->)].
      - exact (Herr e (openat_errnos_rng e He) E1 (HR e He)).
      - exists (SVal (bv_unsigned (alloc_fd (m_fds mo)))). split; [| exact (HS Hfree)].
        unfold dec_open. rewrite <- (Z_to_bv_bv_unsigned (alloc_fd (m_fds mo))) at 1.
        apply dec_plain_val; [lia|]. apply andb_true_iff. split; apply Z.leb_le; lia. }
    destruct (path_max <=? length bs)%nat.
    + destruct Hst as (_ & -> & [E1 | E1]).
      * exact (Herr ENAMETOOLONG ltac:(unfold ENAMETOOLONG; lia) E1 HQ).
      * exact (Herr ENOMEM ltac:(unfold ENOMEM; lia) E1 HQ).
    + destruct HQ as [HE HQ]. cbn [nstep] in Hst. unfold open_rel in Hst.
      destruct Hst as [_ [(e & He & E1 & ->) | Hres]].
      * exact (Herr e (open_errs_rng mo bs e He) E1 (HE e He)).
      * unfold resolved_rel in Hres.
        destruct (open_res_of mo bs) as [k [ino| |[|]|lk]|pa nm|k|pr| | |dd nm]; try contradiction;
          try exact (Hor _ _ Hres HQ);
          destruct Hres as [E1 ->];
          first [ exact (Herr ENOENT ltac:(unfold ENOENT; lia) E1 HQ)
                | exact (Herr ELOOP ltac:(unfold ELOOP; lia) E1 HQ)
                | exact (Herr ENOTDIR ltac:(unfold ENOTDIR; lia) E1 HQ) ].
  - intros a. apply mspec_fo_ret. intros s mo HQ. exact HQ.
Qed.

(** ** fstat and getcwd (the harness's v6 file pass) *)

Lemma nodes_mpick_fo : forall n (P : @assn St) (Q : list Z -> @assn St),
  0 <= n -> (forall bs s mo, P s mo -> length bs = Z.to_nat n -> Q bs s mo) -> mspec_fo P (Monad.mpick n) Q.
Proof.
  intros n P Q Hn HQ s mo HP. unfold Monad.mpick. cbn. intros bs. apply HQ; [exact HP|]. apply fit_length.
Qed.

(** every answer check_fstat gives decodes; a folder or a device is not a regular file; the answer moves at most
    one stat pin *)
Lemma fstat_dec_ok : forall fd kb eff mo mo' evs,
  check_fstat fstat_in0 (Z_to_bv 64 fd) (Z_to_bv 64 kb) eff mo = CheckOk mo' evs ->
  (exists e0, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some e0) ->
  exists b, dec_fstat_rt kb (strip eff) = Some b /\
    match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
    | Some (FdDir _) | Some (FdDevNull _ _) | Some (FdUrandom _ _) => b = false
    | _ => True
    end /\ (mo' = mo \/ exists id sp, mo' = with_statpin id sp mo).
Proof.
  intros fd kb eff mo mo' evs H [e0 Hfd0].
  pose proof (check_fstat_shape _ _ _ _ _ _ _ H) as Hsh.
  assert (Herr : forall E, 1 <= E <= 4095 -> E <> EBADF -> eff = mkEffect (errno_ret E) [] [] ->
            dec_fstat_rt kb (strip eff) = Some false).
  { intros E HE HB ->. rewrite strip_mkEffect. unfold dec_fstat_rt. rewrite errno_of_errno_ret by exact HE.
    replace (E =? LinuxProcessSemantics.LinuxProcessSem.State.EBADF) with false
      by (symmetry; apply Z.eqb_neq; exact HB).
    reflexivity. }
  assert (Hdel : forall bs, stat_buf_wf bs = true -> eff = mkEffect (Z_to_bv 64 0) [(Z_to_bv 64 kb, bs)] [] ->
            dec_fstat_rt kb (strip eff) = Some (Uapi.stat_is_reg bs)).
  { intros bs W ->. rewrite strip_mkEffect. unfold dec_fstat_rt. rewrite (@bv_eqb_refl 64).
    unfold stat_buf_wf in W. apply andb_true_iff in W as [W _]. repeat (apply andb_true_iff in W as [W _]).
    apply Nat.eqb_eq in W. rewrite W. rewrite unsigned_lit by lia. reflexivity. }
  unfold check_fstat in H.
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Efd.
  2: { congruence. }
  destruct e; try discriminate H;
  unfold check_fstat_devnull, check_fstat_urandom, check_fstat_devfd, check_fstat_chrdev,
    check_fstat_pinned, check_fstat_file, check_fstat_dir in H;
  repeat match type of H with
    | context [if ?b then _ else _] => destruct b
    | context [match read_bytes_map ?w ?a ?n with _ => _ end] => destruct (read_bytes_map w a n)
    | context [match statpin_lookup ?pins ?id with _ => _ end] => destruct (statpin_lookup pins id)
  end.
  all: try discriminate H.
  all: try (apply check_ret_only_ok_iff in H as (E1 & _ & _); exists false;
            split; [exact (Herr EFAULT ltac:(unfold EFAULT; lia) ltac:(unfold EFAULT, EBADF; lia) E1)|];
            split; [first [exact I | reflexivity] | exact Hsh]).
  all: try (apply check_fstat_deliver_gen_ok in H as (bs & E1 & _ & W & OK & _ & _);
            exists (Uapi.stat_is_reg bs); split; [exact (Hdel bs W E1)|]; split; [| exact Hsh]).
  all: try exact I.
  all: cbv beta in OK;
       unfold stat_dir_ok, stat_dir_fixed, stat_is_dir, stat_devnull_ok, stat_urandom_ok, stat_chrdev_ok in OK;
       repeat match type of OK with (_ && _)%bool = true => apply andb_true_iff in OK as [OK _] end;
       apply Z.eqb_eq in OK; unfold Uapi.stat_is_reg; rewrite OK; reflexivity.
Qed.

(** fstat(fd, &st) of an open descriptor the node lets stat ([fstat_safe]): every answer decodes to the harness's
    test; a folder or a device answers false; the descriptors, the files and the working directory stay (one stat
    pin may move) *)
Lemma s_fstat_fo : forall fd (P : @assn St) (Q : bool -> @assn St),
  (forall s mo, P s mo -> 3 <= fd < 2 ^ 32 /\ fstat_safe mo (Z_to_bv 64 fd) /\
     forall b, match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
               | Some (FdDir _) | Some (FdDevNull _ _) | Some (FdUrandom _ _) => b = false
               | _ => True
               end ->
       Q b s mo /\ (forall id sp, Q b s (with_statpin id sp mo))) ->
  mspec_fo P (s_fstat fd) Q.
Proof.
  intros fd P Q H. unfold s_fstat.
  eapply (mspec_fo_bind _ _ _ (fun _ s mo => P s mo)).
  - apply nodes_mpick_fo; [lia|]. intros bs s mo HP _. exact HP.
  - intros kb. eapply (mspec_fo_bind _ _ _ Q).
    + apply mspec_fo_sys. intros s mo HP. destruct (H s mo HP) as (Hr & Hsafe & HQ).
      split; [exact Hsafe|].
      intros rsp mo' evs Hst. cbn [nstep_rt nstep] in Hst. destruct Hst as (e & <- & Hck).
      destruct (fstat_dec_ok _ _ _ _ _ _ Hck
                  ltac:(destruct Hsafe as (e0 & id0 & ok0 & He0 & _); exists e0; exact He0))
        as (b & Hd & Hk & Hmo).
      exists b. split; [exact Hd|]. destruct (HQ b Hk) as [Q1 Q2].
      destruct Hmo as [-> | (id & sp & ->)]; [exact Q1| exact (Q2 id sp)].
    + intros a. apply mspec_fo_ret. intros s mo HQ. exact HQ.
Qed.

(** a delivered string of at most two bytes at the buffer, its count the result, decodes to false *)
Lemma dec_getcwd_deliver : forall buf (bs : list byte),
  Z.of_nat (length bs) <= 2 ->
  dec_getcwd_rt buf (mkEffect (Z_to_bv 64 (Z.of_nat (length bs))) (delivered_writes (Z_to_bv 64 buf) bs) []) =
  Some false.
Proof.
  intros buf bs Hl. destruct bs as [|b bs']; [reflexivity|].
  unfold dec_getcwd_rt, dec_read. cbn [delivered_writes]. rewrite (@bv_eqb_refl 64).
  rewrite unsigned_lit by lia.
  replace (1 <=? Z.of_nat (length (b :: bs'))) with true by (symmetry; apply Z.leb_le; cbn [length]; lia).
  replace (Z.of_nat (length (b :: bs')) <=? 2) with true by (symmetry; apply Z.leb_le; lia).
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** getcwd(buf, 2): the state stays; true only when the working directory is longer than "/" (the syscall refused
    with ERANGE); any other answer is false *)
Lemma s_getcwd_fo : forall (P : @assn St) (Q : bool -> @assn St),
  (forall s mo, P s mo -> Q false s mo /\ (getcwd_len (m_cwd mo) <> 2%nat -> Q true s mo)) ->
  mspec_fo P s_getcwd Q.
Proof.
  intros P Q H. unfold s_getcwd.
  eapply (mspec_fo_bind _ _ _ (fun _ s mo => P s mo)).
  - apply nodes_mpick_fo; [lia|]. intros bs s mo HP _. exact HP.
  - intros buf. eapply (mspec_fo_bind _ _ _ Q).
    + apply mspec_fo_sys. intros s mo HP. destruct (H s mo HP) as [QF QT].
      split; [exact I|].
      intros rsp mo' evs Hst. cbn [nstep_rt nstep] in Hst. destruct Hst as (_ & -> & Hg).
      unfold getcwd_rel in Hg.
      destruct Hg as [-> | Hg].
      * exists false. split; [| exact QF]. unfold efferr, eff0, dec_getcwd_rt, dec_read.
        rewrite errno_of_errno_ret by (unfold ENOMEM; lia). reflexivity.
      * destruct (Nat.ltb path_max (getcwd_len (m_cwd mo))).
        -- subst rsp. exists false. split; [| exact QF]. unfold efferr, eff0, dec_getcwd_rt, dec_read.
           rewrite errno_of_errno_ret by (unfold ENAMETOOLONG; lia). reflexivity.
        -- destruct (2 <? Z.of_nat (getcwd_len (m_cwd mo)))%Z eqn:EL.
           ++ subst rsp. exists true. split.
              ** unfold efferr, eff0, dec_getcwd_rt, dec_read. rewrite errno_of_errno_ret by (unfold ERANGE; lia).
                 reflexivity.
              ** apply QT. apply Z.ltb_lt in EL. lia.
           ++ subst rsp. exists false. split; [| exact QF].
              apply Z.ltb_ge in EL. rewrite <- getcwd_bytes_length in EL |- *.
              apply dec_getcwd_deliver. lia.
    + intros a. apply mspec_fo_ret. intros s mo HQ. exact HQ.
Qed.

End Nodes.

(** ** r3 (lps #2049): the stat pins.  [PINS]: every stat pin the model holds is well formed for its identity's
    kind ([pin_good]: a file's, a folder's, the null device's or the random device's fixed members).  fstat keeps
    it ([check_fstat_pins]), a descriptor of an opened kind can then be statted ([PINS_fstat_safe]), and the
    harness's fstat at a model with good pins answers as [s_fstat_fo] says ([s_fstat_fo_p]). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.OpenGuard.

Definition pin_good (id : StatId) (bs : list byte) : bool :=
  match id with
  | IdIno _ => (stat_buf_wf bs && stat_reg_fixed bs)%bool
  | IdDir _ => (stat_buf_wf bs && stat_dir_fixed bs)%bool
  | IdDev k =>
      if Fs.path_eqb k devnull_path then (stat_buf_wf bs && stat_devnull_ok bs)%bool
      else if Fs.path_eqb k urandom_path then (stat_buf_wf bs && stat_urandom_ok bs)%bool
      else true
  | IdDevFd _ Fs.DevNull => (stat_buf_wf bs && stat_devnull_ok bs)%bool
  | IdDevFd _ Fs.DevUrandom => (stat_buf_wf bs && stat_urandom_ok bs)%bool
  | _ => true
  end.

Definition PINS (mo : Model) : Prop :=
  Forall (fun e => pin_good (fst e) (sp_bytes (snd e)) = true) (m_statpins mo).

Lemma pin_good_eqb : forall a b bs, stat_id_eqb a b = true -> pin_good a bs = pin_good b bs.
Proof.
  intros [i|k|k|k|f d|x y] [j|q|q|q|g e|z w] bs H; cbn [stat_id_eqb] in H; try discriminate H; try reflexivity.
  all: first [ apply Fs.path_eqb_eq in H; subst; reflexivity
             | apply andb_true_iff in H as [_ H]; destruct d, e; first [discriminate H | reflexivity] ].
Qed.

Lemma PINS_lookup : forall mo id sp, PINS mo -> statpin_lookup (m_statpins mo) id = Some sp ->
  pin_good id (sp_bytes sp) = true.
Proof.
  intros mo id sp HP. unfold PINS in HP. revert HP. generalize (m_statpins mo) as ps.
  induction ps as [|[q p] ps IH]; intros HP H; cbn [statpin_lookup] in H; [discriminate H|].
  apply Forall_cons_iff in HP as [H1 H2]. cbn [fst snd] in H1.
  destruct (stat_id_eqb q id) eqn:E.
  - injection H as <-. rewrite <- (pin_good_eqb q id _ E). exact H1.
  - exact (IH H2 H).
Qed.

Lemma m_statpins_with_statpin : forall id sp mo,
  m_statpins (with_statpin id sp mo) = (id, sp) :: statpin_copies id sp (m_statpins mo) ++ m_statpins mo.
Proof. reflexivity. Qed.

Lemma m_statpins_unpin : forall n mo, m_statpins (with_fd_unpinned n mo) = statpins_unpin_fd n (m_statpins mo).
Proof. reflexivity. Qed.

Lemma PINS_statpin : forall mo id sp, PINS mo -> pin_good id (sp_bytes sp) = true -> PINS (with_statpin id sp mo).
Proof.
  intros mo id sp HP Hg. unfold PINS in *. rewrite m_statpins_with_statpin.
  apply Forall_cons; [exact Hg|]. apply Forall_app. split; [|exact HP].
  unfold statpin_copies. destruct id as [i|k|k|k|f d|x y]; try apply Forall_nil.
  apply Forall_forall. intros [q p] Hin. apply in_map_iff in Hin as (z & Ez & _).
  injection Ez as <- <-. exact Hg.
Qed.

Lemma PINS_unpin : forall mo n, PINS mo -> PINS (with_fd_unpinned n mo).
Proof.
  intros mo n HP. unfold PINS in *. rewrite m_statpins_unpin. unfold statpins_unpin_fd.
  apply Forall_forall. intros x Hx. apply filter_In in Hx as [Hx _].
  rewrite Forall_forall in HP. exact (HP x Hx).
Qed.

Lemma PINS_with_fds : forall mo fds, PINS mo -> PINS (with_fds fds mo).
Proof. intros mo fds HP. exact HP. Qed.

Lemma pin_good_devnull : forall bs, pin_good (IdDev devnull_path) bs = (stat_buf_wf bs && stat_devnull_ok bs)%bool.
Proof. intros bs. unfold pin_good. rewrite Fs.path_eqb_refl. reflexivity. Qed.

Lemma pin_good_urandom : forall bs,
  pin_good (IdDev urandom_path) bs = (stat_buf_wf bs && stat_urandom_ok bs)%bool.
Proof.
  intros bs. unfold pin_good.
  replace (Fs.path_eqb urandom_path devnull_path) with false by (vm_compute; reflexivity).
  rewrite Fs.path_eqb_refl. reflexivity.
Qed.

(** every model a successful fstat leaves has good pins, when the one before had *)
Lemma check_fstat_pins : forall i fd sb eff mo mo' evs,
  PINS mo -> check_fstat i fd sb eff mo = CheckOk mo' evs -> PINS mo'.
Proof.
  intros i fd sb eff mo mo' evs HP H. unfold check_fstat in H.
  destruct (fd_lookup (m_fds mo) fd) as [e|];
    [|apply check_ret_only_ok_iff in H as (_ & -> & _); exact HP].
  destruct e; try discriminate H;
  unfold check_fstat_devnull, check_fstat_urandom, check_fstat_devfd, check_fstat_chrdev,
    check_fstat_pinned, check_fstat_file, check_fstat_dir in H;
  repeat match type of H with
    | context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E
    | context [match read_bytes_map ?w ?a ?n with _ => _ end] => destruct (read_bytes_map w a n)
    | context [match statpin_lookup ?pins ?id with _ => _ end] => destruct (statpin_lookup pins id)
  end;
  first [ discriminate H
        | apply check_ret_only_ok_iff in H as (_ & -> & _); exact HP
        | apply check_fstat_deliver_gen_ok in H as (bs & _ & _ & W & OK & _ & ->);
          unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Stat.file_pin_after,
            LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Stat.pinned_after,
            LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Stat.dir_pin_after;
          repeat match goal with |- context [if ?b then _ else _] => destruct b end;
          first [ exact HP
                | apply PINS_statpin; [exact HP|]; cbn [sp_bytes];
                  rewrite ?pin_good_devnull, ?pin_good_urandom; cbn [pin_good];
                  first [ rewrite W; cbn [andb];
                          repeat match goal with Hx : (_ && _)%bool = true |- _ => apply andb_true_iff in Hx as [Hx ?] end;
                          unfold stat_reg_ok, stat_dir_ok in *;
                          repeat match goal with Hx : (_ && _)%bool = true |- _ => apply andb_true_iff in Hx as [Hx ?] end;
                          assumption
                        | match goal with Hx : negb ?x = false |- ?x = true => apply negb_false_iff in Hx; exact Hx end ] ] ].
Qed.

Definition pin_kind (e : FdEntry) : Prop :=
  match e with FdFile _ _ | FdDir _ | FdDevNull _ _ | FdUrandom _ _ => True | _ => False end.

(** a descriptor of an opened kind, at a model with good pins, can be statted *)
Lemma PINS_fstat_safe : forall mo fd e, PINS mo -> fd_lookup (m_fds mo) fd = Some e -> pin_kind e ->
  fstat_safe mo fd.
Proof.
  intros mo fd e HP He Hk. unfold fstat_safe.
  destruct e; try contradiction Hk;
    (eexists; eexists; eexists; split; [exact He| split; [reflexivity|]]);
    intros sp Hl; pose proof (PINS_lookup mo _ sp HP Hl) as G; unfold dev_stat_id in G;
    try (match type of G with context [if ?c then _ else _] => destruct c end);
    rewrite ?pin_good_devnull, ?pin_good_urandom in G; cbn [pin_good] in G; exact G.
Qed.

Lemma m_fds_with_statpin : forall id sp mo, m_fds (with_statpin id sp mo) = m_fds mo.
Proof. reflexivity. Qed.
Lemma m_fs_with_statpin : forall id sp mo, m_fs (with_statpin id sp mo) = m_fs mo.
Proof. reflexivity. Qed.
Lemma m_cwd_with_statpin : forall id sp mo, m_cwd (with_statpin id sp mo) = m_cwd mo.
Proof. reflexivity. Qed.
Lemma m_halted_with_statpin : forall id sp mo, m_halted (with_statpin id sp mo) = m_halted mo.
Proof. reflexivity. Qed.
Lemma m_fds_unpin : forall n mo, m_fds (with_fd_unpinned n mo) = m_fds mo.
Proof. reflexivity. Qed.
Lemma m_fs_unpin : forall n mo, m_fs (with_fd_unpinned n mo) = m_fs mo.
Proof. reflexivity. Qed.
Lemma m_halted_unpin : forall n mo, m_halted (with_fd_unpinned n mo) = m_halted mo.
Proof. reflexivity. Qed.

(** the open's answer reads only the files and the working directory *)
Lemma open_res_of_frame : forall mo mo' p, m_fs mo' = m_fs mo -> m_cwd mo' = m_cwd mo ->
  open_res_of mo' p = open_res_of mo p /\ open_errs mo' p = open_errs mo p.
Proof. intros mo mo' p E1 E2. unfold open_res_of, open_errs. rewrite E1, E2. split; reflexivity. Qed.

Section NodesP.
Context {CE__ : Ceiling}.
Local Notation St := Prog.PState.

(** fstat(fd, &st) of a descriptor of an opened kind at a model with good pins: every answer decodes to the
    harness's test (a folder or a device answers false); the next model is the same or has one more pin, and its
    pins are good *)
Lemma s_fstat_fo_p : forall fd (P : @assn St) (Q : bool -> @assn St),
  (forall s mo, P s mo -> PINS mo /\
     (exists e, fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some e /\ pin_kind e) /\
     forall b mo', match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with
                   | Some (FdDir _) | Some (FdDevNull _ _) | Some (FdUrandom _ _) => b = false
                   | _ => True
                   end ->
       PINS mo' -> (mo' = mo \/ exists id sp, mo' = with_statpin id sp mo) -> Q b s mo') ->
  mspec_fo P (s_fstat fd) Q.
Proof.
  intros fd P Q H. unfold s_fstat.
  eapply (mspec_fo_bind _ _ _ (fun _ s mo => P s mo)).
  - apply nodes_mpick_fo; [lia|]. intros bs s mo HP _. exact HP.
  - intros kb. eapply (mspec_fo_bind _ _ _ Q).
    + apply mspec_fo_sys. intros s mo HP. destruct (H s mo HP) as (Hpins & (e & He & Hk) & HQ).
      split; [exact (PINS_fstat_safe mo _ e Hpins He Hk)|].
      intros rsp mo' evs Hst. cbn [nstep_rt nstep] in Hst. destruct Hst as (e' & <- & Hck).
      destruct (fstat_dec_ok _ _ _ _ _ _ Hck (ex_intro _ e He)) as (b & Hd & Hkb & Hmo).
      exists b. split; [exact Hd|]. exact (HQ b mo' Hkb (check_fstat_pins _ _ _ _ _ _ _ Hpins Hck) Hmo).
    + intros a. apply mspec_fo_ret. intros s mo HQ. exact HQ.
Qed.

End NodesP.
