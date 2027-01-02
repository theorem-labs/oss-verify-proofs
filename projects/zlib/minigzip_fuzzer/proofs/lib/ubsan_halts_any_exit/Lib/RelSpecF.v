(** * Lib.RelSpecF — gzio (port-small, 2026-10-20): the lps answers to the file syscalls gzio_fuzzer makes beyond
    submission 5's, each stated as an explicit relation in the style of [Lib.RelSpec]: openat's four
    write-create words, write to a write-only or append fd, lseek on a file fd, fcntl(F_SETFD), unlinkat of a
    plain name, and read of a write-only fd. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import RelSpec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(**          h1 (#2049, lps e8396b0b): the model has the append size cap again ([EFBIG], [append_efbigb],
    [append_count], [append_room] in Sys/Fs/ReadWrite.v), so the c0dd863a local stand-ins are gone and the layer
    statements name the model's own.  [append_max_bytes] stays a local name, equal to [Fs.MAX_LFS_FILESIZE],
    because [Lib.Nodes] and its users state sizes against it. *)
Definition append_max_bytes : Z := 2 ^ 63 - 1.

Lemma syscall_spec_25 : forall i m o,
  bv_unsigned (in_sysno i) = 25%Z ->
  syscall_spec i m o <-> fcntl_spec (fd32 (in_arg i 0)) (cmd32 (in_arg i 1)) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_35 : forall i m o,
  bv_unsigned (in_sysno i) = 35%Z ->
  syscall_spec i m o <-> unlinkat_spec (fd32 (in_arg i 0)) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_62 : forall i m o,
  bv_unsigned (in_sysno i) = 62%Z ->
  syscall_spec i m o <-> lseek_spec (fd32 (in_arg i 0)) (in_arg i 1) (whence32 (in_arg i 2)) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_64 : forall i m o,
  bv_unsigned (in_sysno i) = 64%Z ->
  syscall_spec i m o <-> write_spec (fd32 (in_arg i 0)) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* fcntl(F_SETFD) and read of a write-only fd                                *)
(* ------------------------------------------------------------------------- *)

Lemma fcntl_setfd_outcome : forall fd arg i m e o,
  fd_lookup (m_fds m) fd = Some e ->
  fcntl_spec fd F_SETFD arg i m o <-> o = Ok (mkEffect (Z_to_bv 64 0) [] []) m [].
Proof.
  intros fd arg i m e o Hlk. unfold fcntl_spec. rewrite bv_eqb_refl. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Lemma fcntl_ebadf_outcome : forall fd cmd arg i m o,
  fd_lookup (m_fds m) fd = None ->
  fcntl_spec fd cmd arg i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd cmd arg i m o Hlk. unfold fcntl_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk. split; reflexivity.
Qed.

Lemma read_wronly_outcome : forall fd buf count i m o p off,
  (fd_lookup (m_fds m) fd = Some (FdFileW p off) \/ fd_lookup (m_fds m) fd = Some (FdFileA p off)) ->
  read_spec fd buf count i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd buf count i m o p off Hlk. unfold read_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  destruct Hlk as [Hlk|Hlk]; rewrite Hlk; apply err_ret_outcome.
Qed.

(* ------------------------------------------------------------------------- *)
(* lseek on a file fd                                                        *)
(* ------------------------------------------------------------------------- *)

(** The inode and offset of a file fd, of any of the four file kinds (#2049: a file fd holds an inode). *)
Definition fe_file (e : FdEntry) : option (Fs.ino * word) :=
  match e with
  | FdFile p off | FdFileW p off | FdFileA p off | FdFileRW p off => Some (p, off)
  | _ => None
  end.

(** The same fd at offset [r]. *)
Definition fe_at (e : FdEntry) (r : word) : FdEntry :=
  match e with
  | FdFile p _ => FdFile p r
  | FdFileW p _ => FdFileW p r
  | FdFileA p _ => FdFileA p r
  | FdFileRW p _ => FdFileRW p r
  | _ => e
  end.

(** A model update then a plain return. *)
Lemma set_fds_ret_outcome : forall fds r i m o,
  (set_fds fds ;; ret_only r)%sys i m o <-> o = Ok (mkEffect r [] []) (with_fds fds m) [].
Proof.
  intros fds r i m o. sys_unfold. split.
  - destruct o as [x m' evs|]; intros H; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. repeat split; reflexivity.
Qed.

Lemma lseek_file_outcome : forall fd off whence i m o e p cur data base,
  fd_lookup (m_fds m) fd = Some e -> fe_file e = Some (p, cur) -> fs_ino_data (m_fs m) p = data ->
  (bv_unsigned whence <= SEEK_MAX)%Z -> lseek_base whence cur (len_word data) = Some base ->
  lseek_spec fd off whence i m o <->
  match lseek_dest base off with
  | None => o = Ok (mkEffect (errno_ret EINVAL) [] []) m []
  | Some r => o = Ok (mkEffect r [] []) (with_fds (fd_insert (m_fds m) fd (fe_at e r)) m) []
  end.
Proof.
  intros fd off whence i m o e p cur data base Hlk Hfe Hfs Hwh Hb.
  assert (Hw : (SEEK_MAX <? bv_unsigned whence)%Z = false) by (apply Z.ltb_ge; exact Hwh).
  unfold lseek_spec. rewrite bind_get_model. rewrite Hlk, Hw.
  (* #2049: FdEntry has 13 kinds (FdAnon gone; FdDir, FdDevNull, FdUrandom take arguments) *)
  destruct e as [ch|p0 c0|p0 c0|p0 c0|p0 c0|dp|s|pi pw|rd wr|rd wr|sid sside sst|ectx|dfam];
    cbn [fe_file] in Hfe; try discriminate Hfe;
    injection Hfe as <- <-; cbn [fe_at]; cbv zeta; rewrite Hfs, Hb;
    (destruct (lseek_dest base off) as [r|]; [apply set_fds_ret_outcome | apply err_ret_outcome]).
Qed.

Lemma lseek_ebadf_outcome : forall fd off whence i m o,
  fd_lookup (m_fds m) fd = None ->
  lseek_spec fd off whence i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd off whence i m o Hlk. unfold lseek_spec. rewrite bind_get_model, Hlk. apply err_ret_outcome.
Qed.

(* ------------------------------------------------------------------------- *)
(* write to a file fd                                                        *)
(* ------------------------------------------------------------------------- *)

(** Two model updates, then a return under a copy-in ledger. *)
Lemma set_fs_fds_copy_outcome : forall fs' fds' R r i m o,
  (set_fs fs' ;; set_fds fds' ;; record_copyins R (ret_only r))%sys i m o <->
  o = Ok (with_copyins R (mkEffect r [] [])) (with_fds fds' (with_fs fs' m)) [].
Proof.
  intros fs' fds' R r i m o. sys_unfold. split.
  - destruct o as [x m' evs|]; intros H; inv_sys. cbn [eff_copyins]. rewrite app_nil_r. reflexivity.
  - intros ->. do 3 (eexists _, _, _, _; split; [reflexivity|]; split; [|reflexivity]).
    cbn [eff_copyins]. rewrite app_nil_r. reflexivity.
Qed.

Lemma write_ebadf_outcome : forall fd buf count i m o,
  match fd_lookup (m_fds m) fd with None | Some (FdFile _ _) | Some (FdDir _) => True | _ => False end ->
  write_spec fd buf count i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd buf count i m o H. unfold write_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  destruct (fd_lookup (m_fds m) fd) as [e|]; [destruct e|]; try contradiction; apply err_ret_outcome.
Qed.

(** route (i) L1: c0dd863a's FdFileW arm runs [vfs_write]'s [access_ok] first (-EFAULT), so this lemma takes it as
    a premise, as [write_filea_outcome] below already did. *)
(** #2049: the FdFileW arm tests the position ([rw_pos_einvalb], -EINVAL) after [access_ok], and the file's
    bytes are its inode's ([fs_ino_data] / [fs_set_ino_data]). *)
Lemma write_filew_outcome : forall fd buf count i m o p off data bs,
  fd_lookup (m_fds m) fd = Some (FdFileW p off) -> fs_ino_data (m_fs m) p = data ->
  modeled_rw_range buf count = true -> w_is0 count = false ->
  access_okb buf (bv_unsigned count) = true -> rw_pos_einvalb off (bv_unsigned count) = false ->
  write_source (in_mem i) buf count = bs -> length bs <> 0%nat -> modeled_file_gap data off bs = true ->
  write_spec fd buf count i m o <->
  o = Ok (with_copyins [(buf, length bs)] (mkEffect (len_word bs) [] []))
         (with_fds (fd_insert (m_fds m) fd (FdFileW p (off + len_word bs)))
                   (with_fs (fs_set_ino_data (m_fs m) p (file_write data off bs)) m)) [].
Proof.
  intros fd buf count i m o p off data bs Hlk Hfs Hrg H0 Hacc Hpos Hsrc Hne Hgap.
  unfold write_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta. rewrite Hlk.
  unfold write_range_gate. rewrite Hrg, Hacc, Hpos. cbn [negb].
  unfold write_file_tail. cbv zeta. rewrite Hsrc, H0.
  replace (Nat.eqb (length bs) 0) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
  cbn [negb andb]. cbv beta. rewrite Hfs, Hgap. cbn [negb].
  unfold write_ledger. rewrite H0.
  apply set_fs_fds_copy_outcome.
Qed.

(** #2049: the FdFileW arm's position test, before any byte is read. *)
Lemma write_filew_einval_outcome : forall fd buf count i m o p off,
  fd_lookup (m_fds m) fd = Some (FdFileW p off) ->
  modeled_rw_range buf count = true -> access_okb buf (bv_unsigned count) = true ->
  rw_pos_einvalb off (bv_unsigned count) = true ->
  write_spec fd buf count i m o <-> o = Ok (mkEffect (errno_ret EINVAL) [] []) m [].
Proof.
  intros fd buf count i m o p off Hlk Hrg Hacc Hpos.
  unfold write_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta. rewrite Hlk.
  unfold write_range_gate. rewrite Hrg, Hacc, Hpos. cbn [negb]. apply err_ret_outcome.
Qed.

(** #2049 lps caps an append at [Fs.MAX_LFS_FILESIZE] = [append_max_bytes] ([ReadWrite.append_count]); a nonzero
    count stays nonzero under the cut while the file is below the cap (the cap itself is -EFBIG first). *)
Lemma append_count_nz : forall data count,
  append_efbigb data count = false -> w_is0 count = false -> w_is0 (append_count data count) = false.
Proof.
  intros data count Hef H0. unfold append_efbigb in Hef. rewrite H0 in Hef. cbn [negb andb] in Hef.
  apply Z.leb_gt in Hef. unfold append_count. rewrite H0. cbn [orb].
  destruct (bv_unsigned count <=? append_room data)%Z; [exact H0|].
  unfold w_is0, bv_eqb.
  rewrite (bv_unsigned_Z_to_bv_u64 (append_room data))
    by (unfold two_pow_64, append_room, Fs.MAX_LFS_FILESIZE in *; lia).
  apply Z.eqb_neq. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z. lia.
Qed.

(** A nonzero append that stays within the cap: no -EFBIG and no cut. *)
Lemma append_fits : forall data count,
  (0 < bv_unsigned count)%Z -> (Z.of_nat (length data) + bv_unsigned count <= append_max_bytes)%Z ->
  append_efbigb data count = false /\ append_count data count = count.
Proof.
  intros data count H1 H2. unfold append_efbigb, append_count, append_room, Fs.MAX_LFS_FILESIZE, append_max_bytes in *.
  assert (Hz : w_is0 count = false)
    by (unfold w_is0, bv_eqb; apply Z.eqb_neq; change (bv_unsigned (Z_to_bv 64 0)) with 0%Z; lia).
  rewrite Hz. cbn [negb andb orb]. split.
  - apply Z.leb_gt. lia.
  - replace (bv_unsigned count <=? 2 ^ 63 - 1 - Z.of_nat (length data))%Z with true by (symmetry; apply Z.leb_le; lia).
    reflexivity.
Qed.

(** [bs] is what the cut count copies out of the buffer: all of [count] below the cap, the prefix that ends at
    it when the write straddles it.  At or past the cap the write is -EFBIG. *)
Lemma write_filea_outcome : forall fd buf count i m o p off data bs,
  fd_lookup (m_fds m) fd = Some (FdFileA p off) -> fs_ino_data (m_fs m) p = data ->
  modeled_rw_range buf count = true -> w_is0 count = false ->
  access_okb buf (bv_unsigned count) = true ->
  write_source (in_mem i) buf (append_count data count) = bs -> length bs <> 0%nat ->
  write_spec fd buf count i m o <->
  if rw_pos_einvalb off (bv_unsigned count) then o = Ok (mkEffect (errno_ret EINVAL) [] []) m []
  else if append_efbigb data count then o = Ok (mkEffect (errno_ret EFBIG) [] []) m []
  else o = Ok (with_copyins [(buf, length bs)] (mkEffect (len_word bs) [] []))
              (with_fds (fd_insert (m_fds m) fd (FdFileA p (append_new_pos data bs off)))
                        (with_fs (fs_set_ino_data (m_fs m) p (file_write data (len_word data) bs)) m)) [].
Proof.
  intros fd buf count i m o p off data bs Hlk Hfs Hrg H0 Hacc Hsrc Hne.
  unfold write_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta. rewrite Hlk.
  unfold write_range_gate. rewrite Hrg, Hacc. cbn [negb].
  destruct (rw_pos_einvalb off (bv_unsigned count)); [apply err_ret_outcome|].
  cbv zeta. rewrite Hfs.
  destruct (append_efbigb data count) eqn:Hef; [apply err_ret_outcome|].
  pose proof (append_count_nz data count Hef H0) as H0'.
  unfold write_file_tail. cbv zeta. rewrite Hsrc, H0'.
  replace (Nat.eqb (length bs) 0) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
  cbn [negb andb]. cbv beta iota.
  unfold write_ledger. rewrite H0'.
  apply set_fs_fds_copy_outcome.
Qed.

(**         (NWriteR, TL 15:20Z option (i)): an append lps refuses (the position test, or the file at the size cap)
    is answered before the copy, so the answer does not depend on the buffer's bytes: [write_filea_outcome] without
    [write_source]. *)
Lemma write_filea_refused_outcome : forall fd buf count i m o p off data,
  fd_lookup (m_fds m) fd = Some (FdFileA p off) -> fs_ino_data (m_fs m) p = data ->
  modeled_rw_range buf count = true -> access_okb buf (bv_unsigned count) = true ->
  rw_pos_einvalb off (bv_unsigned count) = true \/ append_efbigb data count = true ->
  write_spec fd buf count i m o <->
  o = Ok (mkEffect (errno_ret (if rw_pos_einvalb off (bv_unsigned count) then EINVAL else EFBIG)) [] []) m [].
Proof.
  intros fd buf count i m o p off data Hlk Hfs Hrg Hacc Href.
  unfold write_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta. rewrite Hlk.
  unfold write_range_gate. rewrite Hrg, Hacc. cbn [negb].
  destruct (rw_pos_einvalb off (bv_unsigned count)) eqn:Hpos; [apply err_ret_outcome|].
  destruct Href as [Href|Href]; [discriminate Href|].
  cbv zeta. rewrite Hfs, Href. apply err_ret_outcome.
Qed.

(* ------------------------------------------------------------------------- *)
(* openat on #2049: the read-only word and the four write-create words, on   *)
(* ANY name the walk resolves (         h1)                                  *)
(* ------------------------------------------------------------------------- *)

(** What a create arm admits ([Fs.Open.create_wronly], [Fs.Open.open_append]): an errno from
    [openat_errnos], or the lowest free fd bound to [ent], with the file system set to [fs']. *)
Definition create_res (m : Model) (fs' : Fs.Fs) (ent : FdEntry) (o : outcome SyscallEffect) : Prop :=
  (exists e, In e openat_errnos /\ o = Ok (mkEffect (errno_ret e) [] []) m [])
  \/ (fd_lookup (m_fds m) (alloc_fd (m_fds m)) = None
      /\ o = Ok (mkEffect (alloc_fd (m_fds m)) [] [])
                (with_fds (fd_insert (m_fds m) (alloc_fd (m_fds m)) ent) (with_fs fs' m)) []).

Lemma create_outcome : forall m fs' ent i o,
  (alt (e <- errno_from openat_errnos ;; err_ret e)
       (fd <- lowest_fd (m_fds m) ;; set_fs fs' ;; set_fds (fd_insert (m_fds m) fd ent) ;; ret_only fd))%sys
    i m o <-> create_res m fs' ent o.
Proof.
  intros m fs' ent i o. unfold create_res. sys_unfold. split.
  - destruct o as [x m' evs|]; intros H; inv_sys.
    + left. eexists; split; [eassumption|reflexivity].
    + right. split; [assumption|reflexivity].
  - intros [(e & He & ->) | (Hfree & ->)].
    + left. eexists _, _, _, _. split; [exists e; split; [exact He|reflexivity]|]. split; reflexivity.
    + right. eexists _, _, _, _. split; [eexists; split; [split; [exact Hfree|reflexivity]|reflexivity]|].
      split; [|reflexivity].
      do 2 (eexists _, _, _, _; split; [reflexivity|]; split; [|reflexivity]). reflexivity.
Qed.

(** #2049: a create arm takes the new file system AND the inode the descriptor then holds. *)
Lemma create_wronly_outcome : forall fs' ino m i o,
  create_wronly fs' ino m i m o <-> create_res m fs' (FdFileW ino (Z_to_bv 64 0)) o.
Proof. intros fs' ino m i o. unfold create_wronly. apply create_outcome. Qed.

Lemma open_append_outcome : forall fs' ino m i o,
  open_append fs' ino m i m o <-> create_res m fs' (FdFileA ino (Z_to_bv 64 0)) o.
Proof. intros fs' ino m i o. unfold open_append. apply create_outcome. Qed.

(** The words gzio issues to create its file, without [open_ignored_flags]: the sealed mkstemp's and gz_open's
    O_WRONLY|O_CREAT|O_TRUNC ("w"), lps's two exclusive spellings ([is_excl_create]: O_WRONLY|O_CREAT|O_EXCL,
    and gz_open's "wx", O_WRONLY|O_CREAT|O_EXCL|O_TRUNC), O_WRONLY|O_CREAT|O_APPEND ("a"), and
    O_WRONLY|O_CREAT|O_EXCL|O_APPEND ("ax", lps #1760). *)
Definition wcreate_word (fl : Z) : bool :=
  Z.eqb fl wr_create_flags || is_excl_create fl || Z.eqb fl append_create_flags
  || Z.eqb fl excl_append_create_flags.

(** The open words of this hub ([open_shape] values): read-only (0) and the write-create words. *)
Definition oword (fl : Z) : bool := Z.eqb fl 0 || wcreate_word fl.

Lemma oword_cases : forall fl, oword fl = true ->
  fl = 0%Z \/ fl = wr_create_flags \/ fl = excl_create_flags \/ fl = (excl_create_flags + O_TRUNC)%Z \/
  fl = append_create_flags \/ fl = excl_append_create_flags.
Proof.
  intros fl H. unfold oword, wcreate_word, is_excl_create in H.
  repeat (apply orb_true_iff in H as [H|H]); apply Z.eqb_eq in H; tauto.
Qed.

(** The kind bits of a write-create word, and the arm each pair selects. *)
Definition wc_app (fl : Z) : bool := Z.eqb fl append_create_flags || Z.eqb fl excl_append_create_flags.
Definition wc_excl (fl : Z) : bool := is_excl_create fl || Z.eqb fl excl_append_create_flags.

Definition carm (app excl : bool) (r : Fs.Resolved) (m : Model) : Sys SyscallEffect :=
  if app then openat_append_spec excl r m else if excl then openat_excl_spec r m else openat_create_spec r m.

(** The arm [openat_resolved_spec] runs for each of these words. *)
Definition oarm (fl : Z) (r : Fs.Resolved) (m : Model) : Sys SyscallEffect :=
  if Z.eqb fl 0 then openat_read_spec r m else carm (wc_app fl) (wc_excl fl) r m.

(** How the walk of a word ends ([open_walk_mode] of the word itself). *)
Definition oword_md (fl : Z) : Fs.WalkMode := open_walk_mode (Z_to_bv 64 fl).

(** Bits outside [open_ignored_flags] are read through the ignored-bits strip unchanged. *)
Lemma flag_set_ldiff_ign : forall x b, Z.land open_ignored_flags b = 0%Z ->
  flag_set (Z.ldiff x open_ignored_flags) b = flag_set x b.
Proof.
  intros x b H. unfold flag_set. f_equal.
  apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, Z.ldiff_spec.
  assert (Hb : Z.testbit (Z.land open_ignored_flags b) n = false) by (rewrite H; apply Z.bits_0).
  rewrite Z.land_spec in Hb.
  destruct (Z.testbit x n), (Z.testbit open_ignored_flags n), (Z.testbit b n); cbn in *; congruence.
Qed.

(** The facts a raw flag word gives once its shape is one of the hub's words. *)
Lemma oflags_facts : forall flags fl,
  Z.ldiff (bv_unsigned flags) open_ignored_flags = fl -> oword fl = true ->
  open_shape flags = fl /\ open_walk_mode flags = oword_md fl /\ modeled_open_flags flags = true.
Proof.
  intros flags fl Hfl Hw.
  assert (Hsh : open_shape flags = fl).
  { unfold open_shape. rewrite Hfl. apply oword_cases in Hw.
    repeat (destruct Hw as [->|Hw]); [| | | | | rewrite Hw]; reflexivity. }
  split; [exact Hsh|]. split.
  - unfold oword_md, open_walk_mode. cbv zeta.
    rewrite <- !(flag_set_ldiff_ign (bv_unsigned flags)) by reflexivity. rewrite Hfl.
    apply oword_cases in Hw. repeat (destruct Hw as [->|Hw]); [| | | | | rewrite Hw]; reflexivity.
  - unfold modeled_open_flags. cbv zeta. rewrite Hsh. apply oword_cases in Hw.
    repeat (destruct Hw as [->|Hw]); [| | | | | rewrite Hw]; reflexivity.
Qed.

(** THE ANSWER OF A WRITE-CREATE ARM on a resolved name, copy-ins removed. *)
Definition wr_ok_rel (m : Model) (fs' : Fs.Fs) (ent : FdEntry) (rsp : SyscallEffect) (m' : Model) : Prop :=
  (exists e, In e openat_errnos /\ rsp = efferr_r e /\ m' = m)
  \/ (fd_lookup (m_fds m) (alloc_fd (m_fds m)) = None /\ rsp = mkEffect (alloc_fd (m_fds m)) [] [] /\
      m' = with_fds (fd_insert (m_fds m) (alloc_fd (m_fds m)) ent) (with_fs fs' m)).

(** [open_write_existing]: -ETXTBSY first unless a descriptor already holds the inode for writing. *)
Definition txt_rel (m : Model) (ino : Fs.ino) (P : SyscallEffect -> Model -> Prop)
    (rsp : SyscallEffect) (m' : Model) : Prop :=
  (ino_write_held (m_fds m) ino = false /\ rsp = efferr_r ETXTBSY /\ m' = m) \/ P rsp m'.

Definition create_arm_rel (app excl : bool) (m : Model) (r : Fs.Resolved) (rsp : SyscallEffect) (m' : Model)
    : Prop :=
  match r with
  | Fs.RNotDir _ => rsp = efferr_r ENOTDIR /\ m' = m
  | Fs.RAbsent _ => rsp = efferr_r ENOENT /\ m' = m
  | Fs.RLoop => rsp = efferr_r ELOOP /\ m' = m
  | Fs.ROutside => False
  | Fs.RParent _ _ => rsp = efferr_r EISDIR /\ m' = m
  | Fs.RMissing par nm =>
      let ino := create_file_ino (m_fs m) in
      wr_ok_rel m (create_file_fs (m_fs m) (Fs.child_key par nm))
        (if app then FdFileA ino (Z_to_bv 64 0) else FdFileW ino (Z_to_bv 64 0)) rsp m'
  | Fs.RFound k e =>
      if excl then rsp = efferr_r EEXIST /\ m' = m
      else match e with
           | Fs.EDir => rsp = efferr_r EISDIR /\ m' = m
           | Fs.EFile ino =>
               txt_rel m ino
                 (if app then wr_ok_rel m (m_fs m) (FdFileA ino (Z_to_bv 64 0))
                  else wr_ok_rel m (Fs.fs_set_ino_data (m_fs m) ino []) (FdFileW ino (Z_to_bv 64 0))) rsp m'
           | Fs.EDev Fs.DevNull => open_ok_rel m (FdDevNull false true) true rsp m'
           | Fs.EDev Fs.DevUrandom => open_ok_rel m (FdUrandom false true) true rsp m'
           | Fs.ELink _ => rsp = efferr_r ELOOP /\ m' = m
           end
  end.

(** One relation for the five words. *)
Definition oarm_rel (fl : Z) (m : Model) (r : Fs.Resolved) (rsp : SyscallEffect) (m' : Model) : Prop :=
  if Z.eqb fl 0 then resolved_rel m r rsp m' else create_arm_rel (wc_app fl) (wc_excl fl) m r rsp m'.

Definition ores_of (fl : Z) (m : Model) (p : path) : Fs.Resolved :=
  Fs.wr_res (Fs.resolve_res (oword_md fl) (m_fs m) (m_cwd m) p).

Definition oerrs (fl : Z) (m : Model) (p : path) : list Z :=
  walk_errnos (Fs.path_last_kind p) (Fs.resolve_res (oword_md fl) (m_fs m) (m_cwd m) p).

(** EVERY ANSWER of openat at a hub word, copy-ins removed: a refusal of the walk, or the resolved arm's. *)
Definition orel (fl : Z) (p : path) (m : Model) (rsp : SyscallEffect) (m' : Model) : Prop :=
  (exists e, In e (oerrs fl m p) /\ rsp = efferr_r e /\ m' = m) \/ oarm_rel fl m (ores_of fl m p) rsp m'.

(** The old name of the create relation, kept as the node relation's form: an outcome with no event. *)
Definition wcreate_res (fl : Z) (p : path) (m : Model) (o : outcome SyscallEffect) : Prop :=
  match o with
  | Ok eff m' evs => evs = [] /\ orel fl p m eff m'
  | Unmodeled => False
  end.

Lemma oerrs_small : forall fl m p e, In e (oerrs fl m p) -> In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG].
Proof.
  intros fl m p e H. unfold oerrs, walk_errnos in H.
  repeat match goal with
  | H : In _ (_ ++ _) |- _ => apply in_app_iff in H; destruct H as [H|H]
  | H : In _ (if ?b then _ else _) |- _ => destruct b
  | H : In _ (match ?x with _ => _ end) |- _ => destruct x
  | H : In _ [] |- _ => destruct H
  | H : In _ (_ :: _) |- _ => destruct H as [<-|H]
  end; cbn; tauto.
Qed.

Lemma enomem_oerrs : forall fl m p, In ENOMEM (oerrs fl m p).
Proof.
  intros fl m p. unfold oerrs, walk_errnos. apply in_app_iff. left.
  destruct (Fs.path_last_kind p); cbn; tauto.
Qed.

Ltac sys_create_unfold :=
  unfold create_wronly, open_append, open_write_existing in *; sys_open_unfold; sys_unfold.

Lemma wr_ok_sound : forall fs' ent i m ce m' evs,
  (alt (e <- errno_from openat_errnos ;; err_ret e)
       (fd <- lowest_fd (m_fds m) ;; set_fs fs' ;; set_fds (fd_insert (m_fds m) fd ent) ;; ret_only fd))%sys
    i m (Ok ce m' evs) -> evs = [] /\ wr_ok_rel m fs' ent (with_copyins [] ce) m'.
Proof.
  intros fs' ent i m ce m' evs H. apply create_outcome in H. unfold create_res in H.
  destruct H as [(e & He & H) | (Hf & H)]; apply Ok_inj in H as (-> & -> & ->); (split; [reflexivity|]).
  - left. exists e. split; [exact He|split; reflexivity].
  - right. split; [exact Hf|split; reflexivity].
Qed.

Lemma wr_ok_complete : forall fs' ent i m rsp m',
  wr_ok_rel m fs' ent rsp m' ->
  exists ce, with_copyins [] ce = rsp /\
  (alt (e <- errno_from openat_errnos ;; err_ret e)
       (fd <- lowest_fd (m_fds m) ;; set_fs fs' ;; set_fds (fd_insert (m_fds m) fd ent) ;; ret_only fd))%sys
    i m (Ok ce m' []).
Proof.
  intros fs' ent i m rsp m' H.
  destruct H as [(e & He & -> & ->) | (Hf & -> & ->)].
  - exists (efferr_r e). split; [reflexivity|]. apply create_outcome. left. exists e. split; [exact He|reflexivity].
  - exists (mkEffect (alloc_fd (m_fds m)) [] []). split; [reflexivity|]. apply create_outcome. right.
    split; [exact Hf|reflexivity].
Qed.

Lemma err_ret_sound : forall e i m ce m' evs,
  err_ret e i m (Ok ce m' evs) -> evs = [] /\ with_copyins [] ce = efferr_r e /\ m' = m.
Proof. intros e i m ce m' evs H. apply err_ret_outcome in H. apply Ok_inj in H as (-> & -> & ->). auto. Qed.

Lemma err_ret_complete : forall e i m, err_ret e i m (Ok (efferr_r e) m []).
Proof. intros e i m. apply err_ret_outcome. reflexivity. Qed.

Lemma unmodeled_ok : forall {A} i m (x : A) m' evs, ~ unmodeled i m (Ok x m' evs).
Proof. intros A i m x m' evs H. unfold unmodeled in H. discriminate H. Qed.

Lemma devnull_sound : forall k rd wr i m ce m' evs,
  open_devnull k m rd wr i m (Ok ce m' evs) -> evs = [] /\ open_ok_rel m (FdDevNull rd wr) true (with_copyins [] ce) m'.
Proof.
  intros k rd wr i m ce m' evs H. sys_open_unfold. inv_sys; (split; [reflexivity|]).
  all: first [ left; eexists; split; [eassumption|split; reflexivity]
             | right; split; [assumption|split; reflexivity] ].
Qed.

Lemma urandom_sound : forall k rd wr i m ce m' evs,
  open_urandom k m rd wr i m (Ok ce m' evs) -> evs = [] /\ open_ok_rel m (FdUrandom rd wr) true (with_copyins [] ce) m'.
Proof.
  intros k rd wr i m ce m' evs H. sys_open_unfold. inv_sys; (split; [reflexivity|]).
  all: first [ left; eexists; split; [eassumption|split; reflexivity]
             | right; split; [assumption|split; reflexivity] ].
Qed.

Lemma devnull_complete : forall k rd wr i m rsp m',
  open_ok_rel m (FdDevNull rd wr) true rsp m' -> exists ce, with_copyins [] ce = rsp /\ open_devnull k m rd wr i m (Ok ce m' []).
Proof.
  intros k rd wr i m rsp m' H.
  destruct H as [(e & He & -> & ->) | (Hf & -> & ->)];
    [exists (efferr_r e) | exists (mkEffect (alloc_fd (m_fds m)) [] [])]; (split; [reflexivity|]); sys_open_unfold.
  - left; eexists _, _, _, _; split; [exists e; split; [exact He|reflexivity]|]; split; reflexivity.
  - right; eexists _, _, _, _; split; [eexists; split; [split; [exact Hf|reflexivity]|reflexivity]|].
    split; [|reflexivity]; eexists _, _, _, _; repeat split; reflexivity.
Qed.

Lemma urandom_complete : forall k rd wr i m rsp m',
  open_ok_rel m (FdUrandom rd wr) true rsp m' -> exists ce, with_copyins [] ce = rsp /\ open_urandom k m rd wr i m (Ok ce m' []).
Proof.
  intros k rd wr i m rsp m' H.
  destruct H as [(e & He & -> & ->) | (Hf & -> & ->)];
    [exists (efferr_r e) | exists (mkEffect (alloc_fd (m_fds m)) [] [])]; (split; [reflexivity|]); sys_open_unfold.
  - left; eexists _, _, _, _; split; [exists e; split; [exact He|reflexivity]|]; split; reflexivity.
  - right; eexists _, _, _, _; split; [eexists; split; [split; [exact Hf|reflexivity]|reflexivity]|].
    split; [|reflexivity]; eexists _, _, _, _; repeat split; reflexivity.
Qed.

(** [open_write_existing m ino s]: the answers of [s], and -ETXTBSY when no descriptor holds the inode for writing. *)
Lemma txt_sound : forall ino s (P : SyscallEffect -> Model -> Prop) i m ce m' evs,
  (forall ce m' evs, s i m (Ok ce m' evs) -> evs = [] /\ P (with_copyins [] ce) m') ->
  open_write_existing m ino s i m (Ok ce m' evs) -> evs = [] /\ txt_rel m ino P (with_copyins [] ce) m'.
Proof.
  intros ino s P i m ce m' evs Hs H. unfold open_write_existing in H. unfold txt_rel.
  destruct (ino_write_held (m_fds m) ino) eqn:Hh.
  - destruct (Hs _ _ _ H) as [-> HP]. split; [reflexivity|right; exact HP].
  - unfold alt in H. destruct H as [H|H].
    + destruct (err_ret_sound _ _ _ _ _ _ H) as (-> & Hc & ->). split; [reflexivity|left; auto].
    + destruct (Hs _ _ _ H) as [-> HP]. split; [reflexivity|right; exact HP].
Qed.

Lemma txt_complete : forall ino s (P : SyscallEffect -> Model -> Prop) i m rsp m',
  (forall rsp m', P rsp m' -> exists ce, with_copyins [] ce = rsp /\ s i m (Ok ce m' [])) ->
  txt_rel m ino P rsp m' -> exists ce, with_copyins [] ce = rsp /\ open_write_existing m ino s i m (Ok ce m' []).
Proof.
  intros ino s P i m rsp m' Hs H. unfold open_write_existing.
  destruct H as [(Hh & -> & ->) | HP].
  - rewrite Hh. exists (efferr_r ETXTBSY). split; [reflexivity|]. left. apply err_ret_complete.
  - destruct (Hs _ _ HP) as (ce & Hce & H). exists ce. split; [exact Hce|].
    destruct (ino_write_held (m_fds m) ino); [exact H|right; exact H].
Qed.

Lemma carm_sound : forall app excl r i m ce m' evs,
  carm app excl r m i m (Ok ce m' evs) -> evs = [] /\ create_arm_rel app excl m r (with_copyins [] ce) m'.
Proof.
  intros app excl r i m ce m' evs H.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    destruct app, excl; unfold carm in H;
    cbn [openat_create_spec openat_excl_spec openat_append_spec] in H;
    unfold create_arm_rel; cbv beta iota zeta.
  all: first
    [ exact (wr_ok_sound _ _ _ _ _ _ _ H)
    | exact (devnull_sound _ _ _ _ _ _ _ _ H)
    | exact (urandom_sound _ _ _ _ _ _ _ _ H)
    | exact (False_ind _ (unmodeled_ok _ _ _ _ _ H))
    | apply (txt_sound _ _ _ _ _ _ _ _ (fun ce0 m0 evs0 H0 => wr_ok_sound _ _ _ _ _ _ _ H0) H)
    | destruct (err_ret_sound _ _ _ _ _ _ H) as (-> & Hc & ->); split; [reflexivity|split; [exact Hc|reflexivity]] ].
Qed.

Lemma carm_complete : forall app excl r i m rsp m',
  create_arm_rel app excl m r rsp m' -> exists ce, with_copyins [] ce = rsp /\ carm app excl r m i m (Ok ce m' []).
Proof.
  intros app excl r i m rsp m' H.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    destruct app, excl; unfold create_arm_rel in H; cbv beta iota zeta in H; unfold carm;
    cbn [openat_create_spec openat_excl_spec openat_append_spec]; try contradiction.
  all: first
    [ destruct H as [-> ->]; eexists; split; [|apply err_ret_complete]; reflexivity
    | exact (wr_ok_complete _ _ _ _ _ _ H)
    | exact (devnull_complete _ _ _ _ _ _ _ H)
    | exact (urandom_complete _ _ _ _ _ _ _ H)
    | (eapply txt_complete; [|exact H]; intros rsp0 m0 H0; exact (wr_ok_complete _ _ _ _ _ _ H0)) ].
Qed.

(** Every error answer of a create arm leaves the model alone. *)
Lemma carm_err : forall app excl r i m e m1 evs1, In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG] ->
  carm app excl r m i m (Ok (efferr_r e) m1 evs1) -> m1 = m /\ evs1 = [].
Proof.
  intros app excl r i m e m1 evs1 He H. destruct (carm_sound _ _ _ _ _ _ _ _ H) as [-> Hr]. split; [|reflexivity].
  destruct r as [k e0| | | | | |]; [destruct e0 as [ino| |d|b]; [| |destruct d|] | | | | | |];
    destruct app, excl; unfold create_arm_rel in Hr; cbv beta iota zeta in Hr; try contradiction;
    try (destruct Hr as [_ ->]; reflexivity); unfold txt_rel, wr_ok_rel, open_ok_rel in Hr.
  all: repeat match type of Hr with
         | (_ /\ _ /\ ?a = ?b) \/ _ => destruct Hr as [(_ & _ & ->) | Hr]; [reflexivity|]
         | (exists _, _) \/ _ => destruct Hr as [(e1 & _ & _ & ->) | Hr]; [reflexivity|]
         end.
  all: destruct Hr as (_ & Heq & _); exfalso; injection Heq as Heq; exact (alloc_fd_not_errno _ _ He (eq_sym Heq)).
Qed.

(** Is [r] answered by the arm (not declined)? *)
Lemma carm_modeled : forall app excl r i m, res_modeled r -> ~ carm app excl r m i m Unmodeled.
Proof.
  intros app excl r i m Hm H.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    destruct app, excl; unfold carm in H; cbn [openat_create_spec openat_excl_spec openat_append_spec] in H;
    cbn [res_modeled] in Hm; try contradiction;
    try (unfold open_write_existing in H; destruct (ino_write_held (m_fds m) ino));
    sys_create_unfold; inv_sys; discriminate.
Qed.

(** The outcomes a create word's arm answers: every outcome but [Fs.ROutside].  A create walk that ends in
    [Fs.RParent] (the last name ends in a separator) is -EISDIR in each create arm ([create_arm_rel], as
    [Sys/Fs/Open.v]'s [openat_create_spec], [openat_excl_spec] and [openat_append_spec] answer it);
    [res_modeled] is the read word's test. *)
Definition cres_modeled (r : Fs.Resolved) : Prop :=
  match r with Fs.ROutside => False | _ => True end.

Lemma res_cres_modeled : forall r, res_modeled r -> cres_modeled r.
Proof. intros r H. destruct r; cbn in *; tauto. Qed.

(** [carm_modeled] on every outcome [cres_modeled] admits. *)
Lemma carm_modeled_c : forall app excl r i m, cres_modeled r -> ~ carm app excl r m i m Unmodeled.
Proof.
  intros app excl r i m Hm H.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    destruct app, excl; unfold carm in H; cbn [openat_create_spec openat_excl_spec openat_append_spec] in H;
    cbn [cres_modeled] in Hm; try contradiction;
    try (unfold open_write_existing in H; destruct (ino_write_held (m_fds m) ino));
    sys_create_unfold; inv_sys; discriminate.
Qed.

Section OGen.
  Variables (dirfd pathp flags : word) (i : SyscallInput) (m : Model) (p : path) (fl : Z).
  Hypotheses (Hdir : dirfd = AT_FDCWD32) (Hfl : Z.ldiff (bv_unsigned flags) open_ignored_flags = fl)
    (Hw : oword fl = true)
    (Hp : read_cstr (in_mem i) pathp = CstrOk p) (Hne : p <> [])
    (Hpfd : proc_self_fd p = None) (Hfree : lowest_fd_none (m_fds m) = false).

  Lemma obody_iff : forall o,
    openat_body_spec i m dirfd pathp flags i m o <-> oarm fl (ores_of fl m p) m i m o.
  Proof.
    intros o. destruct (oflags_facts _ _ Hfl Hw) as (Hsh & Hmd & _).
    unfold openat_body_spec. rewrite Hp.
    replace (path_eqb p []) with false by (destruct p; [congruence|reflexivity]).
    rewrite Hdir, bv_eqb_refl. cbn [negb]. unfold openat_resolved_spec. rewrite Hpfd, Hmd, Hsh.
    unfold Fs.resolve, ores_of. cbv zeta.
    pose proof (oword_cases _ Hw) as Hc.
    repeat (destruct Hc as [E|Hc]; [rewrite E; reflexivity|]). rewrite Hc. reflexivity.
  Qed.

  Lemma o_fetched : openat_name_fetched i pathp = true.
  Proof. unfold openat_name_fetched. rewrite Hp. destruct p; [congruence|reflexivity]. Qed.

  Lemma o_reached : walk_reached (open_walk_mode flags) i m pathp = Some (oerrs fl m p).
  Proof.
    destruct (oflags_facts _ _ Hfl Hw) as (_ & Hmd & _). unfold walk_reached. rewrite Hp.
    replace (path_eqb p []) with false by (destruct p; [congruence|reflexivity]).
    rewrite Hmd. reflexivity.
  Qed.

  Lemma o_core_iff : forall o,
    openat_core_spec dirfd pathp flags i m o <->
    walk_refusals (open_walk_mode flags) pathp (openat_body_spec i m dirfd pathp flags) i m o.
  Proof.
    intros o. destruct (oflags_facts _ _ Hfl Hw) as (_ & _ & Hmod).
    unfold openat_core_spec. split; intros H.
    - apply bind_input_model in H. rewrite Hmod, o_fetched, Hfree in H. cbn [negb andb] in H. exact H.
    - apply bind_input_model. rewrite Hmod, o_fetched, Hfree. cbn [negb andb]. exact H.
  Qed.

  Lemma oarm_sound : forall r ce m' evs,
    oarm fl r m i m (Ok ce m' evs) -> evs = [] /\ oarm_rel fl m r (with_copyins [] ce) m'.
  Proof.
    intros r ce m' evs H. unfold oarm in H. unfold oarm_rel.
    destruct (Z.eqb fl 0); [exact (read_arm_sound i m r ce m' evs H) | exact (carm_sound _ _ _ _ _ _ _ _ H)].
  Qed.

  Lemma oarm_complete : forall r rsp m',
    oarm_rel fl m r rsp m' -> exists ce, with_copyins [] ce = rsp /\ oarm fl r m i m (Ok ce m' []).
  Proof.
    intros r rsp m' H. unfold oarm_rel in H. unfold oarm.
    destruct (Z.eqb fl 0); [exact (read_arm_complete i m r rsp m' H) | exact (carm_complete _ _ _ _ _ _ _ H)].
  Qed.

  Lemma oarm_err : forall r e m1 evs1, In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG] ->
    oarm fl r m i m (Ok (efferr_r e) m1 evs1) -> m1 = m /\ evs1 = [].
  Proof.
    intros r e m1 evs1 He H. unfold oarm in H.
    destruct (Z.eqb fl 0); [exact (read_arm_err i m r e m1 evs1 He H) | exact (carm_err _ _ _ _ _ _ _ _ He H)].
  Qed.

  Lemma oarm_modeled : forall r, res_modeled r -> ~ oarm fl r m i m Unmodeled.
  Proof.
    intros r Hm H. unfold oarm in H. destruct (Z.eqb fl 0).
    - revert Hm H. destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
        cbn [res_modeled openat_read_spec]; intros Hm Hu; sys_open_unfold; inv_sys; try contradiction;
        discriminate.
    - exact (carm_modeled _ _ _ _ _ Hm H).
  Qed.

  Lemma openat_o_sound : forall eff m' evs,
    openat_spec dirfd pathp flags i m (Ok eff m' evs) -> evs = [] /\ orel fl p m (with_copyins [] eff) m'.
  Proof.
    intros eff m' evs H. unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H.
    unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & He & Ho & _)].
    - apply record_copyins_iff in H. destruct H as (ce & Hc & ->).
      apply o_core_iff in Hc. unfold walk_refusals in Hc.
      destruct Hc as [Hb | (_ & es & e & Hwr & Hin & Ho & _)].
      + apply obody_iff in Hb. destruct (oarm_sound _ _ _ _ Hb) as [-> Hr].
        split; [reflexivity|]. right. exact Hr.
      + rewrite o_reached in Hwr. apply Some_inj' in Hwr. subst es.
        apply Ok_inj in Ho as (-> & -> & ->). split; [reflexivity|]. left. exists e.
        split; [exact Hin|split; reflexivity].
    - apply Ok_inj in Ho as (-> & -> & ->). split; [reflexivity|]. left.
      cbn in He. destruct He as [<- | []]. exists ENOMEM. split; [apply enomem_oerrs|split; reflexivity].
  Qed.

  Lemma openat_o_complete : forall rsp m',
    res_modeled (ores_of fl m p) ->
    orel fl p m rsp m' -> exists eff, with_copyins [] eff = rsp /\ openat_spec dirfd pathp flags i m (Ok eff m' []).
  Proof.
    intros rsp m' Hmodl Hrel.
    set (R := [(pathp, cstr_access_len_aux (in_mem i) pathp path_max)]).
    assert (Hnu : ~ openat_body_spec i m dirfd pathp flags i m Unmodeled).
    { intros Hu. apply obody_iff in Hu. exact (oarm_modeled _ Hmodl Hu). }
    assert (Hcore : exists ce, with_copyins [] ce = rsp /\ openat_core_spec dirfd pathp flags i m (Ok ce m' [])).
    { destruct Hrel as [(e & He & -> & ->) | Hr].
      - destruct (Classical_Prop.classic (exists m1 evs1,
                    openat_body_spec i m dirfd pathp flags i m (Ok (efferr_r e) m1 evs1))) as [(m1 & evs1 & Hb) | Hnb].
        + pose proof Hb as Hb'. apply obody_iff in Hb'.
          destruct (oarm_err _ _ _ _ (oerrs_small _ _ _ _ He) Hb') as [-> ->].
          exists (efferr_r e). split; [reflexivity|]. apply o_core_iff. left. exact Hb.
        + exists (efferr_r e). split; [reflexivity|]. apply o_core_iff. right.
          split; [exact Hnu|]. exists (oerrs fl m p), e.
          split; [|split; [exact He|split; [reflexivity|]]].
          * exact o_reached.
          * intros m1 evs1 Hb. apply Hnb. exists m1, evs1. exact Hb.
      - destruct (oarm_complete _ _ _ Hr) as (ce & Hce & Hb). exists ce. split; [exact Hce|].
        apply o_core_iff. left. apply obody_iff. exact Hb. }
    destruct Hcore as (ce & Hce & Hc).
    exists (with_copyins (R ++ eff_copyins ce) ce). split; [rewrite <- Hce; reflexivity|].
    unfold openat_spec. apply bind_input_iff. unfold getname_refusals. left.
    apply record_copyins_ok. exact Hc.
  Qed.

  Lemma openat_o_modeled :
    res_modeled (ores_of fl m p) -> ~ openat_spec dirfd pathp flags i m Unmodeled.
  Proof.
    intros Hmodl H. unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H.
    unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & _ & Ho & _)]; [|discriminate Ho].
    apply record_copyins_iff in H. cbn [after_copyins] in H. apply o_core_iff in H.
    unfold walk_refusals in H. destruct H as [H | (_ & es & e & _ & _ & Ho & _)]; [|discriminate Ho].
    apply obody_iff in H. exact (oarm_modeled _ Hmodl H).
  Qed.

  (** The create words on every outcome [cres_modeled] admits ([Fs.RParent] included): [oarm_modeled],
      [openat_o_complete] and [openat_o_modeled] with [carm_modeled_c] in place of [carm_modeled]. *)
  Lemma oarm_modeled_c : forall r, Z.eqb fl 0 = false -> cres_modeled r -> ~ oarm fl r m i m Unmodeled.
  Proof. intros r E Hm H. unfold oarm in H. rewrite E in H. exact (carm_modeled_c _ _ _ _ _ Hm H). Qed.

  Lemma openat_o_complete_c : forall rsp m',
    Z.eqb fl 0 = false -> cres_modeled (ores_of fl m p) ->
    orel fl p m rsp m' -> exists eff, with_copyins [] eff = rsp /\ openat_spec dirfd pathp flags i m (Ok eff m' []).
  Proof.
    intros rsp m' E0 Hmodl Hrel.
    set (R := [(pathp, cstr_access_len_aux (in_mem i) pathp path_max)]).
    assert (Hnu : ~ openat_body_spec i m dirfd pathp flags i m Unmodeled).
    { intros Hu. apply obody_iff in Hu. exact (oarm_modeled_c _ E0 Hmodl Hu). }
    assert (Hcore : exists ce, with_copyins [] ce = rsp /\ openat_core_spec dirfd pathp flags i m (Ok ce m' [])).
    { destruct Hrel as [(e & He & -> & ->) | Hr].
      - destruct (Classical_Prop.classic (exists m1 evs1,
                    openat_body_spec i m dirfd pathp flags i m (Ok (efferr_r e) m1 evs1))) as [(m1 & evs1 & Hb) | Hnb].
        + pose proof Hb as Hb'. apply obody_iff in Hb'.
          destruct (oarm_err _ _ _ _ (oerrs_small _ _ _ _ He) Hb') as [-> ->].
          exists (efferr_r e). split; [reflexivity|]. apply o_core_iff. left. exact Hb.
        + exists (efferr_r e). split; [reflexivity|]. apply o_core_iff. right.
          split; [exact Hnu|]. exists (oerrs fl m p), e.
          split; [|split; [exact He|split; [reflexivity|]]].
          * exact o_reached.
          * intros m1 evs1 Hb. apply Hnb. exists m1, evs1. exact Hb.
      - destruct (oarm_complete _ _ _ Hr) as (ce & Hce & Hb). exists ce. split; [exact Hce|].
        apply o_core_iff. left. apply obody_iff. exact Hb. }
    destruct Hcore as (ce & Hce & Hc).
    exists (with_copyins (R ++ eff_copyins ce) ce). split; [rewrite <- Hce; reflexivity|].
    unfold openat_spec. apply bind_input_iff. unfold getname_refusals. left.
    apply record_copyins_ok. exact Hc.
  Qed.

  Lemma openat_o_modeled_c :
    Z.eqb fl 0 = false -> cres_modeled (ores_of fl m p) -> ~ openat_spec dirfd pathp flags i m Unmodeled.
  Proof.
    intros E0 Hmodl H. unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H.
    unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & _ & Ho & _)]; [|discriminate Ho].
    apply record_copyins_iff in H. cbn [after_copyins] in H. apply o_core_iff in H.
    unfold walk_refusals in H. destruct H as [H | (_ & es & e & _ & _ & Ho & _)]; [|discriminate Ho].
    apply obody_iff in H. exact (oarm_modeled_c _ E0 Hmodl H).
  Qed.
End OGen.

(* ------------------------------------------------------------------------- *)
(* unlinkat on #2049 (no AT_REMOVEDIR), on ANY name the parent walk resolves *)
(* ------------------------------------------------------------------------- *)

Lemma unmodeled_outcome : forall i m (o : outcome SyscallEffect), unmodeled i m o <-> o = Unmodeled.
Proof. intros. unfold unmodeled. reflexivity. Qed.

(** The answers of [Fs.Namei.unlinkat_file_spec] on a resolved name, copy-ins removed. *)
Definition unlink_arm_rel (m : Model) (r : Fs.Resolved) (lk : Fs.LastKind) (ts : bool)
    (rsp : SyscallEffect) (m' : Model) : Prop :=
  match r with
  | Fs.RNotDir _ => rsp = efferr_r ENOTDIR /\ m' = m
  | Fs.RAbsent _ => rsp = efferr_r ENOENT /\ m' = m
  | Fs.RLoop => rsp = efferr_r ELOOP /\ m' = m
  | Fs.RParent _ _ => False
  | Fs.ROutside => False
  | Fs.RMissing _ _ =>
      match unlink_nonnorm_errno lk with
      | Some e => rsp = efferr_r e /\ m' = m
      | None => (exists e, In e unlink_before_slashes_errnos /\ rsp = efferr_r e /\ m' = m)
                \/ (rsp = efferr_r ENOENT /\ m' = m)
      end
  | Fs.RFound k e =>
      match unlink_nonnorm_errno lk with
      | Some er => rsp = efferr_r er /\ m' = m
      | None =>
          match e with
          | Fs.EDir =>
              if ts then (exists er, In er unlink_before_slashes_errnos /\ rsp = efferr_r er /\ m' = m)
                         \/ (rsp = efferr_r EISDIR /\ m' = m)
              else (exists er, In er unlink_before_type_errnos /\ rsp = efferr_r er /\ m' = m)
                   \/ (rsp = efferr_r EISDIR /\ m' = m)
          | Fs.EDev _ => False
          | Fs.EFile ino =>
              if ts then (exists er, In er unlink_before_slashes_errnos /\ rsp = efferr_r er /\ m' = m)
                         \/ (rsp = efferr_r ENOTDIR /\ m' = m)
              else (exists er, In er unlinkat_errnos /\ rsp = efferr_r er /\ m' = m)
                   \/ (rsp = mkEffect (Z_to_bv 64 0) [] [] /\
                       m' = with_fs (Fs.fs_unlink_file (m_fs m) k ino (ino_held (m_fds m) ino)) m)
          | Fs.ELink _ =>
              if ts then (exists er, In er unlink_before_slashes_errnos /\ rsp = efferr_r er /\ m' = m)
                         \/ (rsp = efferr_r ENOTDIR /\ m' = m)
              else (exists er, In er unlinkat_errnos /\ rsp = efferr_r er /\ m' = m)
                   \/ (rsp = mkEffect (Z_to_bv 64 0) [] [] /\ m' = with_fs (fs_remove (m_fs m) k) m)
          end
      end
  end.

(** What the arm does not decline. *)
Definition ures_modeled (r : Fs.Resolved) : Prop :=
  match r with
  | Fs.ROutside | Fs.RParent _ _ => False
  | Fs.RFound _ (Fs.EDev _) => False
  | _ => True
  end.

Definition ures_of (m : Model) (p : path) : Fs.Resolved * Fs.LastKind * bool :=
  Fs.resolve_parent (m_fs m) (m_cwd m) p.

Definition uerrs (m : Model) (p : path) : list Z :=
  walk_errnos (Fs.path_last_kind p) (Fs.resolve_res Fs.WalkParent (m_fs m) (m_cwd m) p).

(** EVERY ANSWER of unlinkat(AT_FDCWD, p, 0), copy-ins removed: a refusal of the parent walk, or the arm's. *)
Definition urel (p : path) (m : Model) (rsp : SyscallEffect) (m' : Model) : Prop :=
  (exists e, In e (uerrs m p) /\ rsp = efferr_r e /\ m' = m)
  \/ (let '(r, lk, ts) := ures_of m p in unlink_arm_rel m r lk ts rsp m').

(** The node relation's form (the old name): AT_REMOVEDIR is not a hub node on #2049. *)
Definition unlink_res (rmdir : bool) (p : path) (m : Model) (o : outcome SyscallEffect) : Prop :=
  if rmdir then False
  else match o with
       | Ok eff m' evs => evs = [] /\ urel p m eff m'
       | Unmodeled => False
       end.

Lemma uerrs_small : forall m p e, In e (uerrs m p) -> In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG].
Proof.
  intros m p e H. unfold uerrs, walk_errnos in H.
  repeat match goal with
  | H : In _ (_ ++ _) |- _ => apply in_app_iff in H; destruct H as [H|H]
  | H : In _ (if ?b then _ else _) |- _ => destruct b
  | H : In _ (match ?x with _ => _ end) |- _ => destruct x
  | H : In _ [] |- _ => destruct H
  | H : In _ (_ :: _) |- _ => destruct H as [<-|H]
  end; cbn; tauto.
Qed.

Lemma enomem_uerrs : forall m p, In ENOMEM (uerrs m p).
Proof.
  intros m p. unfold uerrs, walk_errnos. apply in_app_iff. left.
  destruct (Fs.path_last_kind p); cbn; tauto.
Qed.

Lemma errs_alt_iff : forall L (s : Sys SyscallEffect) i m o,
  (alt (er <- errno_from L ;; err_ret er) s)%sys i m o <->
  (exists e, In e L /\ o = Ok (efferr_r e) m []) \/ s i m o.
Proof.
  intros L s i m o. unfold alt at 1. split.
  - intros [H|H]; [left|right; exact H].
    sys_unfold. destruct o as [x m' evs|]; inv_sys. eexists; split; [eassumption|reflexivity].
  - intros [(e & He & ->)|H]; [left|right; exact H].
    sys_unfold. eexists _, _, _, _. split; [exists e; split; [exact He|reflexivity]|]. split; reflexivity.
Qed.

Lemma set_fs_ret_outcome : forall fs' r i m o,
  (set_fs fs' ;; ret_only r)%sys i m o <-> o = Ok (mkEffect r [] []) (with_fs fs' m) [].
Proof.
  intros fs' r i m o. sys_unfold. split.
  - destruct o as [x m' evs|]; intros H; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. repeat split; reflexivity.
Qed.

Lemma uarm_iff : forall r lk ts i m o, ures_modeled r ->
  unlinkat_file_spec r lk ts m i m o <-> exists rsp m', o = Ok rsp m' [] /\ unlink_arm_rel m r lk ts rsp m'.
Proof.
  intros r lk ts i m o Hm.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b] | | | | | |]; cbn [ures_modeled] in Hm;
    try contradiction; cbn [unlinkat_file_spec]; unfold unlink_arm_rel; cbv beta iota zeta;
    try (destruct (unlink_nonnorm_errno lk) as [er|]); try destruct ts;
    unfold unlink_file_spec, unlink_remove_spec; rewrite ?errs_alt_iff, ?err_ret_outcome, ?set_fs_ret_outcome.
  all: split;
    [ intros H; repeat (destruct H as [H|H]);
      try (destruct H as (e0 & He0 & ->)); try (rewrite H); eexists _, _; (split; [reflexivity|]);
      first [ split; reflexivity | left; eexists; split; [eassumption|split; reflexivity]
            | right; split; reflexivity ]
    | intros (rsp & m' & -> & H); repeat (destruct H as [H|H]);
      try (destruct H as (e0 & He0 & -> & ->)); try (destruct H as [-> ->]);
      first [ reflexivity | left; eexists; split; [eassumption|reflexivity] | right; reflexivity ] ].
Qed.

Lemma uarm_sound : forall r lk ts i m ce m' evs, ures_modeled r ->
  unlinkat_file_spec r lk ts m i m (Ok ce m' evs) -> evs = [] /\ unlink_arm_rel m r lk ts (with_copyins [] ce) m'.
Proof.
  intros r lk ts i m ce m' evs Hm H. apply (uarm_iff r lk ts i m _ Hm) in H.
  destruct H as (rsp & m1 & E & Hr). apply Ok_inj in E as (-> & -> & ->). split; [reflexivity|].
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b] | | | | | |]; cbn [ures_modeled] in Hm;
    try contradiction; unfold unlink_arm_rel in Hr |- *; cbv beta iota zeta in Hr |- *;
    try (destruct (unlink_nonnorm_errno lk) as [er|]); try destruct ts;
    repeat (destruct Hr as [Hr|Hr]); try (destruct Hr as (e0 & He0 & -> & ->)); try (destruct Hr as [-> ->]).
  all: first [ split; reflexivity | left; eexists; split; [eassumption|split; reflexivity]
             | right; split; reflexivity ].
Qed.

Lemma uarm_complete : forall r lk ts i m rsp m', ures_modeled r ->
  unlink_arm_rel m r lk ts rsp m' -> exists ce, with_copyins [] ce = rsp /\ unlinkat_file_spec r lk ts m i m (Ok ce m' []).
Proof.
  intros r lk ts i m rsp m' Hm H. exists rsp. split.
  - destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b] | | | | | |]; cbn [ures_modeled] in Hm;
      try contradiction; unfold unlink_arm_rel in H; cbv beta iota zeta in H;
      try (destruct (unlink_nonnorm_errno lk) as [er|]); try destruct ts;
      repeat (destruct H as [H|H]); try (destruct H as (e0 & He0 & -> & ->)); try (destruct H as [-> ->]);
      reflexivity.
  - apply (uarm_iff r lk ts i m _ Hm). exists rsp, m'. split; [reflexivity|exact H].
Qed.

Lemma zero_not_errno : forall e, In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG] ->
  mkEffect (Z_to_bv 64 0) [] [] <> efferr_r e.
Proof.
  intros e He Heq. pose proof (f_equal eff_ret Heq) as H1. change (Z_to_bv 64 0 = errno_ret e) in H1.
  pose proof (errno_big e He) as H. rewrite <- H1 in H. change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in H. lia.
Qed.

Lemma uarm_err : forall r lk ts i m e m1 evs1, ures_modeled r -> In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG] ->
  unlinkat_file_spec r lk ts m i m (Ok (efferr_r e) m1 evs1) -> m1 = m /\ evs1 = [].
Proof.
  intros r lk ts i m e m1 evs1 Hm He H. destruct (uarm_sound _ _ _ _ _ _ _ _ Hm H) as [-> Hr]. split; [|reflexivity].
  change (with_copyins [] (efferr_r e)) with (efferr_r e) in Hr.
  destruct r as [k e0| | | | | |]; [destruct e0 as [ino| |d|b] | | | | | |]; cbn [ures_modeled] in Hm;
    try contradiction; unfold unlink_arm_rel in Hr; cbv beta iota zeta in Hr;
    try (destruct (unlink_nonnorm_errno lk) as [er|]); try destruct ts;
    repeat (destruct Hr as [Hr|Hr]); try (destruct Hr as (e1 & _ & _ & ->); reflexivity);
    try (destruct Hr as [_ ->]; reflexivity).
  all: destruct Hr as [Heq _]; exfalso; exact (zero_not_errno e He (eq_sym Heq)).
Qed.

Lemma uarm_modeled : forall r lk ts i m, ures_modeled r -> ~ unlinkat_file_spec r lk ts m i m Unmodeled.
Proof.
  intros r lk ts i m Hm H. apply (uarm_iff r lk ts i m _ Hm) in H. destruct H as (rsp & m' & E & _). discriminate E.
Qed.

Section UGen.
  Variables (dirfd pathp flags : word) (i : SyscallInput) (m : Model) (p : path).
  Hypotheses (Hdir : dirfd = AT_FDCWD32) (Hfl : bv_unsigned (flag32 flags) = 0%Z)
    (Hp : read_cstr (in_mem i) pathp = CstrOk p) (Hne : p <> []).

  Lemma u_modeled_flags : modeled_unlink_flags flags = true.
  Proof. unfold modeled_unlink_flags. rewrite Hfl. reflexivity. Qed.

  Lemma u_rmdir : unlink_rmdir flags = false.
  Proof. unfold unlink_rmdir. rewrite Hfl. reflexivity. Qed.

  Lemma ubody_iff : forall o,
    unlinkat_body_spec dirfd pathp flags i m i m o <->
    (let '(r, lk, ts) := ures_of m p in unlinkat_file_spec r lk ts m) i m o.
  Proof.
    intros o. unfold unlinkat_body_spec. rewrite Hp.
    replace (path_eqb p []) with false by (destruct p; [congruence|reflexivity]).
    rewrite Hdir, bv_eqb_refl. cbn [negb]. unfold ures_of.
    destruct (Fs.resolve_parent (m_fs m) (m_cwd m) p) as [[r lk] ts]. rewrite u_rmdir. reflexivity.
  Qed.

  Lemma u_reached : walk_reached Fs.WalkParent i m pathp = Some (uerrs m p).
  Proof.
    unfold walk_reached. rewrite Hp.
    replace (path_eqb p []) with false by (destruct p; [congruence|reflexivity]). reflexivity.
  Qed.

  Lemma u_spec_iff : forall o,
    unlinkat_spec dirfd pathp flags i m o <->
    getname_refusals [] pathp
      (record_copyins [(pathp, cstr_access_len_aux (in_mem i) pathp path_max)]
         (walk_refusals Fs.WalkParent pathp (unlinkat_body_spec dirfd pathp flags i m))) i m o.
  Proof.
    intros o. unfold unlinkat_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
    rewrite u_modeled_flags. reflexivity.
  Qed.

  Hypothesis (Hmodl : let '(r, _, _) := ures_of m p in ures_modeled r).

  Lemma unlinkat_u_sound : forall eff m' evs,
    unlinkat_spec dirfd pathp flags i m (Ok eff m' evs) -> evs = [] /\ urel p m (with_copyins [] eff) m'.
  Proof.
    intros eff m' evs H. apply u_spec_iff in H. unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & He & Ho & _)].
    - apply record_copyins_iff in H. destruct H as (ce & Hc & ->).
      unfold walk_refusals in Hc.
      destruct Hc as [Hb | (_ & es & e & Hwr & Hin & Ho & _)].
      + apply ubody_iff in Hb. unfold urel. revert Hmodl Hb. destruct (ures_of m p) as [[r lk] ts].
        intros Hm Hb. destruct (uarm_sound _ _ _ _ _ _ _ _ Hm Hb) as [-> Hr].
        split; [reflexivity|]. right. exact Hr.
      + rewrite u_reached in Hwr. apply Some_inj' in Hwr. subst es.
        apply Ok_inj in Ho as (-> & -> & ->). split; [reflexivity|]. left. exists e.
        split; [exact Hin|split; reflexivity].
    - apply Ok_inj in Ho as (-> & -> & ->). split; [reflexivity|]. left.
      cbn in He. destruct He as [<- | []]. exists ENOMEM. split; [apply enomem_uerrs|split; reflexivity].
  Qed.

  Lemma unlinkat_u_complete : forall rsp m',
    urel p m rsp m' -> exists eff, with_copyins [] eff = rsp /\ unlinkat_spec dirfd pathp flags i m (Ok eff m' []).
  Proof.
    intros rsp m' Hrel.
    set (R := [(pathp, cstr_access_len_aux (in_mem i) pathp path_max)]).
    assert (Hnu : ~ unlinkat_body_spec dirfd pathp flags i m i m Unmodeled).
    { intros Hu. apply ubody_iff in Hu. revert Hmodl Hu. destruct (ures_of m p) as [[r lk] ts].
      intros Hm Hu. exact (uarm_modeled _ _ _ _ _ Hm Hu). }
    assert (Hcore : exists ce, with_copyins [] ce = rsp /\
              walk_refusals Fs.WalkParent pathp (unlinkat_body_spec dirfd pathp flags i m) i m (Ok ce m' [])).
    { destruct Hrel as [(e & He & -> & ->) | Hr].
      - destruct (Classical_Prop.classic (exists m1 evs1,
                    unlinkat_body_spec dirfd pathp flags i m i m (Ok (efferr_r e) m1 evs1))) as [(m1 & evs1 & Hb) | Hnb].
        + pose proof Hb as Hb'. apply ubody_iff in Hb'. revert Hmodl Hb'. destruct (ures_of m p) as [[r lk] ts].
          intros Hm Hb'. destruct (uarm_err _ _ _ _ _ _ _ _ Hm (uerrs_small _ _ _ He) Hb') as [-> ->].
          exists (efferr_r e). split; [reflexivity|]. left. exact Hb.
        + exists (efferr_r e). split; [reflexivity|]. right.
          split; [exact Hnu|]. exists (uerrs m p), e.
          split; [|split; [exact He|split; [reflexivity|]]].
          * exact u_reached.
          * intros m1 evs1 Hb. apply Hnb. exists m1, evs1. exact Hb.
      - revert Hmodl Hr. pose proof ubody_iff as Hbi. revert Hbi. destruct (ures_of m p) as [[r lk] ts].
        intros Hbi Hm Hr. destruct (uarm_complete _ _ _ i _ _ _ Hm Hr) as (ce & Hce & Hb).
        exists ce. split; [exact Hce|]. left. apply Hbi. exact Hb. }
    destruct Hcore as (ce & Hce & Hc).
    exists (with_copyins (R ++ eff_copyins ce) ce). split; [rewrite <- Hce; reflexivity|].
    apply u_spec_iff. unfold getname_refusals. left.
    apply record_copyins_ok. exact Hc.
  Qed.

  Lemma unlinkat_u_modeled : ~ unlinkat_spec dirfd pathp flags i m Unmodeled.
  Proof.
    intros H. apply u_spec_iff in H. unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & _ & Ho & _)]; [|discriminate Ho].
    apply record_copyins_iff in H. cbn [after_copyins] in H.
    unfold walk_refusals in H. destruct H as [H | (_ & es & e & _ & _ & Ho & _)]; [|discriminate Ho].
    apply ubody_iff in H. revert Hmodl H. destruct (ures_of m p) as [[r lk] ts].
    intros Hm H. exact (uarm_modeled _ _ _ _ _ Hm H).
  Qed.
End UGen.
