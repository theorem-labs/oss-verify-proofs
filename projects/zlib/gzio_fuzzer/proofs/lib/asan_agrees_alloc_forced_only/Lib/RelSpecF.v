(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: munmap_exact_outcome's errno refusal and mmap_fixed_destroyed_next ledger, the channel reader premise of the write and writev outcomes and write's access_ok premise, solve_iirr's fd-lookup match for file-backed mmap, and unlinkat's AT_REMOVEDIR arm as an alt. *)
(* Modified by Theorem Labs, 2026-11: made from projects/libpcap/fuzz_pcap/proofs/lib/E2/Lib/RelSpec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its numbers changed; 301 of its 374 lines of code are new or changed and 1444 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Lib/RelSpecF.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import RelSpec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition append_max_bytes : Z := 2 ^ 63 - 1.
Definition EFBIG : Z := 27%Z.
Definition append_efbigb (data : list byte) (count : word) : bool := false.
Definition append_count (data : list byte) (count : word) : word := count.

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

(** The path and offset of a file fd, of any of the four file kinds. *)
Definition fe_file (e : FdEntry) : option (path * word) :=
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
  fd_lookup (m_fds m) fd = Some e -> fe_file e = Some (p, cur) -> fs_lookup (m_fs m) p = Some data ->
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
  (* the linux-process-semantics model's FdEntry has 14 kinds (FdStream, FdEventfd, FdDgram, FdAnon added) *)
  destruct e as [ch|p0 c0|p0 c0|p0 c0|p0 c0| |s|pi pw|rd wr| |sid sside sst|ectx|dfam|aid aaf];
    cbn [fe_file] in Hfe; try discriminate Hfe;
    injection Hfe as <- <-; cbn [fe_at]; rewrite Hfs, Hb;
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
  match fd_lookup (m_fds m) fd with None | Some (FdFile _ _) | Some FdDir => True | _ => False end ->
  write_spec fd buf count i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd buf count i m o H. unfold write_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  destruct (fd_lookup (m_fds m) fd) as [e|]; [destruct e|]; try contradiction; apply err_ret_outcome.
Qed.

(** the linux-process-semantics model's FdFileW arm runs [vfs_write]'s [access_ok] first (-EFAULT), so this lemma takes it as
    a premise, as [write_filea_outcome] below already did. *)
Lemma write_filew_outcome : forall fd buf count i m o p off data bs,
  fd_lookup (m_fds m) fd = Some (FdFileW p off) -> fs_lookup (m_fs m) p = Some data ->
  modeled_rw_range buf count = true -> w_is0 count = false ->
  access_okb buf (bv_unsigned count) = true ->
  write_source (in_mem i) buf count = bs -> length bs <> 0%nat -> modeled_file_gap data off bs = true ->
  write_spec fd buf count i m o <->
  o = Ok (with_copyins [(buf, length bs)] (mkEffect (len_word bs) [] []))
         (with_fds (fd_insert (m_fds m) fd (FdFileW p (off + len_word bs)))
                   (with_fs (fs_set (m_fs m) p (file_write data off bs)) m)) [].
Proof.
  intros fd buf count i m o p off data bs Hlk Hfs Hrg H0 Hacc Hsrc Hne Hgap.
  unfold write_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta. rewrite Hlk.
  unfold write_range_gate. rewrite Hrg, Hacc. cbn [negb].
  unfold write_file_tail. cbv zeta. rewrite Hsrc, H0.
  replace (Nat.eqb (length bs) 0) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
  cbn [negb andb]. cbv beta. rewrite Hfs, Hgap. cbn [negb].
  unfold write_ledger. rewrite H0.
  apply set_fs_fds_copy_outcome.
Qed.

(** an append lands at the file's length, which lps caps at
    [append_max_bytes] = 2^63 - 1 ([ReadWrite.append_count]); a nonzero count stays nonzero under the cut. *)
Lemma append_count_nz : forall data count,
  w_is0 count = false -> w_is0 (append_count data count) = false.
Proof.
  (* in the linux-process-semantics model the count is never cut *)
  intros data count H0. unfold append_count. exact H0.
Qed.

(** A nonzero append that stays within the cap: no -EFBIG and no cut. *)
Lemma append_fits : forall data count,
  (0 < bv_unsigned count)%Z -> (Z.of_nat (length data) + bv_unsigned count <= append_max_bytes)%Z ->
  append_efbigb data count = false /\ append_count data count = count.
Proof.
  (* in the linux-process-semantics model there is no cap test and no cut *)
  intros data count H1 H2. unfold append_efbigb, append_count. split; reflexivity.
Qed.

(** [bs] is what the cut count copies out of the buffer: all of [count] below the cap, the prefix that ends at
    it when the write straddles it.  At or past the cap the write is -EFBIG. *)
Lemma write_filea_outcome : forall fd buf count i m o p off data bs,
  fd_lookup (m_fds m) fd = Some (FdFileA p off) -> fs_lookup (m_fs m) p = Some data ->
  modeled_rw_range buf count = true -> w_is0 count = false ->
  access_okb buf (bv_unsigned count) = true ->
  write_source (in_mem i) buf (append_count data count) = bs -> length bs <> 0%nat ->
  write_spec fd buf count i m o <->
  if rw_pos_einvalb off (bv_unsigned count) then o = Ok (mkEffect (errno_ret EINVAL) [] []) m []
  else if append_efbigb data count then o = Ok (mkEffect (errno_ret EFBIG) [] []) m []
  else o = Ok (with_copyins [(buf, length bs)] (mkEffect (len_word bs) [] []))
              (with_fds (fd_insert (m_fds m) fd (FdFileA p (append_new_pos data bs off)))
                        (with_fs (fs_set (m_fs m) p (file_write data (len_word data) bs)) m)) [].
Proof.
  intros fd buf count i m o p off data bs Hlk Hfs Hrg H0 Hacc Hsrc Hne.
  (* the linux-process-semantics model's FdFileA arm (no fs read before the copy, no cap, no cut) *)
  unfold append_count in Hsrc. cbn [append_efbigb].
  unfold write_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta. rewrite Hlk.
  unfold write_range_gate. rewrite Hrg, Hacc. cbn [negb].
  destruct (rw_pos_einvalb off (bv_unsigned count)); [apply err_ret_outcome|].
  unfold write_file_tail. cbv zeta. rewrite Hsrc, H0.
  replace (Nat.eqb (length bs) 0) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
  cbn [negb andb]. cbv beta iota. rewrite Hfs.
  unfold write_ledger. rewrite H0.
  apply set_fs_fds_copy_outcome.
Qed.

(** an append lps refuses (the position test, or the file at the size cap)
    is answered before the copy, so the answer does not depend on the buffer's bytes: [write_filea_outcome] without
    [write_source]. *)
Lemma write_filea_refused_outcome : forall fd buf count i m o p off data,
  fd_lookup (m_fds m) fd = Some (FdFileA p off) -> fs_lookup (m_fs m) p = Some data ->
  modeled_rw_range buf count = true -> access_okb buf (bv_unsigned count) = true ->
  rw_pos_einvalb off (bv_unsigned count) = true \/ append_efbigb data count = true ->
  write_spec fd buf count i m o <->
  o = Ok (mkEffect (errno_ret (if rw_pos_einvalb off (bv_unsigned count) then EINVAL else EFBIG)) [] []) m [].
Proof.
  intros fd buf count i m o p off data Hlk Hfs Hrg Hacc Href.
  (* in the linux-process-semantics model only the position test refuses ([append_efbigb] is false) *)
  unfold write_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta. rewrite Hlk.
  unfold write_range_gate. rewrite Hrg, Hacc. cbn [negb].
  destruct (rw_pos_einvalb off (bv_unsigned count)) eqn:Hpos; [apply err_ret_outcome|].
  destruct Href as [Href|Href]; discriminate Href.
Qed.

(* ------------------------------------------------------------------------- *)
(* openat's write-create words, on a plain name                              *)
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

Lemma create_wronly_outcome : forall p m i o,
  create_wronly p m i m o <-> create_res m (fs_set (m_fs m) p []) (FdFileW p (Z_to_bv 64 0)) o.
Proof. intros p m i o. unfold create_wronly. apply create_outcome. Qed.

Lemma open_append_outcome : forall p m i o,
  open_append p m i m o <-> create_res m (append_open_fs (m_fs m) p) (FdFileA p (Z_to_bv 64 0)) o.
Proof. intros p m i o. unfold open_append. apply create_outcome. Qed.

(** The words gzio issues to create its file, without [open_ignored_flags]: the sealed mkstemp's and gz_open's
    O_WRONLY|O_CREAT|O_TRUNC ("w"), lps's two exclusive spellings ([is_excl_create]: O_WRONLY|O_CREAT|O_EXCL,
    and gz_open's "wx", O_WRONLY|O_CREAT|O_EXCL|O_TRUNC), O_WRONLY|O_CREAT|O_APPEND ("a"), and
    O_WRONLY|O_CREAT|O_EXCL|O_APPEND ("ax"). *)
Definition wcreate_word (fl : Z) : bool :=
  Z.eqb fl wr_create_flags || is_excl_create fl || Z.eqb fl append_create_flags
  || Z.eqb fl excl_append_create_flags.

(** Their answer for a plain name [p] (nonempty, no separator, not "." or "..", at most NAME_MAX bytes). *)
Definition wcreate_res (fl : Z) (p : path) (m : Model) (o : outcome SyscallEffect) : Prop :=
  let err e := o = Ok (mkEffect (errno_ret e) [] []) m [] in
  if Z.eqb fl excl_append_create_flags then
    (if fs_under (m_fs m) p then err EEXIST
     else match fs_lookup (m_fs m) p with
          | Some _ => err EEXIST
          | None => create_res m (append_open_fs (m_fs m) p) (FdFileA p (Z_to_bv 64 0)) o
          end)
  else if Z.eqb fl append_create_flags then
    (if fs_under (m_fs m) p then err EISDIR
     else create_res m (append_open_fs (m_fs m) p) (FdFileA p (Z_to_bv 64 0)) o)
  else if is_excl_create fl then
    (if fs_under (m_fs m) p then err EEXIST
     else match fs_lookup (m_fs m) p with
          | Some _ => err EEXIST
          | None => create_res m (fs_set (m_fs m) p []) (FdFileW p (Z_to_bv 64 0)) o
          end)
  else
    (if fs_under (m_fs m) p then err EISDIR
     else create_res m (fs_set (m_fs m) p []) (FdFileW p (Z_to_bv 64 0)) o).

Lemma resolved_wr : forall p flags m, path_has_slash p = false ->
  Z.ldiff (bv_unsigned flags) open_ignored_flags = wr_create_flags ->
  openat_resolved_spec p flags m = openat_create_spec p m.
Proof. intros p flags m Hsl E. unfold openat_resolved_spec. rewrite Hsl. cbv zeta. rewrite E. reflexivity. Qed.

Lemma resolved_excl : forall p flags m, path_has_slash p = false ->
  is_excl_create (Z.ldiff (bv_unsigned flags) open_ignored_flags) = true ->
  openat_resolved_spec p flags m = openat_excl_spec p m.
Proof.
  intros p flags m Hsl E. unfold openat_resolved_spec. rewrite Hsl. cbv zeta.
  unfold is_excl_create in E. apply orb_true_iff in E as [E|E]; apply Z.eqb_eq in E; rewrite E; reflexivity.
Qed.

Lemma resolved_append : forall p flags m, path_has_slash p = false ->
  Z.ldiff (bv_unsigned flags) open_ignored_flags = append_create_flags ->
  openat_resolved_spec p flags m = openat_append_spec false p m.
Proof. intros p flags m Hsl E. unfold openat_resolved_spec. rewrite Hsl. cbv zeta. rewrite E. reflexivity. Qed.

Lemma resolved_excl_append : forall p flags m, path_has_slash p = false ->
  Z.ldiff (bv_unsigned flags) open_ignored_flags = excl_append_create_flags ->
  openat_resolved_spec p flags m = openat_append_spec true p m.
Proof. intros p flags m Hsl E. unfold openat_resolved_spec. rewrite Hsl. cbv zeta. rewrite E. reflexivity. Qed.

Lemma wcreate_modeled : forall flags,
  wcreate_word (Z.ldiff (bv_unsigned flags) open_ignored_flags) = true -> modeled_open_flags flags = true.
Proof.
  intros flags H. unfold wcreate_word in H.
  apply orb_true_iff in H as [H|H]; [apply orb_true_iff in H as [H|H]; [apply orb_true_iff in H as [H|H] |] |].
  - apply Z.eqb_eq in H. apply modeled_open_flags_wr. exact H.
  - apply modeled_open_flags_excl. exact H.
  - apply Z.eqb_eq in H. apply modeled_open_flags_append. exact H.
  - apply Z.eqb_eq in H. apply modeled_open_flags_excl_append. rewrite H. reflexivity.
Qed.

Lemma after_copyins_iff : forall R (b1 b2 : outcome SyscallEffect -> Prop),
  (forall o, b1 o <-> b2 o) -> forall o, after_copyins R b1 o <-> after_copyins R b2 o.
Proof.
  intros R b1 b2 H o. unfold after_copyins. destruct o as [eff m' evs|]; [|apply H].
  split; intros (core & Hc & E); exists core; (split; [apply H; exact Hc | exact E]).
Qed.

Lemma openat_wcreate_outcome : forall dirfd pathp flags i m o p,
  dirfd = AT_FDCWD32 ->
  wcreate_word (Z.ldiff (bv_unsigned flags) open_ignored_flags) = true ->
  read_cstr (in_mem i) pathp = CstrOk p -> p <> [] -> path_has_slash p = false -> path_is_dirref p = false ->
  (length p <= NAME_MAX)%nat ->
  openat_spec dirfd pathp flags i m o <->
  after_copyins (open_reads i pathp) (wcreate_res (Z.ldiff (bv_unsigned flags) open_ignored_flags) p m) o.
Proof.
  intros dirfd pathp flags i m o p Hdir Hw Hp Hne Hsl Hnd Hlen.
  rewrite (openat_spec_body _ _ _ _ _ _ (wcreate_modeled _ Hw)). apply after_copyins_iff. intros o'.
  unfold openat_body_spec. rewrite Hp.
  replace (path_eqb p []) with false by (destruct p; [congruence|reflexivity]).
  rewrite Hdir, bv_eqb_refl. cbn [negb].
  unfold wcreate_res. cbv zeta.
  unfold wcreate_word in Hw.
  destruct (Z.eqb_spec (Z.ldiff (bv_unsigned flags) open_ignored_flags) excl_append_create_flags) as [E|Ne].
  { rewrite (resolved_excl_append p flags m Hsl E). unfold openat_append_spec. rewrite Hnd.
    replace (Nat.ltb NAME_MAX (length p)) with false by (symmetry; apply Nat.ltb_ge; exact Hlen).
    destruct (fs_under (m_fs m) p); [apply err_ret_outcome|].
    destruct (fs_lookup (m_fs m) p); [apply err_ret_outcome | apply open_append_outcome]. }
  destruct (Z.eqb_spec (Z.ldiff (bv_unsigned flags) open_ignored_flags) append_create_flags) as [E|Na].
  { rewrite (resolved_append p flags m Hsl E). unfold openat_append_spec. rewrite Hnd. cbn [orb].
    destruct (fs_under (m_fs m) p); [apply err_ret_outcome | apply open_append_outcome]. }
  destruct (is_excl_create (Z.ldiff (bv_unsigned flags) open_ignored_flags)) eqn:Ex.
  { rewrite (resolved_excl p flags m Hsl Ex). unfold openat_excl_spec. rewrite Hnd. cbn [orb].
    destruct (fs_under (m_fs m) p); [apply err_ret_outcome|].
    destruct (fs_lookup (m_fs m) p); [apply err_ret_outcome | apply create_wronly_outcome]. }
  destruct (Z.eqb_spec (Z.ldiff (bv_unsigned flags) open_ignored_flags) wr_create_flags) as [E|Nw].
  2: { exfalso. apply Z.eqb_neq in Ne, Na, Nw. rewrite ?Ne, ?Na, ?Nw, ?Ex in Hw. cbn [orb] in Hw.
       discriminate Hw. }
  rewrite (resolved_wr p flags m Hsl E). unfold openat_create_spec. rewrite Hnd. cbn [orb].
  destruct (fs_under (m_fs m) p); [apply err_ret_outcome | apply create_wronly_outcome].
Qed.

(* ------------------------------------------------------------------------- *)
(* unlinkat of a plain name                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma no_slash_strip : forall p, path_has_slash p = false -> path_strip_trailing_slashes p = p.
Proof.
  intros p H. unfold path_strip_trailing_slashes.
  destruct (rev p) as [|b r] eqn:E; cbn [drop_leading_slashes].
  - rewrite <- E, rev_involutive. reflexivity.
  - assert (Hb : bv_eqb b slash_byte = false).
    { destruct (bv_eqb b slash_byte) eqn:Eb; [|reflexivity]. exfalso.
      assert (Hin : In b p) by (apply in_rev; rewrite E; left; reflexivity).
      unfold path_has_slash in H.
      assert (Ht : existsb (fun b0 => bv_eqb b0 slash_byte) p = true)
        by (apply existsb_exists; exists b; split; [exact Hin | exact Eb]).
      congruence. }
    rewrite Hb, <- E, rev_involutive. reflexivity.
Qed.

(** What unlinkat answers for a plain name [p] (nonempty, no separator, not "." or "..", at most
    NAME_MAX bytes); [rmdir] is AT_REMOVEDIR. *)
Definition unlink_res (rmdir : bool) (p : path) (m : Model) (o : outcome SyscallEffect) : Prop :=
  let err e := o = Ok (mkEffect (errno_ret e) [] []) m [] in
  if fs_under (m_fs m) p then
    o = Unmodeled
  else match fs_lookup (m_fs m) p with
       | None => err ENOENT
       | Some _ =>
           (* The linux-process-semantics model admits the refusals before the type test, then -ENOTDIR *)
           if rmdir then (exists e, In e unlink_before_type_errnos /\ err e) \/ err ENOTDIR
           else if fd_names_path (m_fds m) p then o = Unmodeled
           else (exists e, In e unlinkat_errnos /\ err e)
                \/ o = Ok (mkEffect (Z_to_bv 64 0) [] []) (with_fs (fs_remove (m_fs m) p) m) []
       end.

Lemma unmodeled_outcome : forall i m (o : outcome SyscallEffect), unmodeled i m o <-> o = Unmodeled.
Proof. intros. unfold unmodeled. reflexivity. Qed.

Lemma unlink_found_outcome : forall p flags m i o,
  path_has_slash p = false ->
  unlink_found_spec p p flags m i m o <->
  (if unlink_rmdir flags then
     (exists e, In e unlink_before_type_errnos /\ o = Ok (mkEffect (errno_ret e) [] []) m [])
     \/ o = Ok (mkEffect (errno_ret ENOTDIR) [] []) m []
   else if fd_names_path (m_fds m) p then o = Unmodeled
   else (exists e, In e unlinkat_errnos /\ o = Ok (mkEffect (errno_ret e) [] []) m [])
        \/ o = Ok (mkEffect (Z_to_bv 64 0) [] []) (with_fs (fs_remove (m_fs m) p) m) []).
Proof.
  intros p flags m i o Hsl. unfold unlink_found_spec.
  destruct (unlink_rmdir flags).
  { (* the linux-process-semantics model's AT_REMOVEDIR arm on a model file *)
    sys_unfold. split.
    - destruct o as [x m' evs|]; intros H; inv_sys.
      + left. eexists; split; [eassumption|reflexivity].
      + right. reflexivity.
    - intros [(e & He & ->) | ->].
      + left. eexists _, _, _, _. split; [exists e; split; [exact He|reflexivity]|]. split; reflexivity.
      + right. split; reflexivity. }
  replace (path_trailing_slash p) with false
    by (unfold path_trailing_slash; rewrite (no_slash_strip p Hsl), Nat.eqb_refl; reflexivity).
  destruct (fd_names_path (m_fds m) p); [apply unmodeled_outcome|].
  sys_unfold. split.
  - destruct o as [x m' evs|]; intros H; inv_sys.
    + left. eexists; split; [eassumption|reflexivity].
    + right. reflexivity.
  - intros [(e & He & ->) | ->].
    + left. eexists _, _, _, _. split; [exists e; split; [exact He|reflexivity]|]. split; reflexivity.
    + right. eexists _, _, _, _. split; [reflexivity|]. split; reflexivity.
Qed.


Lemma unlinkat_plain_outcome : forall dirfd pathp flags i m o p,
  dirfd = AT_FDCWD32 -> modeled_unlink_flags flags = true ->
  read_cstr (in_mem i) pathp = CstrOk p -> p <> [] -> path_has_slash p = false -> path_is_dirref p = false ->
  (length p <= NAME_MAX)%nat ->
  unlinkat_spec dirfd pathp flags i m o <->
  after_copyins (open_reads i pathp) (unlink_res (unlink_rmdir flags) p m) o.
Proof.
  intros dirfd pathp flags i m o p Hdir Hfl Hp Hne Hsl Hnd Hlen.
  unfold unlinkat_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  rewrite Hfl. cbn [negb]. rewrite record_copyins_iff. apply after_copyins_iff. intros o'.
  unfold unlinkat_body_spec. rewrite Hp.
  replace (path_eqb p []) with false by (destruct p; [congruence|reflexivity]).
  rewrite Hdir, bv_eqb_refl. cbn [negb]. cbv zeta. rewrite (no_slash_strip p Hsl).
  replace (path_eqb p []) with false by (destruct p; [congruence|reflexivity]).
  rewrite Hsl.
  unfold path_is_dirref in Hnd. apply Bool.orb_false_iff in Hnd as [Hd1 Hd2]. rewrite Hd1, Hd2.
  replace (Nat.ltb NAME_MAX (length p)) with false by (symmetry; apply Nat.ltb_ge; exact Hlen).
  unfold unlink_res. cbv zeta.
  destruct (fs_under (m_fs m) p).
  - apply unmodeled_outcome.
  - destruct (fs_lookup (m_fs m) p); [apply unlink_found_outcome; exact Hsl | apply err_ret_outcome].
Qed.
