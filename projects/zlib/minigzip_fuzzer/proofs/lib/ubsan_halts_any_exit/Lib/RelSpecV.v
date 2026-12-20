(** * Lib.RelSpecV —         (minigzip S2, 2026-11-03): the lps answers to the three syscalls musl's stdio makes on
    a fopen'd FILE's fd, stated as explicit relations in the style of [Lib.RelSpec] and [Lib.RelSpecF]:

    - ioctl on a closed fd (-EBADF; on an open fd [RelSpec.ioctl_tty_outcome] answers -ENOTTY);
    - readv of a regular file (deterministic: the bytes at the offset, scattered over the vectors in order),
      and of a directory, a closed or a write-only fd;
    - writev to a write-only or append file, and to a closed, read-only or directory fd.

    __fdopen makes the ioctl, __stdio_read the readv (two vectors: the caller's buffer less one byte, then the
    FILE's own buffer), __stdio_write the writev. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import RelSpec RelSpecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Lemma syscall_spec_65 : forall i m o,
  bv_unsigned (in_sysno i) = 65%Z ->
  syscall_spec i m o <-> readv_spec (fd32 (in_arg i 0)) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* ioctl on a closed fd                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma ioctl_ebadf_outcome : forall fd req i m o,
  fd_lookup (m_fds m) fd = None ->
  ioctl_spec fd req i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd req i m o Hlk. unfold ioctl_spec. rewrite bind_get_model, Hlk. apply err_ret_outcome.
Qed.

(* ------------------------------------------------------------------------- *)
(* A copy-in ledger in front of a deterministic body                         *)
(* ------------------------------------------------------------------------- *)

Lemma after_copyins_gen : forall R body (E : SyscallEffect) m0 evs0,
  (forall o, body o <-> o = Ok E m0 evs0) ->
  forall o, after_copyins R body o <-> o = Ok (with_copyins (R ++ eff_copyins E) E) m0 evs0.
Proof.
  intros R body E m0 evs0 Hb o. unfold after_copyins. destruct o as [eff m' evs|]; split.
  - intros (core & Hc & ->). apply Hb in Hc. apply Ok_inj in Hc as (-> & -> & ->). reflexivity.
  - intros H. apply Ok_inj in H as (-> & -> & ->). exists E. split; [apply Hb; reflexivity| reflexivity].
  - intros H. apply Hb in H. exfalso. exact (Unmodeled_Ok _ _ _ H).
  - intros H. exfalso. exact (Unmodeled_Ok _ _ _ H).
Qed.

Lemma after_copyins_eff : forall R body (E : SyscallEffect) m0 evs0,
  eff_copyins E = [] ->
  (forall o, body o <-> o = Ok E m0 evs0) ->
  forall o, after_copyins R body o <-> o = Ok (with_copyins R E) m0 evs0.
Proof.
  intros R body E m0 evs0 HE Hb o. rewrite (after_copyins_gen R body E m0 evs0 Hb o), HE, app_nil_r.
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* readv                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma readv_ebadf_outcome : forall fd iov iovcnt i m o,
  match fd_lookup (m_fds m) fd with
  | None | Some (FdFileW _ _) | Some (FdFileA _ _) => True
  | _ => False
  end ->
  readv_spec fd iov iovcnt i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd iov iovcnt i m o H. unfold readv_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  destruct (fd_lookup (m_fds m) fd) as [e|]; [destruct e|]; try contradiction; cbv beta iota;
    apply err_ret_outcome.
Qed.

(** An open readable fd, a count outside the heap band, an imported vector: the ledger of the import in front of
    lps's [readv_imported]. *)
Lemma readv_imported_iff : forall fd iov iovcnt i m o e r iovs,
  fd_lookup (m_fds m) fd = Some e -> readable_fd e = Some r ->
  readv_heap_iovecb iovcnt = false ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  readv_spec fd iov iovcnt i m o <->
  after_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt)) (readv_imported fd r iovs i m i m) o.
Proof.
  intros fd iov iovcnt i m o e r iovs Hlk Hr Hh Himp.
  unfold readv_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  rewrite Hlk. cbv beta iota. rewrite Hr. cbv beta iota. rewrite Hh. cbv beta iota.
  rewrite record_copyins_iff. rewrite Himp. cbv beta iota. reflexivity.
Qed.

Lemma readv_dir_outcome : forall fd iov iovcnt i m o iovs dp,
  fd_lookup (m_fds m) fd = Some (FdDir dp) ->
  readv_heap_iovecb iovcnt = false ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  (iovs_total iovs <= MAX_RW_COUNT)%Z -> iovs_total iovs <> 0%Z ->
  readv_spec fd iov iovcnt i m o <->
  o = Ok (with_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt))
                       (mkEffect (errno_ret EISDIR) [] [])) m [].
Proof.
  intros fd iov iovcnt i m o iovs dp Hlk Hh Himp Hmax Hne.
  rewrite (readv_imported_iff fd iov iovcnt i m o (FdDir dp) RdDir iovs Hlk eq_refl Hh Himp).
  apply after_copyins_eff; [reflexivity|]. intros o'.
  unfold readv_imported. rewrite (cap_iovecs_id_rw _ Hmax). cbv zeta.
  replace (Z.eqb (iovs_total iovs) 0) with false by (symmetry; apply Z.eqb_neq; exact Hne).
  cbv beta iota. apply err_ret_outcome.
Qed.

Lemma readv_file_einval : forall fd iov iovcnt i m o p off iovs data,
  fd_lookup (m_fds m) fd = Some (FdFile p off) ->
  readv_heap_iovecb iovcnt = false ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  (iovs_total iovs <= MAX_RW_COUNT)%Z -> iovs_total iovs <> 0%Z ->
  fs_ino_data (m_fs m) p = data ->
  rw_pos_einvalb off (iovs_total iovs) = true ->
  readv_spec fd iov iovcnt i m o <->
  o = Ok (with_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt))
                       (mkEffect (errno_ret EINVAL) [] [])) m [].
Proof.
  intros fd iov iovcnt i m o p off iovs data Hlk Hh Himp Hmax Hne Hfs Hpos.
  rewrite (readv_imported_iff fd iov iovcnt i m o _ _ iovs Hlk eq_refl Hh Himp).
  apply after_copyins_eff; [reflexivity|]. intros o'.
  unfold readv_imported. rewrite (cap_iovecs_id_rw _ Hmax). cbv zeta.
  replace (Z.eqb (iovs_total iovs) 0) with false by (symmetry; apply Z.eqb_neq; exact Hne).
  cbv beta iota zeta. rewrite Hpos. cbv beta iota. apply err_ret_outcome.
Qed.

Lemma file_read_len_le : forall data off (n : Z),
  (0 <= n < 2 ^ 64)%Z -> (Z.of_nat (length (file_read data off (Z_to_bv 64 n))) <= n)%Z.
Proof.
  intros data off n Hn. rewrite file_read_unguarded, length_firstn. unfold word_to_nat.
  rewrite Z_to_bv_small by (unfold bv_modulus; change (Z.of_N 64) with 64%Z; lia). lia.
Qed.

Lemma readv_file_outcome : forall fd iov iovcnt i m o p off iovs data writes,
  fd_lookup (m_fds m) fd = Some (FdFile p off) ->
  readv_heap_iovecb iovcnt = false ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  (iovs_total iovs <= MAX_RW_COUNT)%Z -> iovs_total iovs <> 0%Z ->
  fs_ino_data (m_fs m) p = data ->
  rw_pos_einvalb off (iovs_total iovs) = false ->
  scatter_iovecs (in_wmem i) iovs (file_read data off (Z_to_bv 64 (iovs_total iovs))) = Some writes ->
  readv_spec fd iov iovcnt i m o <->
  o = Ok (with_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt))
            (mkEffect (len_word (file_read data off (Z_to_bv 64 (iovs_total iovs)))) writes []))
         (with_fds (fd_insert (m_fds m) fd
                      (FdFile p (off + len_word (file_read data off (Z_to_bv 64 (iovs_total iovs)))))) m) [].
Proof.
  intros fd iov iovcnt i m o p off iovs data writes Hlk Hh Himp Hmax Hne Hfs Hpos Hsc.
  pose proof (iovs_total_nonneg iovs) as H0.
  pose proof (file_read_len_le data off (iovs_total iovs) ltac:(unfold MAX_RW_COUNT in *; lia)) as Hlen.
  assert (Herr : addr_is_error_b (len_word (file_read data off (Z_to_bv 64 (iovs_total iovs)))) = false).
  { unfold addr_is_error_b, two_pow_64. apply Z.ltb_ge.
    rewrite len_word_unsigned by (unfold two_pow_64, MAX_RW_COUNT in *; lia).
    unfold MAX_RW_COUNT in *. lia. }
  rewrite (readv_imported_iff fd iov iovcnt i m o _ _ iovs Hlk eq_refl Hh Himp).
  apply after_copyins_eff; [reflexivity|]. intros o'.
  unfold readv_imported. rewrite (cap_iovecs_id_rw _ Hmax). cbv zeta.
  replace (Z.eqb (iovs_total iovs) 0) with false by (symmetry; apply Z.eqb_neq; exact Hne).
  cbv beta iota zeta. rewrite Hfs. rewrite Hpos. cbv beta iota. rewrite Hsc. cbv beta iota.
  rewrite Herr. cbv beta iota.
  sys_unfold. split.
  - destruct o' as [x m' evs|]; intros H; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; reflexivity.
Qed.

(** The two-vector scatter of musl's __stdio_read: the first [n0] bytes to [b0], the rest (at most [n1]) to [b1]. *)
Lemma scatter_iovecs_two : forall mp (b0 n0 b1 n1 : word) bs w0 w1,
  (1 <= word_to_nat n0)%nat ->
  (length bs <= word_to_nat n0 + word_to_nat n1)%nat ->
  read_bytes_map mp b0 (len_word (firstn (word_to_nat n0) bs)) = Some w0 ->
  read_bytes_map mp b1 (len_word (skipn (word_to_nat n0) bs)) = Some w1 ->
  scatter_iovecs mp [(b0, n0); (b1, n1)] bs
  = Some (delivered_writes b0 (firstn (word_to_nat n0) bs) ++ delivered_writes b1 (skipn (word_to_nat n0) bs)).
Proof.
  intros mp b0 n0 b1 n1 bs w0 w1 Hn0 Hlen H0 H1.
  destruct bs as [|c bs']; [cbn [scatter_iovecs]; rewrite firstn_nil, skipn_nil; reflexivity|].
  set (bs := c :: bs') in *.
  cbn [scatter_iovecs]. fold bs. rewrite word_to_nat_bounded_eq_min.
  assert (Hfn : firstn (Nat.min (word_to_nat n0) (length bs)) bs = firstn (word_to_nat n0) bs).
  { destruct (Nat.le_ge_cases (word_to_nat n0) (length bs)) as [Hle|Hge].
    - rewrite Nat.min_l by exact Hle. reflexivity.
    - rewrite Nat.min_r by exact Hge. rewrite firstn_all, firstn_all2 by exact Hge. reflexivity. }
  assert (Hsn : skipn (Nat.min (word_to_nat n0) (length bs)) bs = skipn (word_to_nat n0) bs).
  { destruct (Nat.le_ge_cases (word_to_nat n0) (length bs)) as [Hle|Hge].
    - rewrite Nat.min_l by exact Hle. reflexivity.
    - rewrite Nat.min_r by exact Hge. rewrite skipn_all, skipn_all2 by exact Hge. reflexivity. }
  rewrite Hfn, Hsn.
  destruct (firstn (word_to_nat n0) bs) as [|d ds] eqn:Ef.
  { exfalso. apply (f_equal (@length byte)) in Ef. rewrite length_firstn in Ef. subst bs. cbn [length] in Ef. lia. }
  rewrite H0.
  destruct (skipn (word_to_nat n0) bs) as [|e es] eqn:Es.
  - cbn [scatter_iovecs delivered_writes]. reflexivity.
  - cbn [scatter_iovecs]. rewrite word_to_nat_bounded_eq_min.
    assert (Hl2 : (length (e :: es) <= word_to_nat n1)%nat).
    { rewrite <- Es, length_skipn. lia. }
    rewrite Nat.min_r by exact Hl2. rewrite firstn_all, skipn_all. cbn [scatter_iovecs].
    rewrite H1. cbn [delivered_writes app]. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* writev to a file fd                                                       *)
(* ------------------------------------------------------------------------- *)

Lemma writev_ebadf_outcome : forall fd iov iovcnt i m o,
  match fd_lookup (m_fds m) fd with
  | None | Some (FdFile _ _) | Some (FdDir _) => True
  | _ => False
  end ->
  writev_spec fd iov iovcnt i m o <-> o = Ok (mkEffect (errno_ret EBADF) [] []) m [].
Proof.
  intros fd iov iovcnt i m o H. unfold writev_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  destruct (fd_lookup (m_fds m) fd) as [e|]; [destruct e|]; try contradiction; cbv beta iota;
    apply err_ret_outcome.
Qed.

(** The shared file arm on an imported vector of nonzero total within the aggregate cap, its bytes gathered. *)
(* #2049: writev_file_arm takes the append ROOM too ([None] for a write-only fd); a room at least the gathered
   length cuts nothing and is no -EFBIG.  The [fault] middle is never used with a nonempty gathered prefix. *)
Lemma writev_file_arm_body : forall mp iov iovcnt off room fault place iovs bs i m o,
  import_iovecs mp iov (iovcnt32 iovcnt) = ImpOk iovs ->
  (iovs_total iovs <= MAX_RW_COUNT)%Z ->
  gather_iovecs mp iovs = Some bs -> (1 <= Z.of_nat (length bs))%Z ->
  match room with None => True | Some r => (Z.of_nat (length bs) <= r)%Z end ->
  writev_file_arm mp iov iovcnt off room fault place i m o <->
  after_copyins (import_iovecs_accesses mp iov (iovcnt32 iovcnt))
    ((if rw_pos_einvalb off (Z.of_nat (length bs)) then err_ret EINVAL
      else match place bs with
           | None => writev_buf_gap
           | Some upd => upd (writev_ledger iovs bs)
           end) i m) o.
Proof.
  intros mp iov iovcnt off room fault place iovs bs i m o Himp Hmax Hg Hbs1 Hroom.
  pose proof (gather_iovecs_length _ _ _ Hg) as Hlen.
  pose proof (cap_iovecs_id_rw _ Hmax) as Hcap.
  assert (Herr : addr_is_error_b (len_word bs) = false).
  { unfold addr_is_error_b, two_pow_64. apply Z.ltb_ge.
    rewrite len_word_unsigned by (unfold two_pow_64, MAX_RW_COUNT in *; lia). unfold MAX_RW_COUNT in *. lia. }
  assert (Hbs : match room with None => bs | Some r => writev_cut r bs end = bs).
  { destruct room as [r|]; [|reflexivity]. unfold writev_cut.
    replace (r <? Z.of_nat (length bs))%Z with false by (symmetry; apply Z.ltb_ge; exact Hroom). reflexivity. }
  assert (Hr0 : match room with None => false | Some r => (r <=? 0)%Z end = false).
  { destruct room as [r|]; [apply Z.leb_gt; lia|reflexivity]. }
  unfold writev_file_arm. rewrite record_copyins_iff. rewrite Himp. cbv beta iota zeta.
  unfold writev_gathered. rewrite Hcap, (gather_prefix_full _ _ _ Hg). rewrite Hbs, Hr0. rewrite <- Hlen.
  replace (Z.of_nat (length bs) =? 0)%Z with false by (symmetry; apply Z.eqb_neq; lia).
  replace (length bs =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
  cbv beta iota.
  destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [reflexivity|].
  destruct (place bs) as [upd|]; [|reflexivity]. rewrite Herr. reflexivity.
Qed.

(** The shared arm at a zero total: 0, nothing moves. *)
Lemma writev_file_arm_zero : forall mp iov iovcnt off room fault place iovs i m o,
  import_iovecs mp iov (iovcnt32 iovcnt) = ImpOk iovs ->
  iovs_total iovs = 0%Z ->
  writev_file_arm mp iov iovcnt off room fault place i m o <->
  o = Ok (with_copyins (import_iovecs_accesses mp iov (iovcnt32 iovcnt)) (mkEffect (Z_to_bv 64 0) [] [])) m [].
Proof.
  intros mp iov iovcnt off room fault place iovs i m o Himp Htot.
  assert (Htot' : (iovs_total iovs <= MAX_RW_COUNT)%Z) by (rewrite Htot; unfold MAX_RW_COUNT; lia).
  pose proof (cap_iovecs_id_rw _ Htot') as Hcap.
  unfold writev_file_arm. rewrite record_copyins_iff. rewrite Himp. cbv beta iota zeta.
  rewrite Hcap, Htot. cbn [Z.eqb].
  apply after_copyins_eff; [reflexivity|]. intros o'. unfold ret_only, pure. reflexivity.
Qed.

Lemma writev_ledger_outcome : forall fs' fds' iovs bs i m o,
  (set_fs fs' ;; set_fds fds' ;; writev_ledger iovs bs)%sys i m o <->
  o = Ok (with_copyins (iov_prefix_accesses (cap_iovecs iovs) (length bs)) (mkEffect (len_word bs) [] []))
         (with_fds fds' (with_fs fs' m)) [].
Proof. intros. unfold writev_ledger. apply set_fs_fds_copy_outcome. Qed.

Lemma writev_filew_outcome : forall fd iov iovcnt i m o p off data iovs bs,
  fd_lookup (m_fds m) fd = Some (FdFileW p off) -> fs_ino_data (m_fs m) p = data ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  (iovs_total iovs <= MAX_RW_COUNT)%Z ->
  gather_iovecs (in_mem i) iovs = Some bs -> (1 <= Z.of_nat (length bs))%Z ->
  modeled_file_gap data off bs = true ->
  writev_spec fd iov iovcnt i m o <->
  if rw_pos_einvalb off (Z.of_nat (length bs))
  then o = Ok (with_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt))
                            (mkEffect (errno_ret EINVAL) [] [])) m []
  else o = Ok (with_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt)
                             ++ iov_prefix_accesses iovs (length bs)) (mkEffect (len_word bs) [] []))
              (with_fds (fd_insert (m_fds m) fd (FdFileW p (off + len_word bs)))
                        (with_fs (fs_set_ino_data (m_fs m) p (file_write data off bs)) m)) [].
Proof.
  intros fd iov iovcnt i m o p off data iovs bs Hlk Hfs Himp Hmax Hg Hbs1 Hgap.
  pose proof (cap_iovecs_id_rw _ Hmax) as Hcap.
  unfold writev_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta. rewrite Hlk. cbv beta iota.
  rewrite (writev_file_arm_body _ _ _ _ None _ _ iovs bs i m o Himp Hmax Hg Hbs1 I).
  destruct (rw_pos_einvalb off (Z.of_nat (length bs))).
  - apply after_copyins_eff; [reflexivity|]. intros o'. apply err_ret_outcome.
  - cbv beta iota zeta. rewrite Hfs, Hgap. cbv beta iota.
    rewrite (after_copyins_gen _ _ _ _ _
               (writev_ledger_outcome (fs_set_ino_data (m_fs m) p (file_write data off bs))
                  (fd_insert (m_fds m) fd (FdFileW p (off + len_word bs))) iovs bs i m)).
    rewrite Hcap. reflexivity.
Qed.

Lemma writev_filea_outcome : forall fd iov iovcnt i m o p off data iovs bs,
  fd_lookup (m_fds m) fd = Some (FdFileA p off) -> fs_ino_data (m_fs m) p = data ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  (iovs_total iovs <= MAX_RW_COUNT)%Z ->
  gather_iovecs (in_mem i) iovs = Some bs -> (1 <= Z.of_nat (length bs))%Z ->
  (Z.of_nat (length bs) <= append_room data)%Z ->
  writev_spec fd iov iovcnt i m o <->
  if rw_pos_einvalb off (Z.of_nat (length bs))
  then o = Ok (with_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt))
                            (mkEffect (errno_ret EINVAL) [] [])) m []
  else o = Ok (with_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt)
                             ++ iov_prefix_accesses iovs (length bs)) (mkEffect (len_word bs) [] []))
              (with_fds (fd_insert (m_fds m) fd (FdFileA p (append_new_pos data bs off)))
                        (with_fs (fs_set_ino_data (m_fs m) p (file_write data (len_word data) bs)) m)) [].
Proof.
  intros fd iov iovcnt i m o p off data iovs bs Hlk Hfs Himp Hmax Hg Hbs1 Hroom.
  pose proof (cap_iovecs_id_rw _ Hmax) as Hcap.
  unfold writev_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta. rewrite Hlk. cbv beta iota zeta.
  rewrite Hfs.
  rewrite (writev_file_arm_body _ _ _ _ (Some (append_room data)) _ _ iovs bs i m o Himp Hmax Hg Hbs1 Hroom).
  destruct (rw_pos_einvalb off (Z.of_nat (length bs))).
  - apply after_copyins_eff; [reflexivity|]. intros o'. apply err_ret_outcome.
  - cbv beta iota.
    rewrite (after_copyins_gen _ _ _ _ _
               (writev_ledger_outcome (fs_set_ino_data (m_fs m) p (file_write data (len_word data) bs))
                  (fd_insert (m_fds m) fd (FdFileA p (append_new_pos data bs off))) iovs bs i m)).
    rewrite Hcap. reflexivity.
Qed.

Lemma writev_filewa_zero_outcome : forall fd iov iovcnt i m o p off iovs,
  (fd_lookup (m_fds m) fd = Some (FdFileW p off) \/ fd_lookup (m_fds m) fd = Some (FdFileA p off)) ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  iovs_total iovs = 0%Z ->
  writev_spec fd iov iovcnt i m o <->
  o = Ok (with_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt)) (mkEffect (Z_to_bv 64 0) [] [])) m [].
Proof.
  intros fd iov iovcnt i m o p off iovs Hlk Himp Htot.
  unfold writev_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  destruct Hlk as [Hlk|Hlk]; rewrite Hlk; cbv beta iota zeta;
    exact (writev_file_arm_zero _ _ _ _ _ _ _ iovs i m o Himp Htot).
Qed.
