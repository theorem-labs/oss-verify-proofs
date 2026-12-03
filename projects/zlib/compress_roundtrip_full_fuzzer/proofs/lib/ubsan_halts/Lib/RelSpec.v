(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From Stdlib Require Classical_Prop.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Lemma bv_eqb_refl : forall {n : N} (a : bv n), bv_eqb a a = true.
Proof. intros n a. apply bv_eqb_eq. reflexivity. Qed.

Lemma word_unsigned_range : forall (w : word),
  (0 <= bv_unsigned w < two_pow_64)%Z.
Proof.
  intros w. pose proof (bv_unsigned_in_range _ w) as H.
  unfold two_pow_64. unfold bv_modulus in H.
  change (Z.of_N 64) with 64%Z in H. exact H.
Qed.

Lemma errno_ret_unsigned : forall e,
  (1 <= e)%Z -> (e <= 4095)%Z ->
  bv_unsigned (errno_ret e) = (two_pow_64 - e)%Z.
Proof.
  intros e H1 H2. unfold errno_ret, two_pow_64.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (Z.of_N 64) with 64%Z.
  replace (- e)%Z with (2 ^ 64 - e + (-1) * 2 ^ 64)%Z by lia.
  rewrite Z_mod_plus_full. apply Z.mod_small. lia.
Qed.

Definition errnos_ok (es : list Z) : bool :=
  forallb (fun e => (1 <=? e)%Z && (e <=? 4095)%Z) es.

Lemma read_bytes_aux_length : forall mp k a w,
  read_bytes_aux mp a k = Some w -> length w = k.
Proof.
  intros mp k; induction k as [|k IH]; intros a w Hw; cbn in Hw.
  - inversion Hw. reflexivity.
  - destruct (mp a); [|discriminate].
    destruct (read_bytes_aux mp (a + 1) k) eqn:Hr; [|discriminate].
    inversion Hw; subst. cbn. now rewrite (IH _ _ Hr).
Qed.

Lemma read_bytes_map_length : forall mp a len w,
  read_bytes_map mp a len = Some w -> Z.of_nat (length w) = bv_unsigned len.
Proof.
  intros mp a len w Hw. rewrite read_bytes_map_eq in Hw.
  unfold word_to_nat in Hw.
  rewrite (read_bytes_aux_length _ _ _ _ Hw).
  pose proof (word_unsigned_range len). lia.
Qed.

Lemma readable_bytes_aux_full : forall mp k a w,
  read_bytes_aux mp a k = Some w -> readable_bytes_aux mp a k = w.
Proof.
  intros mp k; induction k as [|k IH]; intros a w Hw; cbn in *.
  - now inversion Hw.
  - destruct (mp a); [|discriminate].
    destruct (read_bytes_aux mp (a + 1) k) eqn:Hr; [|discriminate].
    inversion Hw; subst. now rewrite (IH _ _ Hr).
Qed.

Lemma readable_bytes_full : forall mp a len w,
  read_bytes_map mp a len = Some w -> readable_bytes mp a len = w.
Proof.
  intros. rewrite read_bytes_map_eq in *. rewrite readable_bytes_eq.
  now apply readable_bytes_aux_full.
Qed.

Lemma len_word_unsigned : forall {A} (l : list A),
  (Z.of_nat (length l) < two_pow_64)%Z ->
  bv_unsigned (len_word l) = Z.of_nat (length l).
Proof.
  intros A l Hl. unfold len_word.
  rewrite Z_to_bv_small; [reflexivity|].
  unfold bv_modulus. change (Z.of_N 64) with 64%Z.
  unfold two_pow_64 in Hl. lia.
Qed.

Lemma gather_prefix_full : forall mp iovs bs,
  gather_iovecs mp iovs = Some bs -> gather_prefix mp iovs = bs.
Proof.
  induction iovs as [|[base len] r IH]; intros bs Hg; cbn in *.
  - now inversion Hg.
  - destruct (read_bytes_map mp base len) as [w|] eqn:Hw; [|discriminate].
    destruct (gather_iovecs mp r) as [rest|] eqn:Hr; [|discriminate].
    inversion Hg; subst.
    rewrite (readable_bytes_full _ _ _ _ Hw).
    rewrite (read_bytes_map_length _ _ _ _ Hw), Z.eqb_refl.
    now rewrite (IH _ eq_refl).
Qed.

Lemma gather_iovecs_length : forall mp iovs bs,
  gather_iovecs mp iovs = Some bs -> Z.of_nat (length bs) = iovs_total iovs.
Proof.
  induction iovs as [|[base len] r IH]; intros bs Hg; cbn in *.
  - now inversion Hg.
  - destruct (read_bytes_map mp base len) as [w|] eqn:Hw; [|discriminate].
    destruct (gather_iovecs mp r) as [rest|] eqn:Hr; [|discriminate].
    inversion Hg; subst.
    rewrite length_app, Nat2Z.inj_add.
    rewrite (read_bytes_map_length _ _ _ _ Hw), (IH _ eq_refl). reflexivity.
Qed.

Lemma page_round_up_Z_mono : forall a b,
  (a <= b)%Z -> (page_round_up_Z a <= page_round_up_Z b)%Z.
Proof.
  intros a b H. unfold page_round_up_Z, page_size.
  apply Z.mul_le_mono_nonneg_r; [lia|].
  apply Z.div_le_mono; lia.
Qed.

Lemma access_okb_of_le : forall (buf : word) (count : Z),
  (0 <= count)%Z -> (bv_unsigned buf + count <= TASK_SIZE)%Z -> access_okb buf count = true.
Proof.
  intros buf count H0 H. unfold access_okb.
  pose proof (bv_unsigned_in_range 64 buf) as [Hb _].
  apply Bool.andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Ltac sys_unfold :=
  unfold record_copyins, with_copyins,
    err_ret, ret_only, errno_from, lowest_fd,
    set_fds, set_vmmaps, forget_vm_range,
    set_stdin, set_fs, set_halted, set_tid,
    get_model, get_fds, get_vmmaps, modify, input, sysno, arg,
    bind, pure, choose, alt, unmodeled, emit in *.

Lemma Ok_inj {A} : forall (x x' : A) m m' e e',
  Ok x m e = Ok x' m' e' -> x = x' /\ m = m' /\ e = e'.
Proof. intros x x' m m' e e' H. injection H. auto. Qed.

Lemma Ok_Unmodeled {A} : forall (x : A) m e, Ok x m e = Unmodeled -> False.
Proof. intros x m e H. discriminate H. Qed.

Lemma Unmodeled_Ok {A} : forall (x : A) m e, Unmodeled = Ok x m e -> False.
Proof. intros x m e H. discriminate H. Qed.

Lemma Some_inj' {A} : forall (x y : A), Some x = Some y -> x = y.
Proof. intros x y H. injection H. auto. Qed.

Lemma Some_None {A} : forall (x : A), Some x = None -> False.
Proof. intros x H. discriminate H. Qed.

Lemma None_Some {A} : forall (x : A), None = Some x -> False.
Proof. intros x H. discriminate H. Qed.

Ltac inv_sys :=
  repeat first
  [ progress subst
  | match goal with
    | H : exists _, _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    | H : Ok _ _ _ = Ok _ _ _ |- _ => apply Ok_inj in H; destruct H as (? & ? & ?); subst
    | H : Ok _ _ _ = Unmodeled |- _ => exfalso; exact (Ok_Unmodeled _ _ _ H)
    | H : Unmodeled = Ok _ _ _ |- _ => exfalso; exact (Unmodeled_Ok _ _ _ H)
    | H : Some _ = Some _ |- _ => apply Some_inj' in H; subst
    | H : Some _ = None |- _ => exfalso; exact (Some_None _ H)
    | H : None = Some _ |- _ => exfalso; exact (None_Some _ H)
    | H : False |- _ => contradiction
    | H : true = false |- _ => exfalso; exact (Bool.diff_true_false H)
    | H : false = true |- _ => exfalso; exact (Bool.diff_false_true H)
    | H : _ \/ _ |- _ => destruct H
    end
  | progress cbv beta zeta in * ].

Definition out_det (eff : SyscallEffect) (m' : Model) (evs : list event)
    (o : outcome SyscallEffect) : Prop :=
  o = Ok eff m' evs.

Lemma syscall_spec_29 : forall i m o,
  bv_unsigned (in_sysno i) = 29%Z ->
  syscall_spec i m o <-> ioctl_spec (fd32 (in_arg i 0)) (cmd32 (in_arg i 1)) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_56 : forall i m o,
  bv_unsigned (in_sysno i) = 56%Z ->
  syscall_spec i m o <-> openat_spec (fd32 (in_arg i 0)) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_57 : forall i m o,
  bv_unsigned (in_sysno i) = 57%Z ->
  syscall_spec i m o <-> close_spec (fd32 (in_arg i 0)) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_63 : forall i m o,
  bv_unsigned (in_sysno i) = 63%Z ->
  syscall_spec i m o <-> read_spec (fd32 (in_arg i 0)) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_66 : forall i m o,
  bv_unsigned (in_sysno i) = 66%Z ->
  syscall_spec i m o <-> writev_spec (fd32 (in_arg i 0)) (in_arg i 1) (in_arg i 2) i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma syscall_spec_96 : forall i m o,
  bv_unsigned (in_sysno i) = 96%Z ->
  syscall_spec i m o <-> set_tid_address_spec i m o.
Proof. intros i m o E; unfold syscall_spec, dispatch; rewrite E; reflexivity. Qed.

Lemma close_outcome : forall fd i m e o,
  fd_lookup (m_fds m) fd = Some e ->
  close_spec fd i m o <->
  o = Ok (mkEffect (Z_to_bv 64 0) [] []) (with_fds (fd_remove (m_fds m) fd) m) [].
Proof.
  intros fd i m e o Hlk. unfold close_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk.
    split; [|reflexivity]. eexists _, _, _, _. repeat split; reflexivity.
Qed.

Lemma ioctl_tty_outcome : forall fd req i m e o,
  fd_lookup (m_fds m) fd = Some e ->
  (forall rd wr, e <> FdUrandom rd wr) ->
  tty_only_request req = true ->
  ioctl_spec fd req i m o <->
  o = Ok (mkEffect (errno_ret ENOTTY) [] []) m [].
Proof.
  intros fd req i m e o Hlk Hnd Hreq. unfold ioctl_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk in *;
      destruct e; try (exfalso; eapply Hnd; reflexivity);
      rewrite ?Hreq in *; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk.
    split; [|reflexivity].
    destruct e; try (exfalso; eapply Hnd; reflexivity); rewrite ?Hreq; reflexivity.
Qed.

Lemma set_tid_fresh_outcome : forall i m o,
  m_tid m = None ->
  set_tid_address_spec i m o <->
  exists t, (0 < bv_unsigned t < PID_MAX_ENVELOPE)%Z
            /\ o = Ok (mkEffect t [] []) (with_tid t m) [].
Proof.
  intros i m o Htid. unfold set_tid_address_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Htid in *; inv_sys.
    eexists; split; [split; eassumption|reflexivity].
  - intros (t & Ht & ->). eexists _, _, _, _. split; [reflexivity|]. rewrite Htid.
    split; [|reflexivity]. eexists _, _, _, _. split; [exists t; split; [exact Ht|reflexivity]|].
    split; [|reflexivity]. eexists _, _, _, _. repeat split; reflexivity.
Qed.

Definition mmap_err_out (m : Model) (o : outcome SyscallEffect) : Prop :=
  exists e, In e mmap_errnos /\ o = Ok (mkEffect (errno_ret e) [] []) m [].

Lemma read_dir_outcome : forall fd buf count i m o dp,
  fd_lookup (m_fds m) fd = Some (FdDir dp) ->
  access_okb buf (bv_unsigned count) = true ->
  read_spec fd buf count i m o <->
  o = Ok (mkEffect (errno_ret EISDIR) [] []) m [].
Proof.
  intros fd buf count i m o dp Hlk Hacc. unfold read_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk, ?Hacc in *; cbn [negb] in *; inv_sys.
    reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk, Hacc. cbn [negb]. split; reflexivity.
Qed.

Lemma read_file_outcome : forall fd buf count i m o p off data w,
  fd_lookup (m_fds m) fd = Some (FdFile p off) ->
  access_okb buf (bv_unsigned count) = true ->
  rw_pos_einvalb off (bv_unsigned count) = false ->
  fs_ino_data (m_fs m) p = data ->
  let bs := file_read data off (Z_to_bv 64 (rw_count_clamp count)) in
  read_bytes_map (in_wmem i) buf (len_word bs) = Some w ->
  read_spec fd buf count i m o <->
  o = Ok (mkEffect (len_word bs) (delivered_writes buf bs) [])
         (with_fds (fd_insert (m_fds m) fd (FdFile p (off + len_word bs))) m) [].
Proof.
  intros fd buf count i m o p off data w Hlk Hacc Hpos Hfs. cbv zeta. intros Hw. subst data.
  unfold read_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk, Hacc in *; cbn [negb] in *;
      rewrite Hpos in *; cbv zeta in *; rewrite Hw in *; inv_sys; reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk, Hacc. cbn [negb].
    rewrite Hpos. cbv zeta. rewrite Hw.
    split; [|reflexivity]. eexists _, _, _, _. repeat split; reflexivity.
Qed.

(** A file read whose position plus count passes [2^63 - 1] answers -EINVAL and changes nothing. *)
Lemma read_file_einval_outcome : forall fd buf count i m o p off,
  fd_lookup (m_fds m) fd = Some (FdFile p off) ->
  access_okb buf (bv_unsigned count) = true ->
  rw_pos_einvalb off (bv_unsigned count) = true ->
  read_spec fd buf count i m o <->
  o = Ok (mkEffect (errno_ret EINVAL) [] []) m [].
Proof.
  intros fd buf count i m o p off Hlk Hacc Hpos. unfold read_spec. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys; rewrite Hlk, Hacc in *; cbn [negb] in *;
      rewrite Hpos in *; inv_sys. reflexivity.
  - intros ->. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
    eexists _, _, _, _. split; [reflexivity|]. rewrite Hlk, Hacc. cbn [negb]. rewrite Hpos.
    split; reflexivity.
Qed.

Definition open_reads (i : SyscallInput) (pathp : word) : list (word * nat) :=
  [(pathp, cstr_access_len_aux (in_mem i) pathp path_max)].

Definition after_copyins (R : list (word * nat)) (body : outcome SyscallEffect -> Prop)
    (o : outcome SyscallEffect) : Prop :=
  match o with
  | Ok eff m' evs => exists core, body (Ok core m' evs)
                                  /\ eff = with_copyins (R ++ eff_copyins core) core
  | Unmodeled => body Unmodeled
  end.

Lemma record_copyins_iff : forall R (spec : Sys SyscallEffect) i m o,
  record_copyins R spec i m o <-> after_copyins R (spec i m) o.
Proof.
  intros R spec i m o. unfold record_copyins, after_copyins, bind, pure.
  destruct o as [eff m' evs|]; split.
  - intros (core & m1 & evs1 & evs2 & Hc & Hp & ->). apply Ok_inj in Hp as (-> & -> & ->).
    exists core. rewrite app_nil_r. auto.
  - intros (core & Hc & ->). exists core, m', evs, []. rewrite app_nil_r. auto.
  - intros [H | (core & m1 & evs1 & _ & Hp)]; [exact H|]. exfalso. exact (Unmodeled_Ok _ _ _ Hp).
  - intros H. left. exact H.
Qed.

Lemma after_copyins_det : forall R body r m0 evs0,
  (forall o, body o <-> o = Ok (mkEffect r [] []) m0 evs0) ->
  forall o, after_copyins R body o <-> o = Ok (with_copyins R (mkEffect r [] [])) m0 evs0.
Proof.
  intros R body r m0 evs0 Hb o. unfold after_copyins. destruct o as [eff m' evs|]; split.
  - intros (core & Hc & ->). apply Hb in Hc. apply Ok_inj in Hc as (-> & -> & ->).
    cbn [eff_copyins]. rewrite app_nil_r. reflexivity.
  - intros H. apply Ok_inj in H as (-> & -> & ->). exists (mkEffect r [] []).
    split; [apply Hb; reflexivity|]. cbn [eff_copyins]. rewrite app_nil_r. reflexivity.
  - intros H. apply Hb in H. exfalso. exact (Unmodeled_Ok _ _ _ H).
  - intros H. exfalso. exact (Unmodeled_Ok _ _ _ H).
Qed.

Lemma err_ret_outcome : forall e i m o,
  err_ret e i m o <-> o = Ok (mkEffect (errno_ret e) [] []) m [].
Proof. intros. unfold err_ret, ret_only, pure. reflexivity. Qed.

Lemma bind_input_iff {A} : forall (k : SyscallInput -> Sys A) i m o,
  bind input k i m o <-> k i i m o.
Proof.
  intros k i m o. unfold bind, input. destruct o as [y m2 evs|]; split.
  - intros (x & m1 & evs1 & evs2 & Hx & Hk & ->). apply Ok_inj in Hx as (-> & -> & ->). exact Hk.
  - intros Hk. exists i, m, [], evs. auto.
  - intros [H | (x & m1 & evs1 & Hx & Hk)]; [discriminate H|]. apply Ok_inj in Hx as (-> & -> & ->). exact Hk.
  - intros Hk. right. exists i, m, []. auto.
Qed.

(* -------------------------------------------------------------------------
   The read-only open of a one-component name on the #2049 file model:
   the name resolves through [Fs.resolve] from the working directory, and a
   descriptor holds an inode ([FdFile]), a directory key ([FdDir]) or a
   device kind.  The flag words are the two the pinned harness passes.
   ------------------------------------------------------------------------- *)

Definition open_v5_flags (fl : word) : Prop := fl = Z_to_bv 64 133120 \/ fl = Z_to_bv 64 165888.

Lemma open_v5_flags_shape : forall fl, open_v5_flags fl ->
  modeled_open_flags fl = true /\ open_shape fl = 0%Z /\ open_walk_mode fl = Fs.WalkFull false false.
Proof. intros fl [-> | ->]; repeat split; reflexivity. Qed.

Definition open_md : Fs.WalkMode := Fs.WalkFull false false.

Definition efferr_r (e : Z) : SyscallEffect := mkEffect (errno_ret e) [] [].

(** The answers of [open_result_spec] at [m] for entry [ent]; [unpin] for the device kinds. *)
Definition open_ok_rel (m : Model) (ent : FdEntry) (unpin : bool) (rsp : SyscallEffect) (m' : Model) : Prop :=
  (exists e, In e openat_errnos /\ rsp = efferr_r e /\ m' = m)
  \/ (fd_lookup (m_fds m) (alloc_fd (m_fds m)) = None /\ rsp = mkEffect (alloc_fd (m_fds m)) [] [] /\
      m' = with_fds (fd_insert (m_fds m) (alloc_fd (m_fds m)) ent)
             (if unpin then with_fd_unpinned (alloc_fd (m_fds m)) m else m)).

(** The answers of [openat_read_spec r m], copy-ins removed. *)
Definition resolved_rel (m : Model) (r : Fs.Resolved) (rsp : SyscallEffect) (m' : Model) : Prop :=
  match r with
  | Fs.RFound k Fs.EDir => open_ok_rel m (FdDir k) false rsp m'
  | Fs.RFound _ (Fs.EFile ino) => open_ok_rel m (FdFile ino (Z_to_bv 64 0)) false rsp m'
  | Fs.RFound _ (Fs.EDev Fs.DevNull) => open_ok_rel m (FdDevNull true false) true rsp m'
  | Fs.RFound _ (Fs.EDev Fs.DevUrandom) => open_ok_rel m (FdUrandom true false) true rsp m'
  | Fs.RFound _ (Fs.ELink _) => rsp = efferr_r ELOOP /\ m' = m
  | Fs.RMissing _ _ => rsp = efferr_r ENOENT /\ m' = m
  | Fs.RAbsent _ => rsp = efferr_r ENOENT /\ m' = m
  | Fs.RNotDir _ => rsp = efferr_r ENOTDIR /\ m' = m
  | Fs.RLoop => rsp = efferr_r ELOOP /\ m' = m
  | Fs.ROutside => False
  | Fs.RParent _ _ => False
  end.

Definition open_res_of (m : Model) (p : path) : Fs.Resolved :=
  Fs.wr_res (Fs.resolve_res open_md (m_fs m) (m_cwd m) p).

Definition open_errs (m : Model) (p : path) : list Z :=
  walk_errnos (Fs.path_last_kind p) (Fs.resolve_res open_md (m_fs m) (m_cwd m) p).

(** Every answer of the open, copy-ins removed: a refusal of the walk, or an answer of the resolved arm. *)
Definition open_rel (p : path) (m : Model) (rsp : SyscallEffect) (m' : Model) : Prop :=
  (exists e, In e (open_errs m p) /\ rsp = efferr_r e /\ m' = m)
  \/ resolved_rel m (open_res_of m p) rsp m'.

Definition res_modeled (r : Fs.Resolved) : Prop :=
  match r with Fs.ROutside | Fs.RParent _ _ => False | _ => True end.

Lemma open_errs_small : forall m p e, In e (open_errs m p) -> In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG].
Proof.
  intros m p e H. unfold open_errs, walk_errnos in H.
  repeat match goal with
  | H : In _ (_ ++ _) |- _ => apply in_app_iff in H; destruct H as [H|H]
  | H : In _ (if ?b then _ else _) |- _ => destruct b
  | H : In _ (match ?x with _ => _ end) |- _ => destruct x
  | H : In _ [] |- _ => destruct H
  | H : In _ (_ :: _) |- _ => destruct H as [<-|H]
  end; cbn; tauto.
Qed.

Lemma enomem_open_errs : forall m p, In ENOMEM (open_errs m p).
Proof.
  intros m p. unfold open_errs, walk_errnos. apply in_app_iff. left.
  destruct (Fs.path_last_kind p); cbn; tauto.
Qed.

Section ZFacts.
Local Open Scope Z_scope.

Lemma errno_big : forall e, In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG] ->
  4096 < bv_unsigned (errno_ret e).
Proof.
  intros e H. repeat (destruct H as [<-|H]; [vm_compute; reflexivity|]). destruct H.
Qed.

Lemma rs_alloc_fd_aux_le : forall f fds c, bv_unsigned c + Z.of_nat f < 2^64 ->
  bv_unsigned (alloc_fd_aux fds c f) <= bv_unsigned c + Z.of_nat f.
Proof.
  induction f as [|f IH]; intros fds c Hc; cbn [alloc_fd_aux]; [lia|].
  destruct (fd_lookup fds c); [|lia].
  pose proof (bv_unsigned_in_range 64 c) as [Hc0 _].
  match goal with |- context [alloc_fd_aux fds ?c' f] =>
    assert (E : bv_unsigned c' = bv_unsigned c + 1);
    [| pose proof (IH fds c' ltac:(rewrite E; lia)) as IH'; rewrite E in IH'; lia] end.
  rewrite bv_add_unsigned.
  match goal with |- bv_wrap _ (_ + bv_unsigned ?one) = _ => change (bv_unsigned one) with 1 end.
  apply bv_wrap_small. unfold bv_modulus. cbn. lia.
Qed.

Lemma rs_alloc_fd_le : forall fds, bv_unsigned (alloc_fd fds) <= 4096.
Proof.
  intros fds. unfold alloc_fd.
  assert (H : bv_unsigned (alloc_fd_aux fds (Z_to_bv 64 0) 4096) <= bv_unsigned (Z_to_bv 64 0) + Z.of_nat 4096)
    by (apply rs_alloc_fd_aux_le; vm_compute; reflexivity).
  change (bv_unsigned (Z_to_bv 64 0)) with 0 in H. change (Z.of_nat 4096) with 4096 in H. lia.
Qed.

Lemma alloc_fd_not_errno : forall fds e, In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG] ->
  alloc_fd fds <> errno_ret e.
Proof.
  intros fds e He Heq. pose proof (rs_alloc_fd_le fds) as H1. pose proof (errno_big e He) as H2.
  rewrite Heq in H1. lia.
Qed.

End ZFacts.

Ltac sys_open_unfold :=
  unfold open_devnull, open_urandom, open_result_spec, err_ret, ret_only, errno_from, lowest_fd,
    modify, bind, pure, choose, alt, unmodeled in *.

Section OpenV5.
  Variables (dirfd pathp flags : word) (i : SyscallInput) (m : Model) (p : path).
  Hypotheses (Hdir : dirfd = AT_FDCWD32) (Hfl : open_v5_flags flags)
    (Hp : read_cstr (in_mem i) pathp = CstrOk p) (Hne : p <> [])
    (Hpfd : proc_self_fd p = None) (Hfree : lowest_fd_none (m_fds m) = false).

  Lemma open_body_resolved : forall o,
    openat_body_spec i m dirfd pathp flags i m o <-> openat_read_spec (open_res_of m p) m i m o.
  Proof.
    intros o. destruct (open_v5_flags_shape _ Hfl) as (_ & Hsh & Hmd).
    unfold openat_body_spec. rewrite Hp.
    replace (path_eqb p []) with false by (destruct p; [congruence|reflexivity]).
    rewrite Hdir, bv_eqb_refl. cbn [negb]. unfold openat_resolved_spec. rewrite Hpfd, Hmd, Hsh.
    unfold Fs.resolve, open_res_of, open_md. cbv zeta. reflexivity.
  Qed.

  Lemma open_fetched : openat_name_fetched i pathp = true.
  Proof. unfold openat_name_fetched. rewrite Hp. destruct p; [congruence|reflexivity]. Qed.

  Lemma open_reached : walk_reached (open_walk_mode flags) i m pathp = Some (open_errs m p).
  Proof.
    destruct (open_v5_flags_shape _ Hfl) as (_ & _ & Hmd). unfold walk_reached. rewrite Hp.
    replace (path_eqb p []) with false by (destruct p; [congruence|reflexivity]).
    rewrite Hmd. reflexivity.
  Qed.

  Lemma open_core_iff : forall o,
    openat_core_spec dirfd pathp flags i m o <->
    walk_refusals open_md pathp (openat_body_spec i m dirfd pathp flags) i m o.
  Proof.
    intros o. destruct (open_v5_flags_shape _ Hfl) as (Hmod & _ & Hmd).
    unfold openat_core_spec. split; intros H.
    - apply bind_input_model in H. rewrite Hmod, open_fetched, Hfree in H. cbn [negb andb] in H.
      rewrite Hmd in H. exact H.
    - apply bind_input_model. rewrite Hmod, open_fetched, Hfree. cbn [negb andb]. rewrite Hmd. exact H.
  Qed.

  Lemma read_arm_sound : forall r ce m' evs,
    openat_read_spec r m i m (Ok ce m' evs) -> evs = [] /\ resolved_rel m r (with_copyins [] ce) m'.
  Proof.
    intros r ce m' evs H.
    destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      cbn [openat_read_spec] in H; cbn [resolved_rel]; sys_open_unfold; inv_sys;
      try (split; [reflexivity|]); unfold efferr_r.
    all: first [ split; reflexivity
               | left; eexists; split; [eassumption|split; reflexivity]
               | right; split; [assumption|split; reflexivity] ].
  Qed.

  Lemma read_arm_complete : forall r rsp m',
    resolved_rel m r rsp m' -> exists ce, with_copyins [] ce = rsp /\ openat_read_spec r m i m (Ok ce m' []).
  Proof.
    intros r rsp m' H.
    destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      cbn [resolved_rel] in H; cbn [openat_read_spec]; try contradiction.
    all: try (destruct H as [-> ->]; eexists; split; [|sys_open_unfold; reflexivity]; reflexivity).
    all: destruct H as [(e & He & -> & ->) | (Hf & -> & ->)];
      [exists (efferr_r e) | exists (mkEffect (alloc_fd (m_fds m)) [] [])]; (split; [reflexivity|]);
      sys_open_unfold.
    all: first
      [ left; eexists _, _, _, _; split; [exists e; split; [exact He|reflexivity]|]; split; reflexivity
      | right; eexists _, _, _, _; split; [eexists; split; [split; [exact Hf|reflexivity]|reflexivity]|];
        split; [|reflexivity]; eexists _, _, _, _; repeat split; reflexivity ].
  Qed.

  Lemma read_arm_err : forall r e m1 evs1, In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG] ->
    openat_read_spec r m i m (Ok (efferr_r e) m1 evs1) -> m1 = m /\ evs1 = [].
  Proof.
    intros r e m1 evs1 He H. destruct (read_arm_sound _ _ _ _ H) as [-> Hr]. split; [|reflexivity].
    destruct r as [k e0| | | | | |]; [destruct e0 as [ino| |d|b]; [| |destruct d|] | | | | | |];
      cbn [resolved_rel] in Hr; try contradiction; try (destruct Hr as [_ ->]; reflexivity).
    all: destruct Hr as [(e1 & _ & _ & ->) | (_ & Heq & _)]; [reflexivity|].
    all: exfalso; injection Heq as Heq; exact (alloc_fd_not_errno _ _ He (eq_sym Heq)).
  Qed.

  Lemma openat_v5_sound : forall eff m' evs,
    openat_spec dirfd pathp flags i m (Ok eff m' evs) -> evs = [] /\ open_rel p m (with_copyins [] eff) m'.
  Proof using dirfd pathp flags i m p Hdir Hfl Hp Hne Hpfd Hfree.
    intros eff m' evs H. unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H.
    unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & He & Ho & _)].
    - apply record_copyins_iff in H. destruct H as (ce & Hc & ->).
      apply open_core_iff in Hc. unfold walk_refusals in Hc.
      destruct Hc as [Hb | (_ & es & e & Hw & Hin & Ho & _)].
      + apply open_body_resolved in Hb. destruct (read_arm_sound _ _ _ _ Hb) as [-> Hr].
        split; [reflexivity|]. right. exact Hr.
      + pose proof open_reached as Hr. destruct (open_v5_flags_shape _ Hfl) as (_ & _ & Hmd).
        rewrite Hmd in Hr. change (walk_reached open_md i m pathp = Some (open_errs m p)) in Hr.
        rewrite Hr in Hw. apply Some_inj' in Hw. subst es.
        apply Ok_inj in Ho as (-> & -> & ->). split; [reflexivity|]. left. exists e.
        split; [exact Hin|split; reflexivity].
    - apply Ok_inj in Ho as (-> & -> & ->). split; [reflexivity|]. left.
      cbn in He. destruct He as [<- | []]. exists ENOMEM. split; [apply enomem_open_errs|split; reflexivity].
  Qed.

  Lemma openat_v5_complete : forall rsp m',
    res_modeled (open_res_of m p) ->
    open_rel p m rsp m' -> exists eff, with_copyins [] eff = rsp /\ openat_spec dirfd pathp flags i m (Ok eff m' []).
  Proof using dirfd pathp flags i m p Hdir Hfl Hp Hne Hpfd Hfree.
    intros rsp m' Hmodl Hrel.
    set (R := [(pathp, cstr_access_len_aux (in_mem i) pathp path_max)]).
    assert (Hnu : ~ openat_body_spec i m dirfd pathp flags i m Unmodeled).
    { intros Hu. apply open_body_resolved in Hu. revert Hmodl Hu.
      destruct (open_res_of m p) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
        cbn [res_modeled openat_read_spec]; intros Hm Hu; sys_open_unfold; inv_sys; try contradiction;
        discriminate. }
    assert (Hcore : exists ce, with_copyins [] ce = rsp /\ openat_core_spec dirfd pathp flags i m (Ok ce m' [])).
    { destruct Hrel as [(e & He & -> & ->) | Hr].
      - destruct (Classical_Prop.classic (exists m1 evs1,
                    openat_body_spec i m dirfd pathp flags i m (Ok (efferr_r e) m1 evs1))) as [(m1 & evs1 & Hb) | Hnb].
        + pose proof Hb as Hb'. apply open_body_resolved in Hb'.
          destruct (read_arm_err _ _ _ _ (open_errs_small _ _ _ He) Hb') as [-> ->].
          exists (efferr_r e). split; [reflexivity|]. apply open_core_iff. left. exact Hb.
        + exists (efferr_r e). split; [reflexivity|]. apply open_core_iff. right.
          split; [exact Hnu|]. exists (open_errs m p), e.
          split; [|split; [exact He|split; [reflexivity|]]].
          * destruct (open_v5_flags_shape _ Hfl) as (_ & _ & Hmd). pose proof open_reached as Hr.
            rewrite Hmd in Hr. exact Hr.
          * intros m1 evs1 Hb. apply Hnb. exists m1, evs1. exact Hb.
      - destruct (read_arm_complete _ _ _ Hr) as (ce & Hce & Hb). exists ce. split; [exact Hce|].
        apply open_core_iff. left. apply open_body_resolved. exact Hb. }
    destruct Hcore as (ce & Hce & Hc).
    exists (with_copyins (R ++ eff_copyins ce) ce). split; [rewrite <- Hce; reflexivity|].
    unfold openat_spec. apply bind_input_iff. unfold getname_refusals. left.
    apply record_copyins_ok. exact Hc.
  Qed.

  Lemma openat_v5_modeled :
    res_modeled (open_res_of m p) -> ~ openat_spec dirfd pathp flags i m Unmodeled.
  Proof using dirfd pathp flags i m p Hdir Hfl Hp Hne Hpfd Hfree.
    intros Hmodl H. unfold openat_spec in H. apply bind_input_iff in H. cbv beta in H.
    unfold getname_refusals in H.
    destruct H as [H | (_ & reads & e & _ & _ & Ho & _)]; [|discriminate Ho].
    apply record_copyins_iff in H. cbn [after_copyins] in H. apply open_core_iff in H.
    unfold walk_refusals in H. destruct H as [H | (_ & es & e & _ & _ & Ho & _)]; [|discriminate Ho].
    apply open_body_resolved in H. revert Hmodl H.
    destruct (open_res_of m p) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      cbn [res_modeled openat_read_spec]; intros Hm Hu; sys_open_unfold; inv_sys; try contradiction;
      discriminate.
  Qed.
End OpenV5.

Lemma fifc_same : forall b z, fault_in_first_copyb b z z = false.
Proof. intros b z. unfold fault_in_first_copyb. rewrite Z.ltb_irrefl. reflexivity. Qed.

Lemma cap_iovecs_aux_id : forall iovs left,
  (iovs_total iovs <= left)%Z -> cap_iovecs_aux iovs left = iovs.
Proof.
  induction iovs as [|[b n] r IH]; intros left H; [reflexivity|].
  cbn [cap_iovecs_aux]. cbn [iovs_total] in H. pose proof (iovs_total_nonneg r).
  rewrite Z.min_r by lia. rewrite Z_to_bv_bv_unsigned, IH by lia. reflexivity.
Qed.

Lemma cap_iovecs_id_rw : forall iovs,
  (iovs_total iovs <= MAX_RW_COUNT)%Z -> cap_iovecs iovs = iovs.
Proof.
  intros iovs H. unfold cap_iovecs. apply cap_iovecs_aux_id.
  unfold MAX_RW_COUNT in *. lia.
Qed.

Lemma input_model_bind : forall (k : SyscallInput -> Model -> Sys SyscallEffect) i m o,
  (bind input (fun i0 => bind get_model (fun m0 => k i0 m0))) i m o <-> k i m i m o.
Proof.
  intros k i m o. unfold bind, input, get_model. destruct o as [eff m' evs|]; split.
  - intros (i0 & m1 & e1 & e2 & Hi & (m0 & m2 & e3 & e4 & Hm & Hk & ->) & ->).
    apply Ok_inj in Hi as (-> & -> & ->). apply Ok_inj in Hm as (-> & -> & ->). exact Hk.
  - intros Hk. exists i, m, [], evs. split; [reflexivity|]. split; [|reflexivity].
    exists m, m, [], evs. split; [reflexivity|]. split; [exact Hk|reflexivity].
  - intros [H | (i0 & m1 & e1 & Hi & [H | (m0 & m2 & e2 & Hm & Hk)])];
      [exfalso; exact (Unmodeled_Ok _ _ _ H) | exfalso; exact (Unmodeled_Ok _ _ _ H) |].
    apply Ok_inj in Hi as (-> & -> & ->). apply Ok_inj in Hm as (-> & -> & ->). exact Hk.
  - intros Hk. right. exists i, m, []. split; [reflexivity|]. right.
    exists m, m, []. split; [reflexivity| exact Hk].
Qed.

(* LPS 's writev_spec reads the launch fact
   m_channel_reader before a nonempty channel transfer (Sys/Fs/ReadWrite.v l.2882: "else if negb (m_channel_reader m)
   then sigpipe_write"). The lemma characterizes the transfer, so it takes the reader as a premise; Run.valid_input
   pins in_channel_reader = true at launch (Run.v l.4606) and no node step writes it. *)
Lemma writev_chan_outcome : forall fd iov iovcnt i m o ch iovs bs,
  fd_lookup (m_fds m) fd = Some (FdChannel ch) ->
  w_is0 ch = false ->
  m_channel_reader m = true ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  (iovs_total iovs <= MAX_RW_COUNT)%Z ->
  gather_iovecs (in_mem i) iovs = Some bs ->
  (1 <= Z.of_nat (length bs))%Z ->
  let CA := import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt) in
  writev_spec fd iov iovcnt i m o <->
  exists k, (1 <= k <= length bs)%nat /\
    o = Ok (mkEffectU (Z_to_bv 64 (Z.of_nat k)) [] [] [] [] (CA ++ iov_prefix_accesses iovs k))
           m (map (WriteEv ch) (firstn k bs)).
Proof.
  intros fd iov iovcnt i m o ch iovs bs Hfd Hch Hrdr Himp Htot Hg Hbs1.
  cbv zeta.
  pose proof (gather_iovecs_length _ _ _ Hg) as Hlen.
  pose proof (cap_iovecs_id_rw _ Htot) as Hcap.
  assert (Herrk : forall k, (k <= length bs)%nat ->
            addr_is_error_b (len_word (firstn k bs)) = false).
  { intros k Hk. unfold addr_is_error_b, two_pow_64. apply Z.ltb_ge.
    rewrite len_word_unsigned by (rewrite firstn_length_le by lia; unfold two_pow_64;
                                   unfold MAX_RW_COUNT in Htot; lia).
    rewrite firstn_length_le by lia. unfold MAX_RW_COUNT in Htot. lia. }
  unfold writev_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  rewrite Hfd, Hch, Hrdr. cbn [negb].
  transitivity
    (record_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt))
       (ds <- choose (fun ds : list byte =>
                       (1 <= Z.of_nat (length ds))%Z
                       /\ (Z.of_nat (length ds) < two_pow_64)%Z
                       /\ addr_is_error_b (len_word ds) = false
                       /\ ds = firstn (length ds) bs) ;;
        emit (map (WriteEv ch) ds) ;;
        record_copyins (iov_prefix_accesses (cap_iovecs iovs) (length ds))
          (ret_only (len_word ds)))%sys i m o).
  { rewrite Himp. unfold writev_gathered.
    rewrite Hcap, (gather_prefix_full _ _ _ Hg). cbv zeta.
    rewrite <- Hlen.
    replace (Z.of_nat (length bs) =? 0)%Z with false by (symmetry; apply Z.eqb_neq; lia).
    replace (length bs =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (addr_is_error_b (len_word bs)) with false
      by (symmetry; rewrite <- (firstn_all bs); rewrite (Herrk (length bs)) by lia; reflexivity).
    rewrite fifc_same. reflexivity. }
  rewrite Hcap. sys_unfold.
  split.
  - destruct o as [x m' evs|]; intros H; inv_sys.
    match goal with Hds : ?ds = firstn (length ?ds) bs |- _ =>
      exists (length ds); rewrite <- Hds;
      assert (Hk : (length ds <= length bs)%nat)
        by (rewrite Hds; rewrite length_firstn; apply Nat.le_min_r)
    end.
    split; [lia|]. rewrite !app_nil_r. unfold len_word. reflexivity.
  - intros (k & Hk & ->).
    assert (Hlk : length (firstn k bs) = k) by (apply firstn_length_le; lia).
    eexists _, _, _, _. split.
    + eexists _, _, _, _. split.
      * exists (firstn k bs). split; [|reflexivity].
        rewrite Hlk. split; [lia|]. split; [unfold two_pow_64, MAX_RW_COUNT in *; lia|].
        split; [apply Herrk; lia|reflexivity].
      * split; [|reflexivity]. eexists _, _, _, _. split; [reflexivity|]. split; [|reflexivity].
        eexists _, _, _, _. split; [reflexivity|]. split; reflexivity.
    + rewrite Hlk, !app_nil_r. unfold len_word. rewrite Hlk. split; reflexivity.
Qed.

Lemma writev_chan_zero_outcome : forall fd iov iovcnt i m o ch iovs,
  fd_lookup (m_fds m) fd = Some (FdChannel ch) ->
  w_is0 ch = false ->
  import_iovecs (in_mem i) iov (iovcnt32 iovcnt) = ImpOk iovs ->
  iovs_total iovs = 0%Z ->
  writev_spec fd iov iovcnt i m o <->
  o = Ok (with_copyins (import_iovecs_accesses (in_mem i) iov (iovcnt32 iovcnt))
                       (mkEffect (Z_to_bv 64 0) [] [])) m [].
Proof.
  intros fd iov iovcnt i m o ch iovs Hfd Hch Himp Htot.
  assert (Htot' : (iovs_total iovs <= MAX_RW_COUNT)%Z) by (rewrite Htot; unfold MAX_RW_COUNT; lia).
  pose proof (cap_iovecs_id_rw _ Htot') as Hcap.
  unfold writev_spec. rewrite (input_model_bind (fun i0 m0 => _)). cbv beta.
  rewrite Hfd, Hch, Himp. cbv zeta.
  rewrite Hcap, Htot. cbn [Z.eqb].
  rewrite record_copyins_iff. apply after_copyins_det. intros o'. unfold ret_only, pure. reflexivity.
Qed.
