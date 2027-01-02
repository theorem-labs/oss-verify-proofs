(** * GzInst.GzGhost — what each file action keeps of the ghost's file predicates (port-small, 2026-10-20)

    The file part of every file contract's frame: [GzSt.ghost_keep s s'] for the ghost update of each file
    action, under that action's guard (the states [GzSt] does not send to [munr]).  From the lookup algebra of
    lps's fd table ([fd_insert], [fd_remove], [ino_held]) and of the inodes' bytes ([Fs.fs_set_ino_data],
    [Open.create_file_fs], [Fs.fs_unlink_file], [file_write] at the end of a file).

    #2049 (         edition p6g2): a descriptor holds an inode, so "a fd names the path p" became "a fd holds the
    inode i" ([names_e], [State.ino_held]) and every file fact reads the inode's bytes ([Fs.fs_ino_data]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The fd table                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma bv_eqb_refl64 : forall a : word, bv_eqb a a = true.
Proof. intros a. apply bv_eqb_eq. reflexivity. Qed.

Lemma bv_eqb_sym64 : forall a b : word, bv_eqb a b = bv_eqb b a.
Proof.
  intros a b. destruct (bv_eqb a b) eqn:E1, (bv_eqb b a) eqn:E2; try reflexivity.
  - apply bv_eqb_eq in E1. subst. rewrite bv_eqb_refl64 in E2. discriminate.
  - apply bv_eqb_eq in E2. subst. rewrite bv_eqb_refl64 in E1. discriminate.
Qed.

Lemma fd_lookup_remove : forall fds k k',
  fd_lookup (fd_remove fds k) k' = if bv_eqb k k' then None else fd_lookup fds k'.
Proof.
  intros fds k k'. unfold fd_remove. induction fds as [|[k0 e0] r IH]; cbn [List.filter fst].
  - destruct (bv_eqb k k'); reflexivity.
  - destruct (bv_eqb k0 k) eqn:E0; cbn [negb fd_lookup].
    + rewrite IH. apply bv_eqb_eq in E0. subst k0. destruct (bv_eqb k k'); reflexivity.
    + destruct (bv_eqb k0 k') eqn:E1.
      * apply bv_eqb_eq in E1. subst k0. rewrite bv_eqb_sym64, E0. reflexivity.
      * rewrite IH. destruct (bv_eqb k k'); reflexivity.
Qed.

Lemma fd_lookup_insert : forall fds k e k',
  fd_lookup (fd_insert fds k e) k' = if bv_eqb k k' then Some e else fd_lookup fds k'.
Proof.
  intros fds k e k'. change (fd_insert fds k e) with ((k, e) :: fd_remove fds k). cbn [fd_lookup].
  rewrite fd_lookup_remove. destruct (bv_eqb k k'); reflexivity.
Qed.

(** [e] holds the inode [i]. *)
Definition names_e (e : FdEntry) (i : Fs.ino) : bool :=
  match e with FdFile j _ | FdFileW j _ | FdFileA j _ | FdFileRW j _ => Z.eqb i j | _ => false end.

Lemma names_cons : forall k e r i, ino_held ((k, e) :: r) i = names_e e i || ino_held r i.
Proof.
  intros k e r i. unfold ino_held. cbn [existsb snd].
  destruct e; cbn [entry_ino names_e]; try reflexivity; rewrite Z.eqb_sym; reflexivity.
Qed.

Lemma names_In : forall fds i, ino_held fds i = true <-> exists x, In x fds /\ names_e (snd x) i = true.
Proof.
  induction fds as [|[k0 e0] r IH]; intros i.
  - cbn. split; [discriminate| intros (x & [] & _)].
  - rewrite names_cons, orb_true_iff, IH. cbn [In]. split.
    + intros [H|(x & Hx & H)]; [exists (k0, e0); split; [left; reflexivity| exact H]| exists x; split; [right; exact Hx| exact H]].
    + intros (x & [<-|Hx] & H); [left; exact H| right; exists x; split; [exact Hx| exact H]].
Qed.

Lemma names_remove : forall fds k i, ino_held (fd_remove fds k) i = true -> ino_held fds i = true.
Proof.
  intros fds k i H. apply names_In in H as (x & Hx & Hn). apply names_In. exists x. split; [| exact Hn].
  unfold fd_remove in Hx. apply filter_In in Hx as [Hx _]. exact Hx.
Qed.

Lemma names_of_lookup : forall fds k e i, fd_lookup fds k = Some e -> names_e e i = true ->
  ino_held fds i = true.
Proof.
  induction fds as [|[k0 e0] r IH]; intros k e i H1 H2; cbn [fd_lookup] in H1; [discriminate|].
  rewrite names_cons. apply orb_true_iff.
  destruct (bv_eqb k0 k); [injection H1 as <-; left; exact H2| right; exact (IH _ _ _ H1 H2)].
Qed.

(**          e3: a fd that holds [i] for writing is found by [GzSt.open_wheldb]'s search. *)
Lemma wnames_of_lookup : forall fds k e i, fd_lookup fds k = Some e -> wnames_e e i = true ->
  existsb (fun ke => wnames_e (snd ke) i) fds = true.
Proof.
  induction fds as [|[k0 e0] r IH]; intros k e i H1 H2; cbn [fd_lookup] in H1; [discriminate|].
  cbn [existsb snd]. apply orb_true_iff.
  destruct (bv_eqb k0 k); [injection H1 as <-; left; exact H2| right; exact (IH _ _ _ H1 H2)].
Qed.

Lemma remove_insert_same : forall fds k e, fd_remove (fd_insert fds k e) k = fd_remove fds k.
Proof.
  intros fds k e. change (fd_insert fds k e) with ((k, e) :: fd_remove fds k). unfold fd_remove.
  cbn [List.filter fst]. rewrite bv_eqb_refl64. cbn [negb].
  induction fds as [|[k0 e0] r IH]; cbn [List.filter fst]; [reflexivity|].
  destruct (bv_eqb k0 k) eqn:E; cbn [negb]; [exact IH|]. cbn [List.filter fst]. rewrite E. cbn [negb]. f_equal. exact IH.
Qed.

Lemma remove_insert_other : forall fds k e k', bv_eqb k k' = false ->
  fd_remove (fd_insert fds k e) k' = (k, e) :: fd_remove (fd_remove fds k) k'.
Proof.
  intros fds k e k' H. change (fd_insert fds k e) with ((k, e) :: fd_remove fds k). unfold fd_remove at 1.
  cbn [List.filter fst]. rewrite H. reflexivity.
Qed.

Lemma names_remove_remove : forall fds a b i, ino_held (fd_remove (fd_remove fds a) b) i = true ->
  ino_held (fd_remove fds b) i = true.
Proof.
  intros fds a b i H. apply names_In in H as (x & Hx & Hn). apply names_In. exists x. split; [| exact Hn].
  unfold fd_remove in *. apply filter_In in Hx as [Hx Hb]. apply filter_In in Hx as [Hx _].
  apply filter_In. split; [exact Hx| exact Hb].
Qed.

(** Only [fd] holds [i]: any fd whose entry holds [i] is [fd]. *)
Lemma only_fd_lookup : forall fds fd i k e, only_fd fds fd i = true -> fd_lookup fds k = Some e ->
  names_e e i = true -> k = wz fd.
Proof.
  intros fds fd i k e H1 H2 H3. unfold only_fd in H1. apply negb_true_iff in H1.
  destruct (bv_eqb (wz fd) k) eqn:E; [apply bv_eqb_eq in E; symmetry; exact E|].
  exfalso. assert (H4 : fd_lookup (fd_remove fds (wz fd)) k = Some e) by (rewrite fd_lookup_remove, E; exact H2).
  pose proof (names_of_lookup _ _ _ _ H4 H3). congruence.
Qed.

(** [k]'s new entry, which does not hold [q], keeps another fd's [only_fd] for [q]. *)
Lemma only_fd_insert_other : forall fds k e fd' q, bv_eqb k (wz fd') = false -> names_e e q = false ->
  only_fd fds fd' q = true -> only_fd (fd_insert fds k e) fd' q = true.
Proof.
  intros fds k e fd' q Hk He H. unfold only_fd in *. apply negb_true_iff in H. apply negb_true_iff.
  rewrite remove_insert_other by exact Hk. rewrite names_cons, He. cbn [orb].
  destruct (ino_held (fd_remove (fd_remove fds k) (wz fd')) q) eqn:E; [| reflexivity].
  rewrite (names_remove_remove _ _ _ _ E) in H. discriminate.
Qed.

Lemma only_fd_insert_same : forall fds fd e i, only_fd fds fd i = true -> only_fd (fd_insert fds (wz fd) e) fd i = true.
Proof. intros fds fd e i H. unfold only_fd in *. rewrite remove_insert_same. exact H. Qed.

Lemma only_fd_remove : forall fds k fd i, only_fd fds fd i = true -> only_fd (fd_remove fds k) fd i = true.
Proof.
  intros fds k fd i H. unfold only_fd in *. apply negb_true_iff in H. apply negb_true_iff.
  destruct (ino_held (fd_remove (fd_remove fds k) (wz fd)) i) eqn:E; [| reflexivity].
  rewrite (names_remove_remove _ _ _ _ E) in H. discriminate.
Qed.

(* ------------------------------------------------------------------------- *)
(* The names (kept statements; #2049 proofs from the model's tree lemmas)    *)
(* ------------------------------------------------------------------------- *)

Lemma path_eqb_sym : forall p q, path_eqb p q = path_eqb q p.
Proof.
  intros p q. destruct (path_eqb p q) eqn:E1, (path_eqb q p) eqn:E2; try reflexivity.
  - apply path_eqb_eq in E1. subst. rewrite path_eqb_refl in E2. discriminate.
  - apply path_eqb_eq in E2. subst. rewrite path_eqb_refl in E1. discriminate.
Qed.

Lemma fs_lookup_set : forall fs p d q, fs_lookup (fs_set fs p d) q = if path_eqb q p then Some d else fs_lookup fs q.
Proof.
  intros fs p d q. destruct (path_eqb q p) eqn:E.
  - apply path_eqb_eq in E. subst q. apply Fs.fs_lookup_set_eq.
  - apply Fs.fs_lookup_set_neq. exact E.
Qed.

Lemma fs_lookup_remove_other : forall fs p q, path_eqb q p = false -> fs_lookup (fs_remove fs p) q = fs_lookup fs q.
Proof. intros fs p q H. apply Fs.fs_lookup_remove_neq. exact H. Qed.

(* ------------------------------------------------------------------------- *)
(* The inodes' bytes                                                         *)
(* ------------------------------------------------------------------------- *)

Lemma ino_data_set : forall fs i d j,
  fs_ino_data (Fs.fs_set_ino_data fs i d) j = if Z.eqb j i then d else fs_ino_data fs j.
Proof.
  intros fs i d j. destruct (Z.eqb j i) eqn:E.
  - apply Z.eqb_eq in E. subst j. apply Fs.fs_ino_data_set_eq.
  - apply Fs.fs_ino_data_set_neq. exact E.
Qed.

Lemma ino_data_create_eq : forall fs k, fs_ino_data (create_file_fs fs k) (create_file_ino fs) = [].
Proof.
  intros fs k. unfold create_file_fs, create_file_ino, Fs.fs_create_file. cbv zeta.
  rewrite Fs.fs_ino_data_set_name. unfold fs_ino_data, Fs.fs_inode, Fs.fs_put_inode.
  cbn [Fs.fs_inodes Fs.fs_with_inodes]. rewrite Fs.itab_find_put_eq. reflexivity.
Qed.

Lemma ino_data_create_other : forall fs k j, Z.eqb j (create_file_ino fs) = false ->
  fs_ino_data (create_file_fs fs k) j = fs_ino_data fs j.
Proof.
  intros fs k j H. unfold create_file_fs, create_file_ino, Fs.fs_create_file in *. cbv zeta.
  rewrite Fs.fs_ino_data_set_name. unfold fs_ino_data, Fs.fs_inode, Fs.fs_put_inode.
  cbn [Fs.fs_inodes Fs.fs_with_inodes]. rewrite Fs.itab_find_put_neq by exact H. reflexivity.
Qed.

Lemma ino_data_unlink_other : forall fs k i j, Z.eqb j i = false ->
  fs_ino_data (Fs.fs_unlink_file fs k i false) j = fs_ino_data fs j.
Proof.
  intros fs k i j H. unfold Fs.fs_unlink_file. cbv zeta.
  destruct (Nat.eqb (Fs.fs_ino_names (fs_remove fs k) i) 0); [| reflexivity].
  unfold fs_ino_data, Fs.fs_inode, Fs.fs_drop_inode. cbn [Fs.fs_inodes Fs.fs_with_inodes fs_remove Fs.fs_with_tree].
  rewrite Fs.itab_find_drop_neq by exact H. reflexivity.
Qed.

(** A write at the end of a file appends. *)
Lemma file_write_end : forall data off bs, word_to_nat off = length data -> file_write data off bs = data ++ bs.
Proof.
  intros data off bs H. destruct bs as [|b bs]; [rewrite app_nil_r; reflexivity|].
  (* gz-st (move297): c0dd863a's file_write pads through Fs.file_extend *)
  unfold file_write, file_extend. cbv beta iota zeta. rewrite H, Nat.sub_diag. cbn [repeat].
  rewrite app_nil_r, firstn_all, skipn_all2 by (cbn; lia).
  rewrite app_nil_r. reflexivity.
Qed.

Lemma word_to_nat_len : forall (data : list byte), Z.of_nat (length data) < 2 ^ 64 -> word_to_nat (len_word data) = length data.
Proof.
  intros data H. unfold word_to_nat, len_word. rewrite unsigned_lit by lia. apply Nat2Z.id.
Qed.

Lemma unsigned_add_len : forall (off : word) (bs : list byte), bv_unsigned off + Z.of_nat (length bs) < 2 ^ 64 ->
  bv_unsigned (off + len_word bs)%bv = bv_unsigned off + Z.of_nat (length bs).
Proof.
  intros off bs H. pose proof (bv_unsigned_in_range 64 off) as R. unfold bv_modulus in R.
  rewrite bv_add_unsigned. unfold len_word. rewrite unsigned_lit by lia.
  apply bv_wrap_small. unfold bv_modulus. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Transfer                                                                  *)
(* ------------------------------------------------------------------------- *)

(** A fd whose entry, and the bytes of the inode it reads, are unchanged keeps [rd_eof]. *)
Lemma rd_eof_transfer : forall s s' fd, gfd s' fd = gfd s fd ->
  (forall i off, gfd s fd = Some (FdFile i off) -> fs_ino_data (gs_fs s') i = fs_ino_data (gs_fs s) i) ->
  rd_eof s fd -> rd_eof s' fd.
Proof. intros s s' fd E F H i off E'. rewrite E in E'. rewrite (F i off E'). exact (H i off E'). Qed.

(** A write fd whose entry and inode bytes are unchanged keeps [wr_ok].           e3 (decision 2): [wr_ok] reads
    the entry and the inode only, so the old second premise (its inode only it still holds) is gone. *)
Lemma wr_ok_transfer : forall s s' fd, gfd s' fd = gfd s fd ->
  (forall i off, (gfd s fd = Some (FdFileW i off) \/ gfd s fd = Some (FdFileA i off)) ->
     fs_ino_data (gs_fs s') i = fs_ino_data (gs_fs s) i) ->
  wr_ok s fd -> wr_ok s' fd.
Proof.
  intros s s' fd E F H. unfold wr_ok, is_wfd, wr_roomb in *. rewrite E.
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate].
  destruct e as [ch|i off|i off|i off|i off|dp|sk|pi pw|rd wr|ur uw|si ss st|ctx|fam];
    try (intros D; discriminate D); intros _; specialize (H eq_refl).
  - rewrite (F i off (or_introl eq_refl)). exact H.
  - rewrite (F i off (or_intror eq_refl)). exact H.
Qed.

Lemma gfd_set_ghost : forall fds fs s fd, gfd (set_ghost fds fs s) fd = fd_lookup fds (wz fd).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The actions                                                               *)
(* ------------------------------------------------------------------------- *)

(** close: the entry goes; the rest is unchanged. *)
Lemma ghost_keep_close : forall k s, ghost_keep s (close_ghost k s).
Proof.
  intros k s. unfold close_ghost. split; intros fd H.
  - destruct (bv_eqb (wz k) (wz fd)) eqn:Ek.
    + intros p off E. rewrite gfd_set_ghost, fd_lookup_remove, Ek in E. discriminate.
    + eapply rd_eof_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_remove, Ek; reflexivity|].
      intros p off _. reflexivity.
  - destruct (bv_eqb (wz k) (wz fd)) eqn:Ek.
    + unfold wr_ok, is_wfd. rewrite gfd_set_ghost, fd_lookup_remove, Ek. discriminate.
    + eapply wr_ok_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_remove, Ek; reflexivity|].
      intros p off _. reflexivity.
Qed.

(** A ghost with the same fds and files. *)
Lemma ghost_keep_eq : forall s s', gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s -> ghost_keep s s'.
Proof. exact ghost_keep_same. Qed.

(** read at the end of an empty file: the entry is rewritten at the same offset. *)
Lemma ghost_keep_read : forall fd s, rd_emptyb s fd = true -> ghost_keep s (read_ghost fd s).
Proof.
  intros fd s G. unfold rd_emptyb in G. unfold read_ghost.
  change (fd_lookup (gs_fds s) (wz fd)) with (gfd s fd).
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|pi pw|rd wr|ur uw|si ss st|ctx|fam]; try discriminate.
  destruct (fs_ino_data (gs_fs s) p) as [|b d] eqn:Efs; try discriminate.
  split; intros fd' H.
  - destruct (bv_eqb (wz fd) (wz fd')) eqn:Ek.
    + intros q off' E. rewrite gfd_set_ghost, fd_lookup_insert, Ek in E. injection E as <- _. exact Efs.
    + eapply rd_eof_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|].
      intros q off' _. reflexivity.
  - destruct (bv_eqb (wz fd) (wz fd')) eqn:Ek.
    + unfold wr_ok, is_wfd. rewrite gfd_set_ghost, fd_lookup_insert, Ek. discriminate.
    + eapply wr_ok_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|].
      intros q off' Hq. reflexivity.
Qed.

(** write on a proper write fd with room: its file grows at the end, its offset follows; no other fd holds it
    (         e3: that is now the premise [wr_soleb], GzSt's write guard, no longer a conjunct of [wr_roomb]). *)
Lemma ghost_keep_write : forall fd bs s, wr_roomb s fd (Z.of_nat (length bs)) = true -> wr_soleb s fd = true ->
  ghost_keep s (write_ghost fd bs s).
Proof.
  intros fd bs s G Go. unfold write_ghost. change (fd_lookup (gs_fds s) (wz fd)) with (gfd s fd).
  unfold wr_roomb in G. unfold wr_soleb in Go.
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|pi pw|rd wr|ur uw|si ss st|ctx|fam]; try discriminate;
    set (data := fs_ino_data (gs_fs s) p) in *;
    apply andb_true_iff in G as [Goff Gn];
    apply Z.ltb_lt in Gn; [apply Z.eqb_eq in Goff| apply Z.leb_le in Goff].
  (* the fds other than [fd] read and write other files *)
  all: assert (Other : forall fd' q e', bv_eqb (wz fd) (wz fd') = false -> gfd s fd' = Some e' ->
                         names_e e' q = true -> Z.eqb q p = false);
       [ intros fd' q e' Ek E1 E2; destruct (Z.eqb q p) eqn:E; [| reflexivity];
         apply Z.eqb_eq in E; subst q;
         pose proof (only_fd_lookup _ _ _ _ _ Go E1 E2) as Hk; rewrite Hk, bv_eqb_refl64 in Ek; discriminate |].
  all: split; intros fd' H.
  (* rd_eof *)
  1, 3: destruct (bv_eqb (wz fd) (wz fd')) eqn:Ek;
    [ intros q off' E; rewrite gfd_set_ghost, fd_lookup_insert, Ek in E; discriminate
    | eapply rd_eof_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|];
      intros q off' E; cbn [set_ghost gs_fs]; rewrite ino_data_set;
      rewrite (Other fd' q _ Ek E ltac:(cbn [names_e]; apply Z.eqb_refl)); reflexivity ].
  (* wr_ok, the write fd itself or another *)
  all: destruct (bv_eqb (wz fd) (wz fd')) eqn:Ek.
  2, 4: eapply wr_ok_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|];
    intros q off' Hq; cbn [set_ghost gs_fs gs_fds];
    assert (Nq : Z.eqb q p = false)
      by (destruct Hq as [Hq|Hq]; exact (Other fd' q _ Ek Hq ltac:(cbn [names_e]; apply Z.eqb_refl)));
    rewrite ino_data_set, Nq; reflexivity.
  all: apply bv_eqb_eq in Ek; clear H.
  all: unfold wr_ok, is_wfd, wr_roomb, gfd; cbn [set_ghost gs_fs gs_fds]; rewrite <- Ek;
    rewrite fd_lookup_insert, bv_eqb_refl64; cbn beta iota; intros _;
    rewrite !ino_data_set, Z.eqb_refl; fold data; unfold WFILE_MAX in *.
  - rewrite file_write_end by (unfold word_to_nat; rewrite Goff; apply Nat2Z.id).
    rewrite length_app, unsigned_add_len by lia. rewrite Goff.
    apply andb_true_iff. split; [apply Z.eqb_eq; lia| apply Z.ltb_lt; lia].
  - rewrite file_write_end by (apply word_to_nat_len; lia). rewrite length_app.
    apply andb_true_iff. split.
    + apply Z.leb_le. unfold append_new_pos. destruct bs as [|b bs'].
      * cbn [length]. lia.
      * rewrite bv_add_unsigned. unfold len_word. rewrite !unsigned_lit by lia.
        rewrite bv_wrap_small by (unfold bv_modulus; lia). lia.
    + apply Z.ltb_lt. lia.
Qed.

(** lseek: the entry moves (same inode); a write fd stays proper by the guard. *)
Lemma ghost_keep_seek : forall fd off whence r e' s,
  seek_ghost s fd off whence = SkTo r e' ->
  (negb (is_wfd s fd) || wr_roomb (set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s) fd 0) = true ->
  ghost_keep s (set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s).
Proof.
  intros fd off whence r e' s Hs G. unfold seek_ghost in Hs.
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate].
  destruct (fe_file e) as [[p cur]|] eqn:Ef; [| discriminate].
  destruct (lseek_base _ _ _); [| discriminate]. destruct (lseek_dest _ _) as [r'|]; [| discriminate].
  injection Hs as <- <-.
  assert (Same : forall q, names_e (fe_at e r') q = names_e e q) by (intros q; destruct e; reflexivity).
  split; intros fd' H.
  - destruct (bv_eqb (wz fd) (wz fd')) eqn:Ek.
    + assert (Hg : gfd s fd' = gfd s fd) by (apply bv_eqb_eq in Ek; unfold gfd; rewrite Ek; reflexivity).
      intros q off' E. rewrite gfd_set_ghost, fd_lookup_insert, Ek in E. cbn [set_ghost gs_fs].
      unfold rd_eof in H. rewrite Hg in H.
      destruct e; cbn [fe_at] in E; try discriminate; injection E as <- _; eapply H; exact Ee.
    + eapply rd_eof_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|].
      intros q off' _. reflexivity.
  - destruct (bv_eqb (wz fd) (wz fd')) eqn:Ek.
    + apply bv_eqb_eq in Ek. clear H. apply orb_true_iff in G as [G|G].
      * apply negb_true_iff in G. unfold is_wfd in G. rewrite Ee in G.
        unfold wr_ok, is_wfd, gfd. cbn [set_ghost gs_fds]. rewrite <- Ek, fd_lookup_insert, bv_eqb_refl64.
        destruct e; cbn [fe_at]; try discriminate G; intros D; discriminate D.
      * unfold wr_ok, is_wfd, wr_roomb, gfd in G |- *. cbn [set_ghost gs_fs gs_fds] in G |- *.
        rewrite <- Ek. intros _. exact G.
    + eapply wr_ok_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|].
      intros q off' Hq. reflexivity.
Qed.

(** What a successful open binds and leaves ([GzSt.open_target]), case by case. *)
Ltac ot_split H :=
  unfold open_target in H;
  repeat match type of H with
  | context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E
  | context [match ?x with _ => _ end] => let E := fresh "E" in destruct x eqn:E
  end;
  try discriminate H; injection H; intros; subst.

Lemma ot_file : forall fs p fl i off fs', open_target fs p fl = Some (FdFile i off, fs') ->
  fs' = fs /\ off = Z_to_bv 64 0 /\ (open_word fl =? 0) = true.
Proof. intros fs p fl i off fs' H. ot_split H; repeat split; assumption. Qed.

Lemma ot_w : forall fs p fl i off fs', open_target fs p fl = Some (FdFileW i off, fs') ->
  off = Z_to_bv 64 0 /\ fs_ino_data fs' i = [].
Proof.
  intros fs p fl i off fs' H. ot_split H; (split; [reflexivity|]);
    first [apply ino_data_create_eq | apply Fs.fs_ino_data_set_eq].
Qed.

Lemma ot_a : forall fs p fl i off fs', open_target fs p fl = Some (FdFileA i off, fs') ->
  off = Z_to_bv 64 0 /\ open_appendb fl = true /\ (fs' = fs \/ fs_ino_data fs' i = []).
Proof.
  intros fs p fl i off fs' H. ot_split H; repeat split;
    first [left; reflexivity | right; apply ino_data_create_eq].
Qed.

Lemma ot_other : forall fs p fl e fs', open_target fs p fl = Some (e, fs') ->
  forall j, (forall i, entry_ino e = Some i -> Z.eqb j i = false) -> fs_ino_data fs' j = fs_ino_data fs j.
Proof.
  intros fs p fl e fs' H j Hj. ot_split H;
    first [ reflexivity
          | apply ino_data_create_other; apply Hj; reflexivity
          | apply Fs.fs_ino_data_set_neq; apply Hj; reflexivity ].
Qed.

(**          e3: the inode a successful open binds is left as it was (a read open, an append open of a file) or
    is empty (a create: a new inode, or the found file truncated, for every fd that holds it). *)
Lemma ot_ino : forall fs p fl e fs' i, open_target fs p fl = Some (e, fs') -> entry_ino e = Some i ->
  fs' = fs \/ fs_ino_data fs' i = [].
Proof.
  intros fs p fl e fs' i H Ei. ot_split H; cbn [entry_ino] in Ei; try discriminate Ei;
    first [left; reflexivity
          | right; injection Ei as <-; first [apply ino_data_create_eq | apply Fs.fs_ino_data_set_eq]].
Qed.

(** open: a fresh fd; a read open finds the file empty, a create leaves it proper.
             g5: the guard no longer keeps a held inode to [munr] ([GzSt.open_held]).           e3 (team-lead
    decision 2, route (b)): one inode may be held by several fds; the premise is now only that no WRITE fd holds
    the inode the open reaches ([open_wheldb s p fl = false], was [open_inheldb s p fl = false]: no fd at all).
    A read fd that holds it keeps [rd_eof]: a read or append open leaves the inode as it was, and a create
    empties it for every fd that holds it ([ot_ino]). *)
Lemma ghost_keep_open : forall p fl s,
  open_guard s p fl = false -> open_wheldb s p fl = false -> open_okb s p fl = true ->
  fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None ->
  ghost_keep s (open_ghost p fl (bv_unsigned (alloc_fd (gs_fds s))) s).
Proof.
  intros p fl s G G1 OK Free. unfold open_ghost. rewrite Z_to_bv_bv_unsigned.
  set (k := alloc_fd (gs_fds s)) in *.
  unfold open_okb in OK. destruct (open_target (gs_fs s) p fl) as [[e fs']|] eqn:T; [| discriminate].
  unfold open_entry, open_fs. rewrite T.
  pose proof (ot_other _ _ _ _ _ T) as Fo.
  unfold open_guard, open_held in G. rewrite T in G. unfold open_wheldb in G1. rewrite T in G1.
  apply orb_false_iff in G as [G G3]. apply orb_false_iff in G as [G G2].
  (* every write fd holds another inode than the one the open binds *)
  assert (OtherW : forall fd' e', gfd s fd' = Some e' -> forall q, wnames_e e' q = true ->
                     forall i, entry_ino e = Some i -> Z.eqb q i = false).
  { intros fd' e' E q Nq i Ei. destruct (Z.eqb q i) eqn:Eq; [| reflexivity]. apply Z.eqb_eq in Eq. subst q.
    rewrite Ei in G1. rewrite (wnames_of_lookup _ _ _ _ E Nq) in G1. discriminate. }
  split; intros fd' H.
  - destruct (bv_eqb k (wz fd')) eqn:Ek.
    + intros q off' E. rewrite gfd_set_ghost, fd_lookup_insert, Ek in E. injection E as E. cbn [set_ghost gs_fs].
      subst e. destruct (ot_file _ _ _ _ _ _ T) as (-> & _ & W0). rewrite W0 in G2. cbn in G2.
      destruct (fs_ino_data (gs_fs s) q); [reflexivity| discriminate].
    + intros q off' E. rewrite gfd_set_ghost, fd_lookup_insert, Ek in E. cbn [set_ghost gs_fs].
      pose proof (H q off' E) as Hq.
      destruct (entry_ino e) as [i|] eqn:Ei.
      * destruct (Z.eqb q i) eqn:Eq.
        -- apply Z.eqb_eq in Eq. subst q.
           destruct (ot_ino _ _ _ _ _ _ T Ei) as [Efs | D]; [rewrite Efs; exact Hq| exact D].
        -- rewrite Fo; [exact Hq|]. intros i' Ei'. try rewrite Ei in Ei'. injection Ei' as <-. exact Eq.
      * rewrite Fo; [exact Hq|]. intros i' Ei'. try rewrite Ei in Ei'. discriminate Ei'.
  - destruct (bv_eqb k (wz fd')) eqn:Ek.
    + apply bv_eqb_eq in Ek. clear H.
      unfold wr_ok, is_wfd, wr_roomb. rewrite gfd_set_ghost, <- Ek, fd_lookup_insert, bv_eqb_refl64.
      cbn [set_ghost gs_fs gs_fds].
      destruct e as [ch|i off|i off|i off|i off|dp|sk|pi pw|rd wr|ur uw|si ss st|ctx|fam]; intros W; try discriminate W.
      * destruct (ot_w _ _ _ _ _ _ T) as [-> D]. rewrite D. reflexivity.
      * destruct (ot_a _ _ _ _ _ _ T) as (-> & A & [-> | D]).
        -- rewrite A in G3. cbn in G3. apply Z.leb_gt in G3. unfold WFILE_MAX in *.
           apply andb_true_iff. split; [apply Z.leb_le; rewrite unsigned_lit by lia; lia| apply Z.ltb_lt; lia].
        -- rewrite D. reflexivity.
    + eapply wr_ok_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|].
      intros q off' Hq. cbn [set_ghost gs_fs gs_fds].
      apply Fo. intros i Ei.
      destruct Hq as [Hq|Hq]; exact (OtherW fd' _ Hq q ltac:(cbn [wnames_e]; apply Z.eqb_refl) i Ei).
Qed.

Lemma has_file_fd_lookup : forall fds k e, fd_lookup fds k = Some e -> fe_file e <> None -> has_file_fd fds = true.
Proof.
  induction fds as [|[k0 e0] r IH]; intros k e H1 H2; cbn [fd_lookup] in H1; [discriminate|].
  unfold has_file_fd. cbn [existsb snd]. apply orb_true_iff.
  destruct (bv_eqb k0 k).
  - injection H1 as <-. left. destruct (fe_file e0); [reflexivity| contradiction].
  - right. exact (IH _ _ H1 H2).
Qed.

(** A ghost with no file fd: any change of the file system keeps both predicates (no fd reads or writes a file). *)
Lemma ghost_keep_nofile : forall s fs', has_file_fd (gs_fds s) = false -> ghost_keep s (set_ghost (gs_fds s) fs' s).
Proof.
  intros s fs' G. split; intros fd _.
  - intros p off E. rewrite gfd_set_ghost in E. exfalso.
    rewrite (has_file_fd_lookup _ _ _ E ltac:(discriminate)) in G. discriminate.
  - unfold wr_ok, is_wfd. rewrite gfd_set_ghost.
    destruct (fd_lookup (gs_fds s) (wz fd)) as [e|] eqn:E; [| discriminate].
    destruct e; try discriminate; intros _; exfalso;
      rewrite (has_file_fd_lookup _ _ _ E ltac:(discriminate)) in G; discriminate.
Qed.

(** A new file system that keeps the bytes of every inode a fd holds keeps both predicates. *)
Lemma ghost_keep_fs : forall s fs',
  (forall i, ino_held (gs_fds s) i = true -> fs_ino_data fs' i = fs_ino_data (gs_fs s) i) ->
  ghost_keep s (set_ghost (gs_fds s) fs' s).
Proof.
  intros s fs' F. split; intros fd' H.
  - eapply (rd_eof_transfer s); [reflexivity| | exact H]. intros q off' E. cbn [set_ghost gs_fs].
    apply F. exact (names_of_lookup _ _ _ _ E ltac:(cbn [names_e]; apply Z.eqb_refl)).
  - eapply (wr_ok_transfer s); [reflexivity| | exact H]. intros q off' Hq. cbn [set_ghost gs_fs gs_fds].
    apply F.
    destruct Hq as [Hq|Hq]; exact (names_of_lookup _ _ _ _ Hq ltac:(cbn [names_e]; apply Z.eqb_refl)).
Qed.

(** unlink of a file's name when no fd holds the file: no fd's file changes. *)
Lemma ghost_keep_unlink : forall k i s, ino_held (gs_fds s) i = false ->
  ghost_keep s (set_ghost (gs_fds s) (Fs.fs_unlink_file (gs_fs s) k i false) s).
Proof.
  intros k i s G. apply ghost_keep_fs. intros j Hj. apply ino_data_unlink_other.
  destruct (Z.eqb j i) eqn:E; [| reflexivity]. apply Z.eqb_eq in E. subst j. rewrite Hj in G. discriminate.
Qed.

(** unlinkat under its guard (#2049: an unlink of a file no fd holds, or of a link; every rmdir is [munr]). *)
Lemma ghost_keep_unlinkat : forall p rmdir s, unlink_guard s p rmdir = false ->
  ghost_keep s (set_ghost (gs_fds s) (unlink_fs (gs_fs s) p rmdir) s).
Proof.
  intros p rmdir s G. unfold unlink_guard, unlink_fs in *.
  destruct rmdir; [discriminate G|]. cbn [orb] in G |- *. apply orb_false_iff in G as [_ G].
  destruct (gres_parent (gs_fs s) p) as [[r lk] ts].
  destruct r as [k0 [i0| |dk|b]|par nm|k0|k0| | |dir nm]; try discriminate G;
    try (apply ghost_keep_same; reflexivity).
  - apply ghost_keep_unlink. exact G.
  - apply ghost_keep_fs. intros j _. reflexivity.
Qed.
