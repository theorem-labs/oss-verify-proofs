(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import MState RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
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

Definition names_e (e : FdEntry) (p : path) : bool :=
  match e with FdFile q _ | FdFileW q _ | FdFileA q _ | FdFileRW q _ => path_eqb p q | _ => false end.

Lemma names_cons : forall k e r p, fd_names_path ((k, e) :: r) p = names_e e p || fd_names_path r p.
Proof. intros k e r p. destruct e; reflexivity. Qed.

Lemma names_In : forall fds p, fd_names_path fds p = true <-> exists x, In x fds /\ names_e (snd x) p = true.
Proof.
  induction fds as [|[k0 e0] r IH]; intros p.
  - cbn. split; [discriminate| intros (x & [] & _)].
  - rewrite names_cons, orb_true_iff, IH. cbn [In]. split.
    + intros [H|(x & Hx & H)]; [exists (k0, e0); split; [left; reflexivity| exact H]| exists x; split; [right; exact Hx| exact H]].
    + intros (x & [<-|Hx] & H); [left; exact H| right; exists x; split; [exact Hx| exact H]].
Qed.

Lemma names_remove : forall fds k p, fd_names_path (fd_remove fds k) p = true -> fd_names_path fds p = true.
Proof.
  intros fds k p H. apply names_In in H as (x & Hx & Hn). apply names_In. exists x. split; [| exact Hn].
  unfold fd_remove in Hx. apply filter_In in Hx as [Hx _]. exact Hx.
Qed.

Lemma names_of_lookup : forall fds k e p, fd_lookup fds k = Some e -> names_e e p = true ->
  fd_names_path fds p = true.
Proof.
  induction fds as [|[k0 e0] r IH]; intros k e p H1 H2; cbn [fd_lookup] in H1; [discriminate|].
  rewrite names_cons. apply orb_true_iff.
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

Lemma names_remove_remove : forall fds a b p, fd_names_path (fd_remove (fd_remove fds a) b) p = true ->
  fd_names_path (fd_remove fds b) p = true.
Proof.
  intros fds a b p H. apply names_In in H as (x & Hx & Hn). apply names_In. exists x. split; [| exact Hn].
  unfold fd_remove in *. apply filter_In in Hx as [Hx Hb]. apply filter_In in Hx as [Hx _].
  apply filter_In. split; [exact Hx| exact Hb].
Qed.

(** Only [fd] names [p]: any fd whose entry names [p] is [fd]. *)
Lemma only_fd_lookup : forall fds fd p k e, only_fd fds fd p = true -> fd_lookup fds k = Some e ->
  names_e e p = true -> k = wz fd.
Proof.
  intros fds fd p k e H1 H2 H3. unfold only_fd in H1. apply negb_true_iff in H1.
  destruct (bv_eqb (wz fd) k) eqn:E; [apply bv_eqb_eq in E; symmetry; exact E|].
  exfalso. assert (H4 : fd_lookup (fd_remove fds (wz fd)) k = Some e) by (rewrite fd_lookup_remove, E; exact H2).
  pose proof (names_of_lookup _ _ _ _ H4 H3). congruence.
Qed.

(** [fd]'s new entry naming [p] (which no other fd names) keeps another fd's [only_fd] for a name [q <> p]. *)
Lemma only_fd_insert_other : forall fds k e fd' q, bv_eqb k (wz fd') = false -> names_e e q = false ->
  only_fd fds fd' q = true -> only_fd (fd_insert fds k e) fd' q = true.
Proof.
  intros fds k e fd' q Hk He H. unfold only_fd in *. apply negb_true_iff in H. apply negb_true_iff.
  rewrite remove_insert_other by exact Hk. rewrite names_cons, He. cbn [orb].
  destruct (fd_names_path (fd_remove (fd_remove fds k) (wz fd')) q) eqn:E; [| reflexivity].
  rewrite (names_remove_remove _ _ _ _ E) in H. discriminate.
Qed.

Lemma only_fd_insert_same : forall fds fd e p, only_fd fds fd p = true -> only_fd (fd_insert fds (wz fd) e) fd p = true.
Proof. intros fds fd e p H. unfold only_fd in *. rewrite remove_insert_same. exact H. Qed.

Lemma only_fd_remove : forall fds k fd p, only_fd fds fd p = true -> only_fd (fd_remove fds k) fd p = true.
Proof.
  intros fds k fd p H. unfold only_fd in *. apply negb_true_iff in H. apply negb_true_iff.
  destruct (fd_names_path (fd_remove (fd_remove fds k) (wz fd)) p) eqn:E; [| reflexivity].
  rewrite (names_remove_remove _ _ _ _ E) in H. discriminate.
Qed.

(* ------------------------------------------------------------------------- *)
(* The file system                                                           *)
(* ------------------------------------------------------------------------- *)

Lemma path_eqb_sym : forall p q, path_eqb p q = path_eqb q p.
Proof.
  intros p q. destruct (path_eqb p q) eqn:E1, (path_eqb q p) eqn:E2; try reflexivity.
  - apply path_eqb_eq in E1. subst. rewrite path_eqb_refl in E2. discriminate.
  - apply path_eqb_eq in E2. subst. rewrite path_eqb_refl in E1. discriminate.
Qed.

Lemma fs_lookup_set : forall fs p d q, fs_lookup (fs_set fs p d) q = if path_eqb q p then Some d else fs_lookup fs q.
Proof.
  induction fs as [|[q0 d0] r IH]; intros p d q; cbn [fs_set fs_lookup]; [reflexivity|].
  destruct (path_ltb p q0) eqn:L.
  - cbn [fs_lookup]. reflexivity.
  - destruct (path_eqb p q0) eqn:Ep.
    + apply path_eqb_eq in Ep. subst q0. cbn [fs_lookup]. destruct (path_eqb q p); reflexivity.
    + cbn [fs_lookup]. rewrite IH. destruct (path_eqb q q0) eqn:Eq.
      * apply path_eqb_eq in Eq. subst q. rewrite path_eqb_sym, Ep. reflexivity.
      * reflexivity.
Qed.

Lemma fs_lookup_remove_other : forall fs p q, path_eqb q p = false -> fs_lookup (fs_remove fs p) q = fs_lookup fs q.
Proof.
  induction fs as [|[q0 d0] r IH]; intros p q H; cbn [fs_remove fs_lookup]; [reflexivity|].
  destruct (path_eqb p q0) eqn:Ep.
  - apply path_eqb_eq in Ep. subst q0. rewrite H. reflexivity.
  - cbn [fs_lookup]. destruct (path_eqb q q0); [reflexivity| exact (IH p q H)].
Qed.

Lemma fs_lookup_append_open : forall fs p q, fs_lookup (append_open_fs fs p) q =
  if path_eqb q p then Some (match fs_lookup fs p with Some d => d | None => [] end) else fs_lookup fs q.
Proof.
  intros fs p q. unfold append_open_fs. destruct (fs_lookup fs p) as [d|] eqn:E.
  - destruct (path_eqb q p) eqn:Eq; [apply path_eqb_eq in Eq; subst q; exact E| reflexivity].
  - rewrite fs_lookup_set. reflexivity.
Qed.

(** A write at the end of a file appends. *)
Lemma file_write_end : forall data off bs, word_to_nat off = length data -> file_write data off bs = data ++ bs.
Proof.
  intros data off bs H. destruct bs as [|b bs]; [rewrite app_nil_r; reflexivity|].
  (* file_write pads through Fs.file_extend *)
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

(** A fd whose entry, and the file it reads, are unchanged keeps [rd_eof]. *)
Lemma rd_eof_transfer : forall s s' fd, gfd s' fd = gfd s fd ->
  (forall p off, gfd s fd = Some (FdFile p off) -> fs_lookup (gs_fs s') p = fs_lookup (gs_fs s) p) ->
  rd_eof s fd -> rd_eof s' fd.
Proof. intros s s' fd E F H p off E'. rewrite E in E'. rewrite (F p off E'). exact (H p off E'). Qed.

(** A write fd whose entry and file are unchanged, and whose file only it still names, keeps [wr_ok]. *)
Lemma wr_ok_transfer : forall s s' fd, gfd s' fd = gfd s fd ->
  (forall p off, (gfd s fd = Some (FdFileW p off) \/ gfd s fd = Some (FdFileA p off)) ->
     fs_lookup (gs_fs s') p = fs_lookup (gs_fs s) p /\ (only_fd (gs_fds s) fd p = true -> only_fd (gs_fds s') fd p = true)) ->
  wr_ok s fd -> wr_ok s' fd.
Proof.
  intros s s' fd E F H. unfold wr_ok, is_wfd, wr_roomb in *. rewrite E.
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate]. destruct e as [ch|p off|p off|p off|p off| |sk|pi pw|rd wr| |si ss st|ctx|fam|ai af];
    try (intros D; discriminate D); intros _; specialize (H eq_refl).
  - destruct (F p off (or_introl eq_refl)) as [Fs Fo]. rewrite Fs. destruct (fs_lookup (gs_fs s) p); [| discriminate].
    apply andb_true_iff in H as [H Ho]. apply andb_true_iff. split; [exact H| apply Fo; exact Ho].
  - destruct (F p off (or_intror eq_refl)) as [Fs Fo]. rewrite Fs. destruct (fs_lookup (gs_fs s) p); [| discriminate].
    apply andb_true_iff in H as [H Ho]. apply andb_true_iff. split; [exact H| apply Fo; exact Ho].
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
      intros p off _. split; [reflexivity| apply only_fd_remove].
Qed.

(** A ghost with the same fds and files. *)
Lemma ghost_keep_eq : forall s s', gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s -> ghost_keep s s'.
Proof. exact ghost_keep_same. Qed.

(** read at the end of an empty file: the entry is rewritten at the same offset. *)
Lemma ghost_keep_read : forall fd s, rd_emptyb s fd = true -> ghost_keep s (read_ghost fd s).
Proof.
  intros fd s G. unfold rd_emptyb in G. unfold read_ghost.
  change (fd_lookup (gs_fds s) (wz fd)) with (gfd s fd).
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate]. destruct e as [ch|p off|p off|p off|p off| |sk|pi pw|rd wr| |si ss st|ctx|fam|ai af];
    try discriminate.
  destruct (fs_lookup (gs_fs s) p) as [[|b d]|] eqn:Efs; try discriminate.
  split; intros fd' H.
  - destruct (bv_eqb (wz fd) (wz fd')) eqn:Ek.
    + intros q off' E. rewrite gfd_set_ghost, fd_lookup_insert, Ek in E. injection E as <- _. exact Efs.
    + eapply rd_eof_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|].
      intros q off' _. reflexivity.
  - destruct (bv_eqb (wz fd) (wz fd')) eqn:Ek.
    + unfold wr_ok, is_wfd. rewrite gfd_set_ghost, fd_lookup_insert, Ek. discriminate.
    + eapply wr_ok_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|].
      intros q off' Hq. split; [reflexivity|]. cbn [set_ghost gs_fds].
      intros Ho. unfold only_fd in *. apply negb_true_iff in Ho. apply negb_true_iff.
      rewrite remove_insert_other by exact Ek. rewrite names_cons. cbn [names_e].
      (* the reinserted entry names p, as the old one did *)
      assert (Np : path_eqb q p = false).
      { destruct (path_eqb q p) eqn:E; [| reflexivity]. apply path_eqb_eq in E. subst q.
        assert (Hk : wz fd = wz fd').
        { unfold gfd in Hq. destruct Hq as [Hq|Hq];
            (apply (only_fd_lookup (gs_fds s) fd' p (wz fd) (FdFile p off));
             [unfold only_fd; rewrite Ho; reflexivity| exact Ee| cbn [names_e]; apply path_eqb_refl]). }
        rewrite Hk, bv_eqb_refl64 in Ek. discriminate. }
      rewrite Np. cbn [orb].
      destruct (fd_names_path (fd_remove (fd_remove (gs_fds s) (wz fd)) (wz fd')) q) eqn:E; [| reflexivity].
      rewrite (names_remove_remove _ _ _ _ E) in Ho. discriminate.
Qed.

(** write on a proper write fd with room: its file grows at the end, its offset follows; no other fd names it. *)
Lemma ghost_keep_write : forall fd bs s, wr_roomb s fd (Z.of_nat (length bs)) = true -> ghost_keep s (write_ghost fd bs s).
Proof.
  intros fd bs s G. unfold write_ghost. change (fd_lookup (gs_fds s) (wz fd)) with (gfd s fd).
  unfold wr_roomb in G.
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate].
  destruct e as [ch|p off|p off|p off|p off| |sk|pi pw|rd wr| |si ss st|ctx|fam|ai af]; try discriminate;
    (destruct (fs_lookup (gs_fs s) p) as [data|] eqn:Efs; [| discriminate]);
    apply andb_true_iff in G as [G Go]; apply andb_true_iff in G as [Goff Gn];
    apply Z.ltb_lt in Gn; [apply Z.eqb_eq in Goff| apply Z.leb_le in Goff].
  (* the fds other than [fd] read and write other files *)
  all: assert (Other : forall fd' q e', bv_eqb (wz fd) (wz fd') = false -> gfd s fd' = Some e' ->
                         names_e e' q = true -> path_eqb q p = false);
       [ intros fd' q e' Ek E1 E2; destruct (path_eqb q p) eqn:E; [| reflexivity];
         apply path_eqb_eq in E; subst q;
         pose proof (only_fd_lookup _ _ _ _ _ Go E1 E2) as Hk; rewrite Hk, bv_eqb_refl64 in Ek; discriminate |].
  all: split; intros fd' H.
  (* rd_eof *)
  1, 3: destruct (bv_eqb (wz fd) (wz fd')) eqn:Ek;
    [ intros q off' E; rewrite gfd_set_ghost, fd_lookup_insert, Ek in E; discriminate
    | eapply rd_eof_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|];
      intros q off' E; cbn [set_ghost gs_fs]; rewrite fs_lookup_set;
      rewrite (Other fd' q _ Ek E ltac:(cbn [names_e]; apply path_eqb_refl)); reflexivity ].
  (* wr_ok, the write fd itself or another *)
  all: destruct (bv_eqb (wz fd) (wz fd')) eqn:Ek.
  2, 4: eapply wr_ok_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|];
    intros q off' Hq; cbn [set_ghost gs_fs gs_fds];
    assert (Nq : path_eqb q p = false)
      by (destruct Hq as [Hq|Hq]; exact (Other fd' q _ Ek Hq ltac:(cbn [names_e]; apply path_eqb_refl)));
    rewrite fs_lookup_set, Nq; split; [reflexivity|];
    apply only_fd_insert_other; [exact Ek| cbn [names_e]; exact Nq].
  all: apply bv_eqb_eq in Ek; clear H; unfold only_fd in Go.
  all: unfold wr_ok, is_wfd, wr_roomb, gfd, only_fd; cbn [set_ghost gs_fs gs_fds]; rewrite <- Ek;
    rewrite fd_lookup_insert, bv_eqb_refl64, remove_insert_same; cbn beta iota; intros _;
    rewrite fs_lookup_set, path_eqb_refl; cbn beta iota; rewrite Go, andb_true_r; unfold WFILE_MAX in *.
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

(** lseek: the entry moves (same file); a write fd stays proper by the guard. *)
Lemma ghost_keep_seek : forall fd off whence r e' s,
  seek_ghost s fd off whence = SkTo r e' ->
  (negb (is_wfd s fd) || wr_roomb (set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s) fd 0) = true ->
  ghost_keep s (set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s).
Proof.
  intros fd off whence r e' s Hs G. unfold seek_ghost in Hs.
  destruct (gfd s fd) as [e|] eqn:Ee; [| discriminate].
  destruct (fe_file e) as [[p cur]|] eqn:Ef; [| discriminate].
  destruct (fs_lookup (gs_fs s) p) as [data|]; [| discriminate].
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
      * unfold wr_ok, is_wfd, wr_roomb, gfd, only_fd in G |- *. cbn [set_ghost gs_fs gs_fds] in G |- *.
        rewrite <- Ek. intros _. exact G.
    + eapply wr_ok_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|].
      intros q off' Hq. split; [reflexivity|]. cbn [set_ghost gs_fds]. intros Ho. unfold only_fd in *.
      apply negb_true_iff in Ho. apply negb_true_iff.
      rewrite remove_insert_other by exact Ek. rewrite names_cons, Same.
      destruct (names_e e q) eqn:Nq.
      * exfalso. assert (Hk : wz fd = wz fd').
        { apply (only_fd_lookup (gs_fds s) fd' q (wz fd) e); [unfold only_fd; rewrite Ho; reflexivity| exact Ee| exact Nq]. }
        rewrite Hk, bv_eqb_refl64 in Ek. discriminate.
      * cbn [orb]. destruct (fd_names_path (fd_remove (fd_remove (gs_fds s) (wz fd)) (wz fd')) q) eqn:E; [| reflexivity].
        rewrite (names_remove_remove _ _ _ _ E) in Ho. discriminate.
Qed.

(** open: a fresh fd on a name no fd named; a read open finds the file empty, a create leaves it proper. *)
Lemma ghost_keep_open : forall p fl s,
  open_guard s p fl = false -> open_okb s p fl = true ->
  fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None ->
  ghost_keep s (open_ghost p fl (bv_unsigned (alloc_fd (gs_fds s))) s).
Proof.
  intros p fl s G OK Free. unfold open_ghost. rewrite Z_to_bv_bv_unsigned.
  set (k := alloc_fd (gs_fds s)) in *.
  unfold open_guard in G. apply orb_false_iff in G as [G G3]. apply orb_false_iff in G as [G1 G2].
  (* every fd but the new one names another file *)
  assert (Other : forall fd' e', gfd s fd' = Some e' -> forall q, names_e e' q = true -> path_eqb q p = false).
  { intros fd' e' E q Nq. destruct (path_eqb q p) eqn:Eq; [| reflexivity]. apply path_eqb_eq in Eq. subst q.
    rewrite (names_of_lookup _ _ _ _ E Nq) in G1. discriminate. }
  assert (Fs_other : forall q, path_eqb q p = false -> fs_lookup (open_fs (gs_fs s) p fl) q = fs_lookup (gs_fs s) q).
  { intros q Nq. unfold open_fs. destruct (open_word fl =? 0); [reflexivity|].
    destruct (open_appendb fl); [rewrite fs_lookup_append_open, Nq; reflexivity| rewrite fs_lookup_set, Nq; reflexivity]. }
  assert (Fresh : forall fd', bv_eqb k (wz fd') = true -> gfd s fd' = None).
  { intros fd' Ek. apply bv_eqb_eq in Ek. unfold gfd. rewrite <- Ek. exact Free. }
  split; intros fd' H.
  - destruct (bv_eqb k (wz fd')) eqn:Ek.
    + intros q off' E. rewrite gfd_set_ghost, fd_lookup_insert, Ek in E. cbn [set_ghost gs_fs].
      unfold open_entry in E. unfold open_fs.
      destruct (open_word fl =? 0) eqn:W0.
      * injection E as <- _. unfold open_okb in OK. rewrite W0 in OK.
        destruct (fs_lookup (gs_fs s) p) as [[|b d]|]; [reflexivity| | discriminate].
        rewrite ?W0 in G2. cbn [andb] in G2. discriminate.
      * destruct (open_appendb fl); discriminate.
    + eapply rd_eof_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|].
      intros q off' E. cbn [set_ghost gs_fs]. apply Fs_other. exact (Other fd' _ E q ltac:(cbn [names_e]; apply path_eqb_refl)).
  - destruct (bv_eqb k (wz fd')) eqn:Ek.
    + apply bv_eqb_eq in Ek. clear H.
      assert (Only : forall X, only_fd (fd_insert (gs_fds s) k X) fd' p = true).
      { intros X. unfold only_fd. rewrite <- Ek, remove_insert_same. apply negb_true_iff.
        destruct (fd_names_path (fd_remove (gs_fds s) k) p) eqn:E; [| reflexivity].
        rewrite (names_remove _ _ _ E) in G1. discriminate. }
      unfold wr_ok, is_wfd, wr_roomb. rewrite gfd_set_ghost, <- Ek, fd_lookup_insert, bv_eqb_refl64.
      cbn [set_ghost gs_fs gs_fds].
      unfold open_entry, open_fs.
      destruct (open_word fl =? 0) eqn:W0; cbn beta iota; [intros D; discriminate D|].
      destruct (open_appendb fl) eqn:A; cbn beta iota; intros _; rewrite Only.
      * rewrite fs_lookup_append_open, path_eqb_refl. cbn beta iota. rewrite andb_true_r.
        rewrite ?A in G3. cbn [andb] in G3.
        destruct (fs_lookup (gs_fs s) p) as [d|]; cbn beta iota.
        -- apply Z.leb_gt in G3. apply andb_true_iff. split; [apply Z.leb_le; rewrite unsigned_lit by lia; lia| apply Z.ltb_lt; lia].
        -- reflexivity.
      * rewrite fs_lookup_set, path_eqb_refl. cbn beta iota. rewrite andb_true_r. reflexivity.
    + eapply wr_ok_transfer; [| | exact H]; [rewrite gfd_set_ghost, fd_lookup_insert, Ek; reflexivity|].
      intros q off' Hq. cbn [set_ghost gs_fs gs_fds].
      assert (Nq : path_eqb q p = false)
        by (destruct Hq as [Hq|Hq]; exact (Other fd' _ Hq q ltac:(cbn [names_e]; apply path_eqb_refl))).
      split; [exact (Fs_other q Nq)|].
      apply only_fd_insert_other; [exact Ek|].
      unfold open_entry. destruct (open_word fl =? 0); [| destruct (open_appendb fl)]; cbn [names_e]; exact Nq.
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

(** unlink of a name no fd names: no fd's file changes. *)
Lemma ghost_keep_unlink : forall p s, fd_names_path (gs_fds s) p = false ->
  ghost_keep s (set_ghost (gs_fds s) (fs_remove (gs_fs s) p) s).
Proof.
  intros p s G.
  assert (Other : forall fd' e', gfd s fd' = Some e' -> forall q, names_e e' q = true -> path_eqb q p = false).
  { intros fd' e' E q Nq. destruct (path_eqb q p) eqn:Eq; [| reflexivity]. apply path_eqb_eq in Eq. subst q.
    rewrite (names_of_lookup _ _ _ _ E Nq) in G. discriminate. }
  split; intros fd' H.
  - eapply (rd_eof_transfer s); [reflexivity| | exact H]. intros q off' E. cbn [set_ghost gs_fs].
    apply fs_lookup_remove_other. exact (Other fd' _ E q ltac:(cbn [names_e]; apply path_eqb_refl)).
  - eapply (wr_ok_transfer s); [reflexivity| | exact H]. intros q off' Hq. cbn [set_ghost gs_fs gs_fds].
    split; [| exact (fun Ho => Ho)]. apply fs_lookup_remove_other.
    destruct Hq as [Hq|Hq]; exact (Other fd' _ Hq q ltac:(cbn [names_e]; apply path_eqb_refl)).
Qed.

(** unlinkat under its guard (an unlink of a name no fd names, an rmdir with no file open). *)
Lemma ghost_keep_unlinkat : forall p rmdir s, unlink_guard s p rmdir = false ->
  ghost_keep s (set_ghost (gs_fds s) (unlink_fs (gs_fs s) p rmdir) s).
Proof.
  intros p rmdir s G. unfold unlink_guard, unlink_fs in *. apply orb_false_iff in G as [_ G]. destruct rmdir.
  - apply ghost_keep_nofile. exact G.
  - apply ghost_keep_unlink. exact G.
Qed.
