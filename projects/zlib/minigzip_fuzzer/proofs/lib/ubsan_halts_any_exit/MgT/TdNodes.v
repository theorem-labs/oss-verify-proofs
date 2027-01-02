(** * MgT.TdNodes —         (minigzip S3's TD facts, 2026-11-03): the ghost's shape ([TdW.gwf]) under the model's
    fd-table and file-system updates, and the W file actions' [mspec]s the stdio TD facts need.

    - [gwf]: one entry per fd ([fd_insert] / [fd_remove] keep it), the file system's keys sorted ([Fs.fs_set] /
      [Fs.fs_remove] keep it, lps's own lemmas).  An fd holds an inode (State.entry_ino), so [MgS3U.nolive] (no live
      fd holds a file) makes [State.ino_held] false for every inode ([nolive_ino_held]).
    - the guards: an open of an absolute name whose walk lps models passes [GzSt.open_held] ([open_held_false]); an
      unlink of an absolute name whose parent walk lps models, with no fd holding a file, passes
      [GzSt.unlink_guard] ([unlink_guard_false]);
    - [g_unlinkatW_spec]: GzStW's unlinkat at a /tmp name past its guard ([GzM.MFile.g_unlinkat_spec]'s walk at the W
      guard): an errno and the ghost unchanged, or 0 and the file system [GzSt.unlink_fs] leaves;
    - [tdW_unlink]: S3's TD_unlink: the names after are some of the names before ([unlink_fs_sub]), every file
      still named keeps its bytes ([unlink_fs_keep]); the fd table and the program state kept. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpec RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS3U.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The fd table: one entry per fd                                            *)
(* ------------------------------------------------------------------------- *)

Lemma map_fst_filter_notin : forall (fds : list (word * FdEntry)) k,
  ~ In k (map fst (List.filter (fun p => negb (bv_eqb (fst p) k)) fds)).
Proof.
  intros fds k H. apply in_map_iff in H as ([k' e] & Ek & Hin). apply filter_In in Hin as [_ Hb].
  cbn [fst] in Ek, Hb. subst k'. rewrite (proj2 (Fs.bv_eqb_eq k k) eq_refl) in Hb. discriminate Hb.
Qed.

Lemma nodup_filter_fst : forall (fds : list (word * FdEntry)) (f : word * FdEntry -> bool),
  List.NoDup (map fst fds) -> List.NoDup (map fst (List.filter f fds)).
Proof.
  induction fds as [|[k e] r IH]; intros f H; cbn [List.filter]; [constructor|].
  cbn [map] in H. inversion H as [|? ? Hn Hr]; subst.
  destruct (f (k, e)); cbn [map fst]; [constructor| apply IH; exact Hr].
  - intros Hin. apply Hn. apply in_map_iff in Hin as (x & Ex & Hx). apply filter_In in Hx as [Hx _].
    apply in_map_iff. exists x. split; assumption.
  - apply IH. exact Hr.
Qed.

Lemma nodup_insert : forall fds k e, List.NoDup (map fst fds) -> List.NoDup (map fst (fd_insert fds k e)).
Proof.
  intros fds k e H. unfold fd_insert. cbn [map fst]. constructor; [apply map_fst_filter_notin|].
  apply nodup_filter_fst. exact H.
Qed.

Lemma nodup_remove : forall fds k, List.NoDup (map fst fds) -> List.NoDup (map fst (fd_remove fds k)).
Proof. intros fds k H. unfold fd_remove. apply nodup_filter_fst. exact H. Qed.

Lemma lookup_of_in_nodup : forall fds k e, List.NoDup (map fst fds) -> In (k, e) fds -> fd_lookup fds k = Some e.
Proof.
  induction fds as [|[k0 e0] r IH]; intros k e Hn Hin; [destruct Hin|].
  cbn [map fst] in Hn. inversion Hn as [|? ? Hk Hr]; subst. cbn [fd_lookup].
  destruct Hin as [E|Hin].
  - injection E as -> ->. rewrite (proj2 (Fs.bv_eqb_eq k k) eq_refl). reflexivity.
  - destruct (bv_eqb k0 k) eqn:Eb.
    + apply Fs.bv_eqb_eq in Eb. subst k0. exfalso. apply Hk. apply in_map_iff. exists (k, e).
      split; [reflexivity| exact Hin].
    + exact (IH k e Hr Hin).
Qed.

(** An insert keeps the channels bound; a removal of a fd at 3 or above too. *)
Lemma chan_insert : forall s k e fs, chan012 s -> chan012 (set_ghost (fd_insert (gs_fds s) k e) fs s).
Proof.
  intros s k e fs (H0 & H1 & H2). unfold chan012. cbn [gs_fds set_ghost]. rewrite !fd_lookup_insert.
  split; [|split]; [destruct (bv_eqb k (wz 0)) | destruct (bv_eqb k (wz 1)) | destruct (bv_eqb k (wz 2))];
    try congruence; assumption.
Qed.

Lemma fd_lookup_remove_ne : forall fds k k', bv_eqb k' k = false -> fd_lookup (fd_remove fds k) k' = fd_lookup fds k'.
Proof.
  induction fds as [|[k0 e0] r IH]; intros k k' H; [reflexivity|]. unfold fd_remove in *. cbn [List.filter fst].
  destruct (bv_eqb k0 k) eqn:E0; cbn [negb fd_lookup].
  - apply Fs.bv_eqb_eq in E0. subst k0. destruct (bv_eqb k k') eqn:E1.
    + apply Fs.bv_eqb_eq in E1. subst k'. rewrite (proj2 (Fs.bv_eqb_eq k k) eq_refl) in H. discriminate H.
    + exact (IH k k' H).
  - destruct (bv_eqb k0 k'); [reflexivity| exact (IH k k' H)].
Qed.

Lemma chan_remove : forall s fd fs, 3 <= fd < 2 ^ 32 -> chan012 s ->
  chan012 (set_ghost (fd_remove (gs_fds s) (wz fd)) fs s).
Proof.
  intros s fd fs Hfd (H0 & H1 & H2). unfold chan012. cbn [gs_fds set_ghost].
  assert (N : forall i, 0 <= i < 3 -> bv_eqb (wz i) (wz fd) = false).
  { intros i Hi. destruct (bv_eqb (wz i) (wz fd)) eqn:E; [|reflexivity]. apply Fs.bv_eqb_eq in E.
    apply (f_equal (@bv_unsigned 64)) in E. rewrite !unsigned_lit in E by lia. lia. }
  rewrite !fd_lookup_remove_ne by (apply N; lia). split; [exact H0| split; [exact H1| exact H2]].
Qed.

(** No live fd holds a file, so no fd holds any inode (the fd table has one entry per fd). *)
Lemma nolive_ino_held : forall s p i, gwf s -> nolive s p -> ino_held (gs_fds s) i = false.
Proof.
  intros s p i [Hn _] Hl. unfold ino_held.
  match goal with |- ?b = false => destruct b eqn:E end; [|reflexivity]. exfalso.
  apply existsb_exists in E as ([k e] & Hin & He). cbn [snd] in He.
  pose proof (Hl k e (lookup_of_in_nodup _ _ _ Hn Hin)) as H. apply fe_names_false in H.
  rewrite H in He. discriminate He.
Qed.

(** An open of an absolute name whose walk lps models passes the open guard. *)
Lemma open_held_false : forall s p fl, Fs.path_absolute p = true -> res_modeled (open_res (gs_fs s) p fl) ->
  open_held s p fl = false.
Proof.
  intros s p fl Ha Hm. unfold open_held, open_unmodeledb. rewrite Ha. cbn [negb orb].
  revert Hm. destruct (open_res (gs_fs s) p fl); intros Hm; cbn in Hm |- *; first [reflexivity| destruct Hm].
Qed.

(** An unlink of an absolute name whose parent walk lps models, with no live fd holding a file, passes the
    unlink guard. *)
Lemma unlink_guard_false : forall s p, gwf s -> Fs.path_absolute p = true ->
  ures_modeled (fst (fst (gres_parent (gs_fs s) p))) -> nolive s p -> unlink_guard s p false = false.
Proof.
  intros s p Hw Ha Hm Hl. unfold unlink_guard. rewrite Ha. cbn [orb negb].
  revert Hm. destruct (gres_parent (gs_fs s) p) as [[r lk] ts]. cbn [fst].
  destruct r as [k [i| |d|lb]|par nm|kn|pre| | |dp nm]; intros Hm; cbn in Hm; try destruct Hm; try reflexivity.
  exact (nolive_ino_held s p i Hw Hl).
Qed.

(* ------------------------------------------------------------------------- *)
(* The file system: keys sorted                                              *)
(* ------------------------------------------------------------------------- *)

Lemma path_ltb_irrefl : forall p, path_ltb p p = false.
Proof.
  induction p as [|a p IH]; [reflexivity|]. cbn [path_ltb]. unfold bv_ltu. rewrite Z.ltb_irrefl. cbn [orb].
  rewrite (proj2 (Fs.bv_eqb_eq a a) eq_refl). cbn [andb]. exact IH.
Qed.

Lemma path_ltb_neq : forall p q, path_ltb p q = true -> path_eqb p q = false.
Proof.
  intros p q H. destruct (path_eqb p q) eqn:E; [|reflexivity]. apply path_eqb_eq in E. subst q.
  rewrite path_ltb_irrefl in H. discriminate H.
Qed.

Lemma tree_lookup_lt_head_none : forall r a, Fs.tree_sorted r = true -> Fs.tree_lt_head a r = true ->
  Fs.tree_lookup r a = None.
Proof.
  induction r as [|[q d] r IH]; intros a Hs Hh; [reflexivity|]. cbn [Fs.tree_lt_head] in Hh. cbn [Fs.tree_lookup].
  rewrite (path_ltb_neq a q Hh). rewrite Fs.tree_sorted_cons, andb_true_iff in Hs. destruct Hs as [Hq Hr].
  apply IH; [exact Hr|]. destruct r as [|[q' d'] r']; [reflexivity|]. cbn in Hq |- *.
  exact (path_ltb_trans _ _ _ Hh Hq).
Qed.

Lemma tree_lookup_remove_same : forall t p, Fs.tree_sorted t = true -> Fs.tree_lookup (Fs.tree_remove t p) p = None.
Proof.
  induction t as [|[q d] r IH]; intros p Hs; [reflexivity|]. cbn [Fs.tree_remove].
  rewrite Fs.tree_sorted_cons, andb_true_iff in Hs. destruct Hs as [Hq Hr].
  destruct (path_eqb p q) eqn:E.
  - apply path_eqb_eq in E. subst q. exact (tree_lookup_lt_head_none r p Hr Hq).
  - cbn [Fs.tree_lookup]. rewrite E. exact (IH p Hr).
Qed.

Lemma fs_lookup_remove_same : forall fs p, fs_sorted fs = true -> fs_lookup (fs_remove fs p) p = None.
Proof. intros fs p Hs. exact (tree_lookup_remove_same (Fs.fs_tree fs) p Hs). Qed.

(** A removal leaves names that are some of the names before. *)
Lemma remove_sub : forall fs k q x, fs_sorted fs = true -> fs_lookup (fs_remove fs k) q = Some x ->
  fs_lookup fs q = Some x.
Proof.
  intros fs k q x Hs E. destruct (path_eqb q k) eqn:Eq.
  - apply path_eqb_eq in Eq. subst q. rewrite (fs_lookup_remove_same fs k Hs) in E. discriminate E.
  - rewrite (Fs.fs_lookup_remove_neq fs k q Eq) in E. exact E.
Qed.

(** A name of the inode [i] makes its name count positive. *)
Lemma names_pos : forall fs q i, fs_lookup fs q = Some (EFile i) -> Fs.fs_ino_names fs i <> 0%nat.
Proof.
  intros fs q i H. apply Fs.fs_lookup_in in H. unfold Fs.fs_ino_names. intros E.
  apply length_zero_iff_nil in E.
  assert (Hin : In (q, EFile i) (List.filter (fun ke => Fs.entry_names_ino i (snd ke)) (Fs.fs_tree fs))).
  { apply filter_In. split; [exact H| cbn; apply Z.eqb_refl]. }
  rewrite E in Hin. destruct Hin.
Qed.

(** What an unlink (not an rmdir) leaves: sorted keys; names that are some of the names before; every file still
    named keeps its bytes. *)
Lemma unlink_fs_sorted : forall fs p, fs_sorted fs = true -> fs_sorted (unlink_fs fs p false) = true.
Proof.
  intros fs p H. unfold unlink_fs. destruct (gres_parent fs p) as [[r lk] ts].
  destruct r as [k [i| |d|lb]|par nm|kn|pre| | |dp nm]; try exact H.
  - unfold Fs.fs_unlink_file. cbv zeta. destruct (Nat.eqb (Fs.fs_ino_names (fs_remove fs k) i) 0);
      exact (fs_remove_sorted fs k H).
  - exact (fs_remove_sorted fs k H).
Qed.

Lemma unlink_fs_sub : forall fs p q x, fs_sorted fs = true ->
  fs_lookup (unlink_fs fs p false) q = Some x -> fs_lookup fs q = Some x.
Proof.
  intros fs p q x Hs. unfold unlink_fs. destruct (gres_parent fs p) as [[r lk] ts].
  destruct r as [k [i| |d|lb]|par nm|kn|pre| | |dp nm]; try (intros E; exact E).
  - rewrite Fs.fs_lookup_unlink_file. apply remove_sub. exact Hs.
  - apply remove_sub. exact Hs.
Qed.

Lemma unlink_fs_keep : forall fs p q j,
  fs_lookup (unlink_fs fs p false) q = Some (EFile j) -> fs_ino_data (unlink_fs fs p false) j = fs_ino_data fs j.
Proof.
  intros fs p q j. unfold unlink_fs. destruct (gres_parent fs p) as [[r lk] ts].
  destruct r as [k [i| |d|lb]|par nm|kn|pre| | |dp nm]; try (intros; reflexivity).
  intros E. destruct (Z.eqb j i) eqn:Eji; [| exact (ino_data_unlink_other fs k i j Eji)].
  apply Z.eqb_eq in Eji. subst j. rewrite Fs.fs_lookup_unlink_file in E.
  unfold Fs.fs_unlink_file. cbv zeta.
  destruct (Nat.eqb (Fs.fs_ino_names (fs_remove fs k) i) 0) eqn:En; [| reflexivity].
  exfalso. apply Nat.eqb_eq in En. exact (names_pos _ _ _ E En).
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* unlinkat                                                                  *)
(* ------------------------------------------------------------------------- *)

(** unlinkat(AT_FDCWD, path, 0) at GzStW's guard on a /tmp name past it: an errno and the ghost unchanged, or 0
    and the file system [unlink_fs] leaves ([GzM.MFile.g_unlinkat_spec]'s proof at [g_unlinkatW]). *)
Lemma g_unlinkatW_spec : forall X path s0,
  RelSpecT.tmp_okp (bytes_of path) = true -> unlink_guard s0 (bytes_of path) false = false ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_unlinkatW path 0)
        (fun v s mo => own_g X s mo
           /\ ((v = 0 /\ s = set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) (bytes_of path) false) s0)
               \/ (v < 0 /\ s = s0))).
Proof.
  intros X path s0 Hn Hg. unfold g_unlinkatW, unlink_guardW.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta.
  replace (0 =? GzioHarness.AT_REMOVEDIR) with false by reflexivity. rewrite Hg.
  set (p := bytes_of path) in *. clearbody p.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  pose proof (tmp_okp_abs p Hn) as Hab.
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\
      ((v = 0 /\ OWN X (Gg (gs_fds s0) (unlink_fs (gs_fs s0) p false)) (gs_p s0) mo) \/ (v < 0 /\ own_g X s mo))).
  - apply mspec_sys. intros s mo [-> ->].
    assert (Hsafe : nsafe (NUnlinkat p false) mo2).
    { cbn [nsafe]. pose proof Hg as Hg'. unfold unlink_guard in Hg'.
      apply orb_false_iff in Hg' as [Hg' Hm]. apply orb_false_iff in Hg' as [Hr _].
      split; [exact Hr|]. split; [exact (tmp_okp_nonempty p Hn)|]. split; [exact (tmp_okp_len p Hn)|].
      rewrite (ures_of_abs mo2 p Hab), EFS.
      destruct (gres_parent (gs_fs s0) p) as [[r lk] ts].
      destruct r as [k [i| |d|lb]| | | | | |]; cbn in Hm |- *; try exact I; discriminate Hm. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst.
    destruct (unlink_node_ans s0 mo2 p false rsp mo' evs EF EFS Hab Hg Hst) as [(e & He & -> & ->) | (-> & E1 & E2 & E3)].
    + exists (- e). split; [exact (dec_rz_err zero_ok e He)|]. split; [reflexivity|]. right. split; [lia| exact Ho].
    + exists 0. split; [apply dec_rz_val; [lia| reflexivity]|]. split; [reflexivity|]. left. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact Hsafe| exact E3| |].
      * rewrite E1, EF. reflexivity.
      * rewrite E2, EFS. reflexivity.
  - intros v. apply mspec_pointwise. intros s mo [Es H].
    destruct H as [(-> & H) | (Hv & H)].
    + replace (0 =? 0) with true by reflexivity.
      eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) p false) s0).
      * apply mspec_upd'. intros s' mo' [-> ->]. rewrite Es. split; [| reflexivity].
        unfold own_g. cbn [gs_p gs_fds gs_fs set_ghost]. exact H.
      * intros u. apply mspec_ret. intros s' mo' [H' E']. split; [exact H'| left; split; [reflexivity| exact E']].
    + replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      apply mspec_ret. intros s' mo' [-> ->]. split; [exact H| right; split; [exact Hv| exact Es]].
Qed.

(** S3's TD_unlink: the names after are some of the names before, every file still named keeps its bytes; the fd
    table and the program state kept. *)
Lemma tdW_unlink : forall s0 path,
  RelSpecT.tmp_okp (bytes_of path) = true -> nolive s0 (bytes_of path) ->
  ures_modeled (fst (fst (gres_parent (gs_fs s0) (bytes_of path)))) ->
  tdW (fun s => s = s0) (g_unlinkatW path 0)
      (fun _ s => (forall q x, fs_lookup (gs_fs s) q = Some x -> fs_lookup (gs_fs s0) q = Some x)
                  /\ (forall q j, fs_lookup (gs_fs s) q = Some (EFile j) -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j)
                  /\ gs_fds s = gs_fds s0 /\ gs_p s = gs_p s0).
Proof.
  intros s0 path Hn Hl Hu X s mo [-> [Ho Hw]].
  pose proof (unlink_guard_false s0 _ Hw (tmp_okp_abs _ Hn) Hu Hl) as Hg.
  eapply etwf_mono; [exact (g_unlinkatW_spec X path s0 Hn Hg s0 mo (conj eq_refl Ho))|].
  intros [v s'] mo' H. cbn [fst snd] in H |- *. destruct H as (Ho' & [(_ & ->) | (_ & ->)]).
  - cbn [gs_fs gs_fds gs_p set_ghost]. destruct Hw as (Hw1 & Hw2 & Hw3).
    split; [split; [exact (fun q x => unlink_fs_sub _ _ q x Hw2)|]|].
    { split; [exact (fun q j => unlink_fs_keep _ _ q j)| split; reflexivity]. }
    split; [exact Ho'|]. split; [exact Hw1| split; [exact (unlink_fs_sorted _ _ Hw2)| exact Hw3]].
  - split; [split; [intros q x E; exact E| split; [intros; reflexivity| split; reflexivity]]| split; [exact Ho'| exact Hw]].
Qed.

End WithCeiling.
