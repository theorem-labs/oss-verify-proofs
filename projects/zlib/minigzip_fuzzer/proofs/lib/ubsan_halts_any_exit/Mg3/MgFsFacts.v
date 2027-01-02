(** * Mg3.MgFsFacts — what lps #2049's one walk keeps, for minigzip's session (       m30, 2026-11-24, NEW)

    On #2049 an fd holds an INODE, and every open finds its file by one walk of the name ([Fs.walk_runs]).  The
    session (Mg3.MgS3U, MgS3C, MgS3T) opens IN_NAME and OUT_NAME several times; these are the facts about
    [GzSt.open_target] (what an open binds, and the file system it leaves) that tie one open to the next:
    - [ot_rd_eq]: a read open (word 0) binds by the resolution alone and keeps the file system;
    - [gres_ext]: images whose names agree resolve alike ([Fs.walk_from_ext]: the walk reads names only);
    - [ot_wr_other]: a write open that binds the inode [i] keeps the bytes of every other inode;
    - [ot_wr_rd]: after a write open binds the inode [i], a read open of the same name binds [i]: the two opens
      follow the last link and ask for no folder, so a walk that finds in the create mode finds the same in the
      read mode ([walk_runs_create_full]), and a create is seen by the next walk ([Fs.walk_runs_create_set]);
    - [ot_rd_sub]: a read open that binds something on an image whose names are some of another image's names
      binds the same on the other ([walk_runs_sub]: a walk that finds reads only names that are there);
    - [ot_rd_file_lookup]: a read open that binds a file found it under some key.
    The model lemmas these rest on are lps's own; the walk facts here are proved by induction on [Fs.walk_runs].
    No Axiom, no Admitted. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
Import ListNotations.
Open Scope Z_scope.

(** ** Walks *)

(** A walk in the create mode that finds is a walk in the read mode: the read mode meets every premise the create
    mode meets ([mode_create] only adds the [we_create_slash] end, which finds nothing). *)
Lemma walk_runs_create_full : forall fs fb s w,
  walk_runs fs (WalkCreate fb) s w -> (exists k e, wr_res w = RFound k e) ->
  walk_runs fs (WalkFull fb false) s w.
Proof.
  intros fs fb s w H. induction H as [s w He | s s' w Hst _ IH]; intros Hf.
  - apply runs_end. destruct Hf as (k0 & e0 & Hw).
    destruct He; cbn [wr_res] in Hw; try discriminate Hw.
    + apply we_found; [assumption| reflexivity| assumption].
    + destruct (comps_done r); discriminate Hw.
  - apply (runs_step _ _ s s' w); [| exact (IH Hf)].
    destruct Hst; [eapply ws_skip | eapply ws_dot | eapply ws_dotdot | eapply ws_child | eapply ws_link];
      first [eassumption | reflexivity].
Qed.

(** A walk that finds on an image [fs'] whose names are some of [fs]'s runs alike on [fs]: every step and the end
    it finds at read names that are there. *)
Lemma walk_runs_sub : forall fs fs' md s w,
  (forall q x, fs_lookup fs' q = Some x -> fs_lookup fs q = Some x) ->
  walk_runs fs' md s w -> (exists k e, wr_res w = RFound k e) -> walk_runs fs md s w.
Proof.
  intros fs fs' md s w Hs H. induction H as [s w He | s s' w Hst _ IH]; intros Hf.
  - apply runs_end. destruct Hf as (k0 & e0 & Hw).
    destruct He; cbn [wr_res] in Hw; try discriminate Hw.
    + apply we_found; [apply Hs; assumption| assumption| assumption].
    + destruct (comps_done r); discriminate Hw.
  - apply (runs_step _ _ s s' w); [| exact (IH Hf)].
    destruct Hst; [eapply ws_skip | eapply ws_dot | eapply ws_dotdot | eapply ws_child | eapply ws_link];
      first [apply Hs; eassumption | eassumption].
Qed.

(** What a walk finds is under the key it ends on. *)
Lemma walk_runs_found_lookup : forall fs md s w k e,
  walk_runs fs md s w -> wr_res w = RFound k e -> fs_lookup fs k = Some e.
Proof.
  intros fs md s w k e H. induction H as [s w He | s s' w _ _ IH]; [| exact IH].
  intros Hw. destruct He; cbn [wr_res] in Hw; try discriminate Hw.
  - injection Hw as E1 E2. subst. assumption.
  - destruct (comps_done r); discriminate Hw.
Qed.

(** ** Resolutions at the root ([GzSt.gres]) *)

Lemma gres_runs : forall md fs p,
  walk_runs fs md (walk_init md link_max (resolve_start root p) p) (resolve_res md fs root p).
Proof. intros md fs p. apply (proj1 (resolve_spec md fs root p _)). reflexivity. Qed.

Lemma gres_of_runs : forall md fs p w,
  walk_runs fs md (walk_init md link_max (resolve_start root p) p) w -> gres md fs p = wr_res w.
Proof. intros md fs p w H. unfold gres. rewrite (proj2 (resolve_spec md fs root p w) H). reflexivity. Qed.

Lemma gres_ext : forall md fs fs' p, (forall q, fs_lookup fs' q = fs_lookup fs q) -> gres md fs' p = gres md fs p.
Proof. intros md fs fs' p H. unfold gres, resolve_res. rewrite (walk_from_ext fs fs' md _ _ _ H). reflexivity. Qed.

(** The create walk finds what the read walk finds. *)
Lemma create_found_read : forall fs p k e,
  gres (WalkCreate true) fs p = RFound k e -> gres (WalkFull true false) fs p = RFound k e.
Proof.
  intros fs p k e H. pose proof (gres_runs (WalkCreate true) fs p) as R. unfold gres in H.
  pose proof (walk_runs_create_full fs true _ _ R (ex_intro _ k (ex_intro _ e H))) as R'.
  rewrite (gres_of_runs (WalkFull true false) fs p _ R'). exact H.
Qed.

(** A create at the key the create walk misses is found by the next read walk. *)
Lemma create_then_read : forall fs p par nm ci,
  gres (WalkCreate true) fs p = RMissing par nm ->
  gres (WalkFull true false) (fs_set fs (child_key par nm) (EFile ci)) p = RFound (child_key par nm) (EFile ci).
Proof.
  intros fs p par nm ci H. pose proof (gres_runs (WalkCreate true) fs p) as R. unfold gres in H.
  pose proof (walk_runs_create_set fs true _ _ R eq_refl par nm (EFile ci) H eq_refl) as R2.
  pose proof (walk_runs_create_full _ true _ _ R2 (ex_intro _ _ (ex_intro _ _ eq_refl))) as R3.
  rewrite (gres_of_runs _ _ p _ R3). reflexivity.
Qed.

(** ** Opens *)

(** The read open's word is 0; its walk is the full one, following the last link, asking for no folder. *)
Lemma md0 : oword_md (open_word 0) = WalkFull true false.
Proof. vm_compute. reflexivity. Qed.

(** The entry a read open binds for each resolution ([open_target]'s word-0 arm). *)
Definition rd_bind (r : Resolved) : option FdEntry :=
  match r with
  | RFound k EDir => Some (FdDir k)
  | RFound _ (EFile i) => Some (FdFile i (Z_to_bv 64 0))
  | RFound _ (EDev DevNull) => Some (FdDevNull true false)
  | RFound _ (EDev DevUrandom) => Some (FdUrandom true false)
  | _ => None
  end.

Lemma ot_rd_eq : forall fs p,
  open_target fs p 0 = match rd_bind (open_res fs p 0) with Some e => Some (e, fs) | None => None end.
Proof.
  intros fs p. unfold open_target. replace (open_word 0 =? 0) with true by reflexivity.
  destruct (open_res fs p 0) as [k [i| |[|]|b]|par nm|k|k| | |dp nm]; reflexivity.
Qed.

(** Images whose names agree: a read open binds alike, each keeping its own file system. *)
Lemma ot_rd_ext : forall fs fs' p e,
  (forall q, fs_lookup fs' q = fs_lookup fs q) ->
  open_target fs p 0 = Some (e, fs) -> open_target fs' p 0 = Some (e, fs').
Proof.
  intros fs fs' p e H T. rewrite ot_rd_eq in T |- *. unfold open_res in *. rewrite (gres_ext _ fs fs' p H).
  destruct (rd_bind (gres (oword_md (open_word 0)) fs p)) as [e0|]; [congruence| discriminate T].
Qed.

Lemma ot_rd_ext_none : forall fs fs' p,
  (forall q, fs_lookup fs' q = fs_lookup fs q) -> open_target fs p 0 = None -> open_target fs' p 0 = None.
Proof.
  intros fs fs' p H T. rewrite ot_rd_eq in T |- *. unfold open_res in *. rewrite (gres_ext _ fs fs' p H).
  destruct (rd_bind (gres (oword_md (open_word 0)) fs p)) as [e0|]; [discriminate T| reflexivity].
Qed.

(** A write open (a word that creates, neither appending nor exclusive) that binds the inode [i] keeps the bytes of
    every other inode. *)
Lemma ot_wr_other : forall fs p fl i off fs',
  (open_word fl =? 0) = false -> open_appendb fl = false -> open_exclb fl = false ->
  open_target fs p fl = Some (FdFileW i off, fs') -> forall j, j <> i -> fs_ino_data fs' j = fs_ino_data fs j.
Proof.
  intros fs p fl i off fs' Hw Ha He H j Hj. unfold open_target in H. rewrite Hw, Ha, He in H.
  destruct (open_res fs p fl) as [k [i0| |[|]|b]|par nm|k|k| | |dp nm]; cbv iota beta in H; try discriminate H.
  - injection H as E1 _ E3. subst i fs'. apply fs_ino_data_set_neq. apply Z.eqb_neq. exact Hj.
  - injection H as E1 _ E3. subst i fs'. apply ino_data_create_other. apply Z.eqb_neq. exact Hj.
Qed.

(** After a write open that walks in the create mode and binds the inode [i], a read open of the same name binds
    [i] at offset 0 and keeps the file system it left. *)
Lemma ot_wr_rd : forall fs p fl i off fs',
  (open_word fl =? 0) = false -> open_appendb fl = false -> open_exclb fl = false ->
  oword_md (open_word fl) = WalkCreate true ->
  open_target fs p fl = Some (FdFileW i off, fs') -> open_target fs' p 0 = Some (FdFile i (Z_to_bv 64 0), fs').
Proof.
  intros fs p fl i off fs' Hw Ha He Hm H. rewrite ot_rd_eq. unfold open_res. rewrite md0.
  unfold open_target in H. rewrite Hw, Ha, He in H. unfold open_res in H. rewrite Hm in H.
  destruct (gres (WalkCreate true) fs p) as [k [i0| |[|]|b]|par nm|k|k| | |dp nm] eqn:Eg;
    cbv iota beta in H; try discriminate H.
  - injection H as E1 _ E3. subst i fs'.
    rewrite (gres_ext (WalkFull true false) fs (fs_set_ino_data fs i0 []) p (fun q => eq_refl)).
    rewrite (create_found_read fs p k (EFile i0) Eg). reflexivity.
  - injection H as E1 _ E3. subst i fs'.
    rewrite (gres_ext (WalkFull true false) (fs_set fs (child_key par nm) (EFile (create_file_ino fs)))
               (create_file_fs fs (child_key par nm)) p (fun q => eq_refl)).
    rewrite (create_then_read fs p par nm (create_file_ino fs) Eg). reflexivity.
Qed.

(** A read open that binds something on [fs'], whose names are some of [fs]'s, binds the same on [fs]. *)
Lemma ot_rd_sub : forall fs fs' p e,
  (forall q x, fs_lookup fs' q = Some x -> fs_lookup fs q = Some x) ->
  open_target fs' p 0 = Some (e, fs') -> open_target fs p 0 = Some (e, fs).
Proof.
  intros fs fs' p e Hs H. rewrite ot_rd_eq in H |- *. unfold open_res in *. rewrite md0 in *.
  destruct (gres (WalkFull true false) fs' p) as [k x|par nm|k1|k1| | |d nm] eqn:Eg; try discriminate H.
  pose proof (gres_runs (WalkFull true false) fs' p) as R. unfold gres in Eg.
  pose proof (walk_runs_sub fs fs' _ _ _ Hs R (ex_intro _ k (ex_intro _ x Eg))) as R'.
  rewrite (gres_of_runs _ fs p _ R'), Eg.
  destruct (rd_bind (RFound k x)) as [e0|]; [congruence| discriminate H].
Qed.

(** A read open that binds a file found it under some key. *)
Lemma ot_rd_file_lookup : forall fs p i,
  open_target fs p 0 = Some (FdFile i (Z_to_bv 64 0), fs) -> exists k, fs_lookup fs k = Some (EFile i).
Proof.
  intros fs p i H. rewrite ot_rd_eq in H. unfold open_res in H. rewrite md0 in H.
  destruct (gres (WalkFull true false) fs p) as [k x|par nm|k1|k1| | |d nm] eqn:Eg; try discriminate H.
  exists k. pose proof (gres_runs (WalkFull true false) fs p) as R. unfold gres in Eg.
  rewrite (walk_runs_found_lookup _ _ _ _ k x R Eg).
  destruct x as [j| |[|]|b]; cbv beta iota delta [rd_bind] in H; try discriminate H. congruence.
Qed.

(** A read open keeps the file system it is given. *)
Lemma ot_rd_fs : forall fs p e fs', open_target fs p 0 = Some (e, fs') -> fs' = fs.
Proof.
  intros fs p e fs' H. rewrite ot_rd_eq in H. destruct (rd_bind (open_res fs p 0)); [congruence| discriminate H].
Qed.

(** An unlink leaves names that are some of the names before, and every file still named keeps its bytes; then a
    read open that bound the file [i] binds nothing, or [i] again with the same bytes. *)
Lemma rd_after_unlink : forall fs fs' p i D,
  (forall q x, fs_lookup fs' q = Some x -> fs_lookup fs q = Some x) ->
  (forall q j, fs_lookup fs' q = Some (EFile j) -> fs_ino_data fs' j = fs_ino_data fs j) ->
  open_target fs p 0 = Some (FdFile i (Z_to_bv 64 0), fs) -> fs_ino_data fs i = D ->
  open_target fs' p 0 = None
  \/ (open_target fs' p 0 = Some (FdFile i (Z_to_bv 64 0), fs') /\ fs_ino_data fs' i = D).
Proof.
  intros fs fs' p i D Hs Hd H ED.
  destruct (open_target fs' p 0) as [[e fs1]|] eqn:E; [right| left; reflexivity].
  pose proof (ot_rd_fs _ _ _ _ E) as ->.
  pose proof (ot_rd_sub fs fs' p e Hs E) as E2. rewrite H in E2.
  assert (Ee : e = FdFile i (Z_to_bv 64 0)) by congruence. subst e.
  split; [reflexivity|].
  destruct (ot_rd_file_lookup fs' p i E) as (k & Hk). rewrite (Hd k i Hk). exact ED.
Qed.

(** ** The parent walk of a name in /tmp

    Run.valid_input holds Run.valid_image, whose clause [standard_root_premise] is [Fs.standard_root_present]
    (the switch [Run.valid_input_requires_standard_root] is true): "/" and "/tmp" are folders at launch, and no harness
    call changes either key.  Then the parent walk of "     <c>" (an unlink's) steps from the root into "/tmp" and
    stops in front of [c]: it follows NO link ([wr_follows] 0), it does not end outside the image, and it is not
    too long, so the walk adds only ENOMEM and EACCES to the unlink's answers ([uerrs_tmp_dir]); both are injected
    errnos, which [Run.forced_only_cfg] drops beside the arm's own answer. *)

(** The component "tmp". *)
Definition cTMP : path := [Z_to_bv 8 116; Z_to_bv 8 109; Z_to_bv 8 112].

Lemma pwalk_tmp_dir : forall fs p c,
  resolve_start root p = root -> path_split p = [[]; cTMP; c] -> comp_nonempty c = true ->
  fs_lookup fs root = Some EDir -> fs_lookup fs tmp_dir = Some EDir ->
  resolve_res WalkParent fs root p
  = mkWalkRes (RParent tmp_dir c) (comp_kind c) (last_slash []) 0%nat (comp_too_long cTMP || norm_too_long c).
Proof.
  intros fs p c Hs Hp Hc Hr Ht.
  assert (F0 : comp_nonempty (@nil byte) = false) by reflexivity.
  assert (F1 : comp_nonempty cTMP = true) by (vm_compute; reflexivity).
  assert (F2 : comp_kind cTMP = LastNorm) by (vm_compute; reflexivity).
  assert (F3 : at_outside root cTMP = false) by (vm_compute; reflexivity).
  assert (F4 : child_key root cTMP = tmp_dir) by (vm_compute; reflexivity).
  assert (F5 : comps_done [c] = false) by (unfold comps_done; cbn [forallb]; rewrite Hc; reflexivity).
  assert (F6 : last_slash [c] = false) by (unfold last_slash; rewrite F5; reflexivity).
  assert (F7 : comps_done (@nil path) = true) by reflexivity.
  unfold resolve_res, walk_from. rewrite Hs, Hr. cbv beta iota. rewrite Hp, walk_unfold.
  cbv beta iota zeta delta [walk_comps negb andb orb mode_parent mode_create].
  do 6 (rewrite ?F0, ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?Ht, ?Hc; cbv beta iota zeta delta [negb andb orb]).
  reflexivity.
Qed.

(** The resolution an unlink of "     <c>" matches on: the entry under "     <c>", not followed, or nothing. *)
Lemma gres_parent_tmp_dir : forall fs p c,
  resolve_start root p = root -> path_split p = [[]; cTMP; c] -> comp_nonempty c = true ->
  comp_kind c = LastNorm -> at_outside tmp_dir c = false ->
  fs_lookup fs root = Some EDir -> fs_lookup fs tmp_dir = Some EDir ->
  gres_parent fs p
  = (match fs_lookup fs (child_key tmp_dir c) with
     | Some e => RFound (child_key tmp_dir c) e
     | None => RMissing tmp_dir c
     end, LastNorm, last_slash []).
Proof.
  intros fs p c Hs Hp Hc Hk Ho Hr Ht.
  unfold gres_parent, resolve_parent, resolve. rewrite (pwalk_tmp_dir fs p c Hs Hp Hc Hr Ht).
  cbn [wr_res wr_kind wr_slash]. rewrite Hk. cbn [parent_last]. rewrite Ho. reflexivity.
Qed.

(** The walk's own answers beside an unlink of "     <c>": ENOMEM and EACCES only (no ELOOP: no link followed). *)
Lemma uerrs_tmp_dir : forall m p c,
  path_absolute p = true -> path_split p = [[]; cTMP; c] -> comp_nonempty c = true ->
  path_last_kind p = LastNorm -> norm_too_long c = false ->
  fs_lookup (m_fs m) root = Some EDir -> fs_lookup (m_fs m) tmp_dir = Some EDir ->
  uerrs m p = [ENOMEM; EACCES].
Proof.
  intros m p c Ha Hp Hc Hl Hn Hr Ht.
  assert (Hs : resolve_start root p = root) by (unfold resolve_start; rewrite Ha; reflexivity).
  assert (F8 : comp_too_long cTMP = false) by (vm_compute; reflexivity).
  unfold uerrs. rewrite (resolve_res_abs _ _ (m_cwd m) p Ha), (pwalk_tmp_dir _ p c Hs Hp Hc Hr Ht), Hl, Hn, F8.
  reflexivity.
Qed.

(** The read walk ([WalkFull true false], a read open's) of "     <c>" when the entry under "     <c>" is no link:
    that entry, or nothing (the folder "/tmp" reached with no link followed). *)
Lemma rwalk_tmp_dir : forall fs p c,
  resolve_start root p = root -> path_split p = [[]; cTMP; c] -> comp_nonempty c = true ->
  comp_kind c = LastNorm -> at_outside tmp_dir c = false ->
  fs_lookup fs root = Some EDir -> fs_lookup fs tmp_dir = Some EDir ->
  (forall b, fs_lookup fs (child_key tmp_dir c) <> Some (ELink b)) ->
  gres (WalkFull true false) fs p
  = match fs_lookup fs (child_key tmp_dir c) with
    | Some e => RFound (child_key tmp_dir c) e
    | None => RMissing tmp_dir c
    end.
Proof.
  intros fs p c Hs Hp Hc Hk Ho Hr Ht Hl.
  assert (F0 : comp_nonempty (@nil byte) = false) by reflexivity.
  assert (F1 : comp_nonempty cTMP = true) by (vm_compute; reflexivity).
  assert (F2 : comp_kind cTMP = LastNorm) by (vm_compute; reflexivity).
  assert (F3 : at_outside root cTMP = false) by (vm_compute; reflexivity).
  assert (F4 : child_key root cTMP = tmp_dir) by (vm_compute; reflexivity).
  assert (F5 : comps_done [c] = false) by (unfold comps_done; cbn [forallb]; rewrite Hc; reflexivity).
  assert (F6 : last_slash [c] = false) by (unfold last_slash; rewrite F5; reflexivity).
  assert (F7 : comps_done (@nil path) = true) by reflexivity.
  assert (F9 : last_slash (@nil path) = false) by reflexivity.
  unfold gres, resolve_res, walk_from. rewrite Hs, Hr. cbv beta iota. rewrite Hp, walk_unfold.
  cbv beta iota zeta delta [walk_comps negb andb orb mode_parent mode_create mode_follow mode_dir].
  do 6 (rewrite ?F0, ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F9, ?Ht, ?Hc, ?Hk, ?Ho; cbv beta iota zeta delta [negb andb orb]).
  destruct (fs_lookup fs (child_key tmp_dir c)) as [[i| |dk|b]|] eqn:E.
  - cbv beta iota zeta delta [negb andb orb]. rewrite ?F7, ?F9. reflexivity.
  - cbv beta iota zeta delta [negb andb orb]. rewrite ?F7, ?F9. reflexivity.
  - cbv beta iota zeta delta [negb andb orb]. rewrite ?F7, ?F9. reflexivity.
  - exfalso. first [exact (Hl b eq_refl) | exact (Hl b E)].
  - cbv beta iota zeta delta [negb andb orb]. rewrite ?F7. reflexivity.
Qed.
