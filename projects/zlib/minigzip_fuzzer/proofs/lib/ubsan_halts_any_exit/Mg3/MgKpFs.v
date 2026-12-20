(** * Mg3.MgKpFs — the file-system property minigzip's session carries (Mg3.MgS3C's [Kp]), NEW

    [KpFs fs]: "/" and "/tmp" are folders, every device sits in the /dev subtree, no link body has a component
    "proc" or "sys", and no link, followed in either of an open's two following modes, ends at a device.
    - [KpFs_start] / [KpFs_valid_image]: at launch, the first three are Run.valid_image's own clauses
      ([Fs.wf_fs]'s root, [Fs.standard_root_present]'s "/tmp", [Run.devices_in_dev_subtreeb]); the last two are the
      launch clauses Lib.WalkSafe states as booleans ([links_off_proc_sysb], [links_off_devb]), taken as hypotheses.
    - [KpFs_look]: kept by every change whose names are the old ones, or nothing, or a regular file
      ([Lib.WalkDevKeep.look_sub]), when "/" and "/tmp" stay; [KpFs_sub] (names go) and [KpFs_data] (bytes change)
      are its two common cases.
    - [KpFs_open_tmp]: a create open with fopen's write word of a name "     <c>" keeps [KpFs] and binds a file.
      The create walk ends at a missing name (a new file is made there), at a file (emptied), or the open refuses;
      it never ends at a device: a device under "     <c>" lies outside /dev, and a link there is followed to no
      device ([Lib.WalkDevKeep.links_off_dev_l]).
    - [KpFs_unlink_tmp]: the ghost's unlink of "     <c>" removes that key only ([Mg3.MgFsFacts.gres_parent_tmp_dir]),
      so it keeps [KpFs].
    The instances at IN_NAME and OUT_NAME follow.  No Axiom, no Admitted. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState RelSpecF WalkSafe WalkDevKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzOpenMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgFsFacts.
Import ListNotations.
Open Scope Z_scope.

Local Notation pIN := (bytes_of (sealZ IN_NAME)).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).
Local Notation FLW := (Z.lor FOPEN_W O_LARGEFILE).
Local Ltac vmr := vm_compute; reflexivity.

(** ** The property *)

(** Lib.WalkSafe's [links_off_proc_sysb] read through [fs_lookup]. *)
Definition links_off_ps_l (fs : Fs.Fs) : Prop :=
  forall q b, fs_lookup fs q = Some (ELink b) -> forallb nps (path_split (link_text b)) = true.

Definition KpFs (fs : Fs.Fs) : Prop :=
  fs_lookup fs root = Some EDir /\ fs_lookup fs tmp_dir = Some EDir /\ devices_in_dev_subtree fs
  /\ links_off_ps_l fs /\ links_off_dev_l fs.

Lemma KpFs_start : forall fs, wf_fs fs -> standard_root_present fs -> devices_in_dev_subtreeb fs = true ->
  links_off_proc_sysb fs = true -> links_off_devb fs = true -> KpFs fs.
Proof.
  intros fs (_ & _ & Hr & _) (_ & Ht & _) Hd Hp Hk.
  split; [exact Hr|]. split; [exact Ht|].
  split; [exact (devices_in_dev_subtreeb_sound fs Hd)|].
  split; [intros q b E; exact (links_off_lookup fs q b Hp E)| exact (links_off_dev_start fs Hk)].
Qed.

Lemma KpFs_valid_image : forall inp, valid_image inp ->
  links_off_proc_sysb (in_fs inp) = true -> links_off_devb (in_fs inp) = true -> KpFs (in_fs inp).
Proof.
  intros inp (Hw & _ & _ & Hd & _ & Hs & _) Hp Hk.
  unfold standard_root_premise, valid_input_requires_standard_root in Hs. cbv iota in Hs.
  exact (KpFs_start _ Hw Hs Hd Hp Hk).
Qed.

(** ** Kept *)

Lemma KpFs_look : forall fs fs', look_sub fs fs' ->
  fs_lookup fs' root = fs_lookup fs root -> fs_lookup fs' tmp_dir = fs_lookup fs tmp_dir -> KpFs fs -> KpFs fs'.
Proof.
  intros fs fs' Hl Er Et (Hr & Ht & Hd & Hp & Hk).
  split; [rewrite Er; exact Hr|]. split; [rewrite Et; exact Ht|].
  split; [| split; [| exact (links_off_dev_l_sub fs fs' Hl Hk)]].
  - intros q dk E. apply (Hd q dk).
    destruct (Hl q) as [Eq | [Eq | (j & Eq)]]; rewrite Eq in E; [exact E| discriminate E| discriminate E].
  - intros q b E. apply (Hp q b).
    destruct (Hl q) as [Eq | [Eq | (j & Eq)]]; rewrite Eq in E; [exact E| discriminate E| discriminate E].
Qed.

Lemma look_sub_of_sub : forall fs fs', (forall q x, fs_lookup fs' q = Some x -> fs_lookup fs q = Some x) ->
  look_sub fs fs'.
Proof.
  intros fs fs' H q. destruct (fs_lookup fs' q) as [x|] eqn:E.
  - left. rewrite (H q x E). reflexivity.
  - right; left. reflexivity.
Qed.

Lemma KpFs_sub : forall fs fs', (forall q x, fs_lookup fs' q = Some x -> fs_lookup fs q = Some x) ->
  fs_lookup fs' root = fs_lookup fs root -> fs_lookup fs' tmp_dir = fs_lookup fs tmp_dir -> KpFs fs -> KpFs fs'.
Proof. intros fs fs' H. exact (KpFs_look fs fs' (look_sub_of_sub fs fs' H)). Qed.

Lemma KpFs_data : forall fs i d, KpFs fs -> KpFs (fs_set_ino_data fs i d).
Proof.
  intros fs i d. apply KpFs_look; [apply look_sub_set_ino_data| apply fs_lookup_set_ino_data| apply fs_lookup_set_ino_data].
Qed.

(** ** Walks of a name "     <c>" *)

(** A walk that ends at a missing name read nothing under it. *)
Lemma walk_runs_missing_lookup : forall fs md s w par nm,
  walk_runs fs md s w -> wr_res w = RMissing par nm -> fs_lookup fs (child_key par nm) = None.
Proof.
  intros fs md s w par nm H. induction H as [s w He | s s' w _ _ IH]; [| exact IH].
  intros Hw. destruct He; cbn [wr_res] in Hw; try discriminate Hw.
  destruct (comps_done r); [injection Hw as E1 E2; subst; assumption| discriminate Hw].
Qed.

Lemma gres_missing_lookup : forall md fs p par nm,
  gres md fs p = RMissing par nm -> fs_lookup fs (child_key par nm) = None.
Proof.
  intros md fs p par nm H. unfold gres in H.
  exact (walk_runs_missing_lookup fs md _ _ par nm (gres_runs md fs p) H).
Qed.

(** The create walk ([WalkCreate true], fopen's write word) of "     <c>" when the entry under "     <c>" is no
    link: that entry, or the missing name. *)
Lemma cwalk_tmp_dir : forall fs p c,
  resolve_start root p = root -> path_split p = [[]; cTMP; c] -> comp_nonempty c = true ->
  comp_kind c = LastNorm -> at_outside tmp_dir c = false ->
  fs_lookup fs root = Some EDir -> fs_lookup fs tmp_dir = Some EDir ->
  (forall b, fs_lookup fs (child_key tmp_dir c) <> Some (ELink b)) ->
  gres (WalkCreate true) fs p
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

(** fopen's write word: an open that creates, neither appending nor exclusive, walking in the create mode that
    follows the last link. *)
Lemma flw_facts_k : (open_word FLW =? 0) = false /\ open_appendb FLW = false /\ open_exclb FLW = false
  /\ oword_md (open_word FLW) = WalkCreate true.
Proof. split; [| split; [| split]]; vm_compute; reflexivity. Qed.

(** ** The create open and the unlink of "     <c>" *)

Lemma KpFs_open_tmp : forall fs p c e fs',
  resolve_start root p = root -> path_split p = [[]; cTMP; c] -> comp_nonempty c = true ->
  comp_kind c = LastNorm -> at_outside tmp_dir c = false ->
  child_key tmp_dir c = p -> in_dev_subtree p = false ->
  KpFs fs -> open_target fs p FLW = Some (e, fs') ->
  KpFs fs' /\ exists i off, e = FdFileW i off.
Proof.
  intros fs p c e fs' Hs Hp Hc Hk Ho Ek Hdv K Ht.
  pose proof K as (Hr & Htm & Hd & Hps & Hdl).
  destruct flw_facts_k as (Gw & Ga & Ge & Gm).
  assert (NL : (forall b, fs_lookup fs (child_key tmp_dir c) <> Some (ELink b)) ->
                 gres (WalkCreate true) fs p = match fs_lookup fs (child_key tmp_dir c) with
                                               | Some e => RFound (child_key tmp_dir c) e
                                               | None => RMissing tmp_dir c
                                               end)
    by (intros Hl; exact (cwalk_tmp_dir fs p c Hs Hp Hc Hk Ho Hr Htm Hl)).
  (* the create walk never ends at a device *)
  assert (ND : forall k dk, gres (WalkCreate true) fs p <> RFound k (EDev dk)).
  { intros k dk E.
    destruct (fs_lookup fs (child_key tmp_dir c)) as [[i| |dk'|b]|] eqn:Ex.
    - rewrite (NL ltac:(intros b0; discriminate)) in E. discriminate E.
    - rewrite (NL ltac:(intros b0; discriminate)) in E. discriminate E.
    - pose proof (Hd _ _ Ex) as F. rewrite Ek, Hdv in F. discriminate F.
    - rewrite Ek in Ex. pose proof (Hdl p b (WalkCreate true) Ex ltac:(right; left; reflexivity)) as F.
      unfold walks_to_devb in F. unfold gres in E. rewrite E in F. discriminate F.
    - rewrite (NL ltac:(intros b0; discriminate)) in E. discriminate E. }
  unfold open_target, open_res in Ht. rewrite Gw, Gm, Ga, Ge in Ht. cbv iota in Ht.
  destruct (gres (WalkCreate true) fs p) as [k e0|par nm|kn|pre| | |dp nm] eqn:Eg; try discriminate Ht.
  - destruct e0 as [i| |dk|b]; try discriminate Ht.
    + injection Ht as <- <-. split; [exact (KpFs_data fs i [] K)| exists i, (Z_to_bv 64 0); reflexivity].
    + exfalso. exact (ND k dk eq_refl).
  - injection Ht as <- <-. split; [| exists (create_file_ino fs), (Z_to_bv 64 0); reflexivity].
    pose proof (gres_missing_lookup _ _ _ _ _ Eg) as Hm.
    assert (NE : forall q x, fs_lookup fs q = Some x ->
                   fs_lookup (create_file_fs fs (child_key par nm)) q = fs_lookup fs q).
    { intros q x Eq. unfold create_file_fs, fs_create_file. cbv zeta.
      destruct (path_eqb q (child_key par nm)) eqn:E.
      - apply path_eqb_eq in E. subst q. rewrite Hm in Eq. discriminate Eq.
      - rewrite (fs_lookup_set_neq _ _ _ _ E). apply fs_lookup_put_inode. }
    apply (KpFs_look fs); [exact (look_sub_create_file_fs fs _)| exact (NE _ _ Hr)| exact (NE _ _ Htm)| exact K].
Qed.

Lemma KpFs_unlink_tmp : forall fs p c,
  resolve_start root p = root -> path_split p = [[]; cTMP; c] -> comp_nonempty c = true ->
  comp_kind c = LastNorm -> at_outside tmp_dir c = false ->
  path_eqb root (child_key tmp_dir c) = false -> path_eqb tmp_dir (child_key tmp_dir c) = false ->
  fs_sorted fs = true -> KpFs fs -> KpFs (unlink_fs fs p false).
Proof.
  intros fs p c Hs Hp Hc Hk Ho Nr Nt Hso K.
  pose proof K as (Hr & Htm & _).
  unfold unlink_fs. rewrite (gres_parent_tmp_dir fs p c Hs Hp Hc Hk Ho Hr Htm).
  destruct (fs_lookup fs (child_key tmp_dir c)) as [[i| |dk|b]|]; cbv iota; try exact K.
  - apply (KpFs_look fs); [exact (look_sub_unlink_file _ _ _ _ Hso)| | | exact K].
    + rewrite fs_lookup_unlink_file. exact (fs_lookup_remove_neq _ _ _ Nr).
    + rewrite fs_lookup_unlink_file. exact (fs_lookup_remove_neq _ _ _ Nt).
  - apply (KpFs_look fs);
      [exact (look_sub_remove _ _ Hso)| exact (fs_lookup_remove_neq _ _ _ Nr)| exact (fs_lookup_remove_neq _ _ _ Nt)| exact K].
Qed.

(** ** At IN_NAME and OUT_NAME *)

Definition kp_cIN : path := last (path_split pIN) [].
Definition kp_cOUT : path := last (path_split pOUT) [].

Lemma KpFs_open_in : forall fs e fs', KpFs fs -> open_target fs pIN FLW = Some (e, fs') ->
  KpFs fs' /\ exists i off, e = FdFileW i off.
Proof.
  intros fs e fs' K Ht.
  exact (KpFs_open_tmp fs pIN kp_cIN e fs' ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr)
           ltac:(vmr) K Ht).
Qed.

Lemma KpFs_open_out : forall fs e fs', KpFs fs -> open_target fs pOUT FLW = Some (e, fs') ->
  KpFs fs' /\ exists i off, e = FdFileW i off.
Proof.
  intros fs e fs' K Ht.
  exact (KpFs_open_tmp fs pOUT kp_cOUT e fs' ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr)
           ltac:(vmr) K Ht).
Qed.

Lemma KpFs_unlink_in : forall fs, fs_sorted fs = true -> KpFs fs -> KpFs (unlink_fs fs pIN false).
Proof.
  intros fs Hso K.
  exact (KpFs_unlink_tmp fs pIN kp_cIN ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr)
           ltac:(vmr) Hso K).
Qed.

Lemma KpFs_unlink_out : forall fs, fs_sorted fs = true -> KpFs fs -> KpFs (unlink_fs fs pOUT false).
Proof.
  intros fs Hso K.
  exact (KpFs_unlink_tmp fs pOUT kp_cOUT ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr)
           ltac:(vmr) Hso K).
Qed.

(** ** The create walk of "     <c>" ends at no device ([KpFs_open_tmp]'s step as a lemma) *)

Lemma create_tmp_nodev : forall fs p c,
  resolve_start root p = root -> path_split p = [[]; cTMP; c] -> comp_nonempty c = true ->
  comp_kind c = LastNorm -> at_outside tmp_dir c = false ->
  child_key tmp_dir c = p -> in_dev_subtree p = false ->
  KpFs fs -> forall k dk, gres (WalkCreate true) fs p <> RFound k (EDev dk).
Proof.
  intros fs p c Hs Hp Hc Hk Ho Ek Hdv K.
  pose proof K as (Hr & Htm & Hd & Hps & Hdl).
  assert (NL : (forall b, fs_lookup fs (child_key tmp_dir c) <> Some (ELink b)) ->
                 gres (WalkCreate true) fs p = match fs_lookup fs (child_key tmp_dir c) with
                                               | Some e => RFound (child_key tmp_dir c) e
                                               | None => RMissing tmp_dir c
                                               end)
    by (intros Hl; exact (cwalk_tmp_dir fs p c Hs Hp Hc Hk Ho Hr Htm Hl)).
  intros k dk E.
  destruct (fs_lookup fs (child_key tmp_dir c)) as [[i| |dk'|b]|] eqn:Ex.
  - rewrite (NL ltac:(intros b0; discriminate)) in E. discriminate E.
  - rewrite (NL ltac:(intros b0; discriminate)) in E. discriminate E.
  - pose proof (Hd _ _ Ex) as F. rewrite Ek, Hdv in F. discriminate F.
  - rewrite Ek in Ex. pose proof (Hdl p b (WalkCreate true) Ex ltac:(right; left; reflexivity)) as F.
    unfold walks_to_devb in F. unfold gres in E. rewrite E in F. discriminate F.
  - rewrite (NL ltac:(intros b0; discriminate)) in E. discriminate E.
Qed.

Lemma create_in_nodev : forall fs, KpFs fs -> forall k dk, open_res fs pIN FLW <> RFound k (EDev dk).
Proof.
  intros fs K. unfold open_res. destruct flw_facts_k as (_ & _ & _ & Gm). rewrite Gm.
  exact (create_tmp_nodev fs pIN kp_cIN ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr)
           ltac:(vmr) K).
Qed.

Lemma create_out_nodev : forall fs, KpFs fs -> forall k dk, open_res fs pOUT FLW <> RFound k (EDev dk).
Proof.
  intros fs K. unfold open_res. destruct flw_facts_k as (_ & _ & _ & Gm). rewrite Gm.
  exact (create_tmp_nodev fs pOUT kp_cOUT ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr)
           ltac:(vmr) K).
Qed.
