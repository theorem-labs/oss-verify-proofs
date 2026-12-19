(** * Lib.WalkDevKeep — the device-link launch clause is kept by every change minigzip's run makes to the names of
    the file system (         e4; team-lead ruling (c) of 2026-11-24: "a preservation lemma for files the run
    creates or removes").

    Lib/WalkSafe's [links_off_devb fs] (LOCAL launch clause 3: no symbolic link of the starting image, followed from
    the root in either following mode of the harness's opens, ends at a device entry) is a test on the STARTING
    image.  The run changes the names: a create adds a file ([Fs.fs_create_file], [Sys.Fs.Open.create_file_fs]), an
    unlink drops a file's name ([Fs.fs_unlink_file]) or a link's key ([Fs.fs_remove]), and a truncation or a write
    changes an inode's bytes only ([Fs.fs_set_ino_data]).  This file proves the clause's lookup form
    [links_off_dev_l] is kept by each of them:
    - [walk_from_sim]: the walk only reads the image through [fs_lookup].  If the new image [fs'] answers every
      lookup as the old one does, or with nothing, or with a regular file ([look_sub fs fs']), then a walk of [fs']
      that ends at a device entry is, step for step, the walk of [fs]: the first lookup the two images answer apart
      would end the walk of [fs'] at a missing name or at a regular file, never at a device.
    - [links_off_dev_l_sub]: so a link of [fs'] (a link of [fs] too: no change makes a link) that walked to a device
      in [fs'] walked to the same device in [fs].
    - [look_sub_create_file], [look_sub_set_ino_data], [look_sub_remove], [look_sub_unlink_file]: the four changes are
      [look_sub] steps (the two removals on a sorted image, [Fs.fs_sorted], which [wf_fs] gives and every change
      keeps: [fs_sorted_keep_*]), hence [links_off_dev_keep_*].
    No launch premise is assumed: [links_off_devb] / [links_off_dev_l] are hypotheses of the lemmas only.
    - [links_off_devb_of_run]: Run.valid_image's device-link clause [Run.links_off_devicesb] gives [links_off_devb]
      ([resolve_create_full]: a [WalkCreate true] walk that ends at an entry ends there in [WalkFull true false]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import WalkSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

(* ------------------------------------------------------------------------- *)
(* A sorted image has one entry per key                                      *)
(* ------------------------------------------------------------------------- *)

Lemma path_ltb_irrefl : forall p, path_ltb p p = false.
Proof.
  induction p as [|a p IH]; [reflexivity|]. cbn [path_ltb]. rewrite IH.
  unfold bv_ltu. rewrite Z.ltb_irrefl. destruct (bv_eqb a a); reflexivity.
Qed.

Lemma path_ltb_neq : forall p q, path_ltb p q = true -> path_eqb p q = false.
Proof.
  intros p q H. destruct (path_eqb p q) eqn:E; [|reflexivity].
  apply path_eqb_eq in E. subst q. rewrite path_ltb_irrefl in H. discriminate H.
Qed.

Lemma tree_lt_head_trans : forall a q r, path_ltb a q = true -> tree_lt_head q r = true -> tree_lt_head a r = true.
Proof.
  intros a q r H1 H2. destruct r as [|[q' d'] r']; [reflexivity|]. cbn in H2 |- *. exact (path_ltb_trans _ _ _ H1 H2).
Qed.

(** No key of a sorted tree whose head is above [a] is [a]. *)
Lemma tree_lookup_lt_head : forall t a, tree_sorted t = true -> tree_lt_head a t = true -> tree_lookup t a = None.
Proof.
  induction t as [|[q d] r IH]; intros a Hs Hh; [reflexivity|].
  cbn [tree_lt_head] in Hh. rewrite tree_sorted_cons, Bool.andb_true_iff in Hs. destruct Hs as [Hq Hr].
  cbn [tree_lookup]. rewrite (path_ltb_neq a q Hh). apply IH; [exact Hr|]. exact (tree_lt_head_trans a q r Hh Hq).
Qed.

(** A removed key of a sorted tree is gone. *)
Lemma tree_lookup_remove_same : forall t k, tree_sorted t = true -> tree_lookup (tree_remove t k) k = None.
Proof.
  induction t as [|[q d] r IH]; intros k Hs; [reflexivity|].
  rewrite tree_sorted_cons, Bool.andb_true_iff in Hs. destruct Hs as [Hq Hr].
  cbn [tree_remove]. destruct (path_eqb k q) eqn:E.
  - apply path_eqb_eq in E. subst q. exact (tree_lookup_lt_head r k Hr Hq).
  - cbn [tree_lookup]. rewrite E. exact (IH k Hr).
Qed.

Lemma fs_lookup_remove_same : forall fs k, fs_sorted fs = true -> fs_lookup (fs_remove fs k) k = None.
Proof. intros fs k H. exact (tree_lookup_remove_same (fs_tree fs) k H). Qed.

(* ------------------------------------------------------------------------- *)
(* The walk reads the image through [fs_lookup] only                         *)
(* ------------------------------------------------------------------------- *)

(** [fs'] answers every lookup as [fs] does, or with nothing, or with a regular file. *)
Definition look_sub (fs fs' : Fs.Fs) : Prop :=
  forall q, fs_lookup fs' q = fs_lookup fs q \/ fs_lookup fs' q = None \/ exists i, fs_lookup fs' q = Some (EFile i).

(** A walk standing on a regular file ends on it or refuses it: never at a device. *)
Lemma walk_comps_file_nodev : forall fs md fd next f d k i cs lk ts lg k' dk,
  wr_res (walk_comps fs md fd next f d k (EFile i) cs lk ts lg) <> RFound k' (EDev dk).
Proof.
  intros fs md fd next f d k i cs. revert f d k. induction cs as [|c r IH]; intros f d k lk ts lg k' dk E.
  - cbn [walk_comps] in E. destruct (mode_parent md); cbn in E; [discriminate E|]. destruct d; discriminate E.
  - cbn [walk_comps] in E. destruct (negb (comp_nonempty c)); [exact (IH f d k lk ts lg k' dk E)|].
    cbn in E. discriminate E.
Qed.

Lemma walk_file_nodev : forall fs md n f d k i cs lk ts fd lg k' dk,
  wr_res (walk fs md n f d k (EFile i) cs lk ts fd lg) <> RFound k' (EDev dk).
Proof. intros fs md n f d k i cs lk ts fd lg k' dk. destruct n; cbn [walk]; apply walk_comps_file_nodev. Qed.

(** The two images' follow continuations: the old one's agrees with the new one's wherever the new one ends at a
    device, and the new one never ends at a device from a regular file. *)
Definition nexts_rel (next next' : option FollowK) : Prop :=
  match next, next' with
  | None, None => True
  | Some go, Some go' =>
      (forall f d k e cs lk ts lg k' dk,
         wr_res (go' f d k e cs lk ts lg) = RFound k' (EDev dk) -> go f d k e cs lk ts lg = go' f d k e cs lk ts lg)
      /\ (forall f d k i cs lk ts lg k' dk, wr_res (go' f d k (EFile i) cs lk ts lg) <> RFound k' (EDev dk))
  | _, _ => False
  end.

Lemma walk_comps_sim : forall fs fs' md fd next next' cs f d k e lk ts lg k' dk,
  look_sub fs fs' -> nexts_rel next next' ->
  wr_res (walk_comps fs' md fd next' f d k e cs lk ts lg) = RFound k' (EDev dk) ->
  walk_comps fs md fd next f d k e cs lk ts lg = walk_comps fs' md fd next' f d k e cs lk ts lg.
Proof.
  intros fs fs' md fd next next' cs. induction cs as [|c r IH]; intros f d k e lk ts lg k' dk Hl Hn E.
  - reflexivity.
  - cbn [walk_comps] in E |- *.
    destruct (negb (comp_nonempty c)); [exact (IH f d k e lk ts lg k' dk Hl Hn E)|].
    destruct e as [i| |dv|b]; cbv beta iota in E |- *; try reflexivity.
    destruct (mode_parent md && comps_done r); [reflexivity|].
    destruct (comp_kind c); cbv beta iota in E |- *.
    + (* LastNorm *)
      destruct (at_outside k c); [reflexivity|].
      destruct (mode_create md && last_slash r); [reflexivity|].
      destruct (Hl (child_key k c)) as [Eq | [Eq | (j & Eq)]].
      * rewrite Eq in E |- *. destruct (fs_lookup fs (child_key k c)) as [e'|]; [|reflexivity].
        destruct e' as [i| |dv|b]; cbv beta iota in E |- *;
          [ exact (IH _ _ _ _ _ _ _ k' dk Hl Hn E) | exact (IH _ _ _ _ _ _ _ k' dk Hl Hn E)
          | exact (IH _ _ _ _ _ _ _ k' dk Hl Hn E) | ].
        destruct (negb (comps_done r) || (f || last_slash r)); [| exact (IH _ _ _ _ _ _ _ k' dk Hl Hn E)].
        destruct next as [go|], next' as [go'|]; cbn [nexts_rel] in Hn; try contradiction; [|reflexivity].
        destruct Hn as [Hgo Hfile].
        destruct (Hl (link_start k b)) as [Eq2 | [Eq2 | (j2 & Eq2)]].
        -- rewrite Eq2 in E |- *. destruct (fs_lookup fs (link_start k b)) as [e0|]; [|reflexivity].
           exact (Hgo _ _ _ _ _ _ _ _ _ _ E).
        -- rewrite Eq2 in E. exfalso. cbn in E. discriminate E.
        -- rewrite Eq2 in E. exfalso. cbv beta iota in E. exact (Hfile _ _ _ _ _ _ _ _ _ _ E).
      * rewrite Eq in E. exfalso. cbn in E. destruct (comps_done r); discriminate E.
      * rewrite Eq in E. exfalso. cbv beta iota in E. exact (walk_comps_file_nodev _ _ _ _ _ _ _ _ _ _ _ _ _ _ E).
    + (* LastDot *) exact (IH f d k EDir _ _ lg k' dk Hl Hn E).
    + (* LastDotDot *)
      destruct (Hl (path_parent k)) as [Eq | [Eq | (j & Eq)]].
      * rewrite Eq in E |- *. destruct (fs_lookup fs (path_parent k)) as [e'|]; [|reflexivity].
        exact (IH _ _ _ _ _ _ _ k' dk Hl Hn E).
      * rewrite Eq in E. exfalso. cbn in E. discriminate E.
      * rewrite Eq in E. exfalso. cbv beta iota in E.
        exact (walk_comps_file_nodev _ _ _ _ _ _ _ _ _ _ _ _ _ _ E).
    + (* LastRoot *)
      destruct (at_outside k c); [reflexivity|].
      destruct (mode_create md && last_slash r); [reflexivity|].
      destruct (Hl (child_key k c)) as [Eq | [Eq | (j & Eq)]].
      * rewrite Eq in E |- *. destruct (fs_lookup fs (child_key k c)) as [e'|]; [|reflexivity].
        destruct e' as [i| |dv|b]; cbv beta iota in E |- *;
          [ exact (IH _ _ _ _ _ _ _ k' dk Hl Hn E) | exact (IH _ _ _ _ _ _ _ k' dk Hl Hn E)
          | exact (IH _ _ _ _ _ _ _ k' dk Hl Hn E) | ].
        destruct (negb (comps_done r) || (f || last_slash r)); [| exact (IH _ _ _ _ _ _ _ k' dk Hl Hn E)].
        destruct next as [go|], next' as [go'|]; cbn [nexts_rel] in Hn; try contradiction; [|reflexivity].
        destruct Hn as [Hgo Hfile].
        destruct (Hl (link_start k b)) as [Eq2 | [Eq2 | (j2 & Eq2)]].
        -- rewrite Eq2 in E |- *. destruct (fs_lookup fs (link_start k b)) as [e0|]; [|reflexivity].
           exact (Hgo _ _ _ _ _ _ _ _ _ _ E).
        -- rewrite Eq2 in E. exfalso. cbn in E. discriminate E.
        -- rewrite Eq2 in E. exfalso. cbv beta iota in E. exact (Hfile _ _ _ _ _ _ _ _ _ _ E).
      * rewrite Eq in E. exfalso. cbn in E. destruct (comps_done r); discriminate E.
      * rewrite Eq in E. exfalso. cbv beta iota in E. exact (walk_comps_file_nodev _ _ _ _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

Lemma walk_sim : forall fs fs' md n f d k e cs lk ts fd lg k' dk,
  look_sub fs fs' ->
  wr_res (walk fs' md n f d k e cs lk ts fd lg) = RFound k' (EDev dk) ->
  walk fs md n f d k e cs lk ts fd lg = walk fs' md n f d k e cs lk ts fd lg.
Proof.
  intros fs fs' md n. induction n as [|n IH]; intros f d k e cs lk ts fd lg k' dk Hl E; cbn [walk] in E |- *.
  - refine (walk_comps_sim _ _ _ _ _ _ _ _ _ _ _ _ _ _ k' dk Hl _ E). exact I.
  - refine (walk_comps_sim _ _ _ _ _ _ _ _ _ _ _ _ _ _ k' dk Hl _ E). cbn [nexts_rel]. split.
    + intros f1 d1 k1 e1 cs1 lk1 ts1 lg1 k2 dk2 E1. exact (IH f1 d1 k1 e1 cs1 lk1 ts1 (S fd) lg1 k2 dk2 Hl E1).
    + intros f1 d1 k1 i1 cs1 lk1 ts1 lg1 k2 dk2.
      exact (walk_file_nodev fs' md n f1 d1 k1 i1 cs1 lk1 ts1 (S fd) lg1 k2 dk2).
Qed.

Lemma walk_from_sim : forall fs fs' md n s p k' dk,
  look_sub fs fs' -> wr_res (walk_from fs' md n s p) = RFound k' (EDev dk) ->
  walk_from fs md n s p = walk_from fs' md n s p.
Proof.
  intros fs fs' md n s p k' dk Hl E. unfold walk_from in E |- *.
  destruct (Hl s) as [Eq | [Eq | (j & Eq)]].
  - rewrite Eq in E |- *. destruct (fs_lookup fs s) as [e|]; [|reflexivity].
    exact (walk_sim _ _ _ _ _ _ _ _ _ _ _ _ _ k' dk Hl E).
  - rewrite Eq in E. exfalso. cbn in E. discriminate E.
  - rewrite Eq in E. exfalso. cbv beta iota in E. exact (walk_file_nodev _ _ _ _ _ _ _ _ _ _ _ _ _ _ E).
Qed.

Lemma resolve_res_sim : forall fs fs' md c p k' dk,
  look_sub fs fs' -> wr_res (resolve_res md fs' c p) = RFound k' (EDev dk) ->
  resolve_res md fs c p = resolve_res md fs' c p.
Proof. intros fs fs' md c p k' dk Hl E. unfold resolve_res in *. exact (walk_from_sim _ _ _ _ _ _ k' dk Hl E). Qed.

Lemma walks_to_dev_sub : forall fs fs' md k, look_sub fs fs' ->
  walks_to_devb md fs' k = true -> walks_to_devb md fs k = true.
Proof.
  intros fs fs' md k Hl H. unfold walks_to_devb in *.
  destruct (wr_res (resolve_res md fs' root k)) as [k1 e1| | | | | |] eqn:E; try discriminate H.
  destruct e1 as [i| |dk|b]; try discriminate H.
  rewrite (resolve_res_sim fs fs' md root k k1 dk Hl E), E. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The clause in lookup form, and its preservation                           *)
(* ------------------------------------------------------------------------- *)

(** [links_off_devb] read through [fs_lookup]: every link of the image, followed in either mode, does not end at a
    device. *)
Definition links_off_dev_l (fs : Fs.Fs) : Prop :=
  forall q b md, fs_lookup fs q = Some (ELink b) -> In md link_dev_modes -> walks_to_devb md fs q = false.

Lemma links_off_dev_l_of : forall fs, links_off_devb fs = true -> links_off_dev_l fs.
Proof. intros fs H q b md Hq Hm. exact (links_off_dev_lookup fs q b md H Hq Hm). Qed.

Lemma links_off_dev_l_sub : forall fs fs', look_sub fs fs' -> links_off_dev_l fs -> links_off_dev_l fs'.
Proof.
  intros fs fs' Hl H q b md Hq Hm.
  assert (Hq0 : fs_lookup fs q = Some (ELink b)).
  { destruct (Hl q) as [Eq | [Eq | (j & Eq)]]; rewrite Eq in Hq; [exact Hq | discriminate Hq | discriminate Hq]. }
  destruct (walks_to_devb md fs' q) eqn:E; [|reflexivity].
  pose proof (H q b md Hq0 Hm) as F. rewrite (walks_to_dev_sub fs fs' md q Hl E) in F. discriminate F.
Qed.

(** The four changes the run makes to the image are [look_sub] steps. *)
Lemma look_sub_refl : forall fs, look_sub fs fs.
Proof. intros fs q. left. reflexivity. Qed.

Lemma look_sub_set_ino_data : forall fs i d, look_sub fs (fs_set_ino_data fs i d).
Proof. intros fs i d q. left. apply fs_lookup_set_ino_data. Qed.

Lemma look_sub_create_file : forall fs k d, look_sub fs (fs_create_file fs k d).
Proof.
  intros fs k d q. unfold fs_create_file. cbv zeta.
  destruct (path_eqb q k) eqn:E.
  - apply path_eqb_eq in E. subst q. right; right. eexists. apply fs_lookup_set_eq.
  - left. rewrite (fs_lookup_set_neq _ _ _ _ E). apply fs_lookup_put_inode.
Qed.

Lemma look_sub_create_file_fs : forall fs k, look_sub fs (create_file_fs fs k).
Proof. intros fs k. exact (look_sub_create_file fs k []). Qed.

Lemma look_sub_remove : forall fs k, fs_sorted fs = true -> look_sub fs (fs_remove fs k).
Proof.
  intros fs k Hs q. destruct (path_eqb q k) eqn:E.
  - apply path_eqb_eq in E. subst q. right; left. exact (fs_lookup_remove_same fs k Hs).
  - left. exact (fs_lookup_remove_neq fs k q E).
Qed.

Lemma look_sub_unlink_file : forall fs k i h, fs_sorted fs = true -> look_sub fs (fs_unlink_file fs k i h).
Proof. intros fs k i h Hs q. rewrite fs_lookup_unlink_file. exact (look_sub_remove fs k Hs q). Qed.

(** Each change keeps the image sorted, so the steps chain. *)
Lemma fs_sorted_keep_set_ino_data : forall fs i d, fs_sorted (fs_set_ino_data fs i d) = fs_sorted fs.
Proof. reflexivity. Qed.

Lemma fs_sorted_keep_create_file : forall fs k d, fs_sorted fs = true -> fs_sorted (fs_create_file fs k d) = true.
Proof. intros fs k d H. unfold fs_create_file. cbv zeta. apply fs_set_sorted. exact H. Qed.

Lemma fs_sorted_keep_create_file_fs : forall fs k, fs_sorted fs = true -> fs_sorted (create_file_fs fs k) = true.
Proof. intros fs k H. exact (fs_sorted_keep_create_file fs k [] H). Qed.

Lemma fs_sorted_keep_remove : forall fs k, fs_sorted fs = true -> fs_sorted (fs_remove fs k) = true.
Proof. intros fs k H. exact (fs_remove_sorted fs k H). Qed.

Lemma fs_sorted_keep_unlink_file : forall fs k i h, fs_sorted fs = true -> fs_sorted (fs_unlink_file fs k i h) = true.
Proof.
  intros fs k i h H. unfold fs_unlink_file. cbv zeta.
  destruct (Nat.eqb (fs_ino_names (fs_remove fs k) i) 0); [destruct h|];
    exact (fs_remove_sorted fs k H).
Qed.

(** THE PRESERVATION LEMMAS: the device-link clause (lookup form) is kept by a create, a write or truncation, and an
    unlink of a file's name or of a link's key. *)
Lemma links_off_dev_keep_create : forall fs k, links_off_dev_l fs -> links_off_dev_l (create_file_fs fs k).
Proof. intros fs k H. exact (links_off_dev_l_sub _ _ (look_sub_create_file_fs fs k) H). Qed.

Lemma links_off_dev_keep_data : forall fs i d, links_off_dev_l fs -> links_off_dev_l (fs_set_ino_data fs i d).
Proof. intros fs i d H. exact (links_off_dev_l_sub _ _ (look_sub_set_ino_data fs i d) H). Qed.

Lemma links_off_dev_keep_unlink : forall fs k i h, fs_sorted fs = true -> links_off_dev_l fs ->
  links_off_dev_l (fs_unlink_file fs k i h).
Proof. intros fs k i h Hs H. exact (links_off_dev_l_sub _ _ (look_sub_unlink_file fs k i h Hs) H). Qed.

Lemma links_off_dev_keep_remove : forall fs k, fs_sorted fs = true -> links_off_dev_l fs ->
  links_off_dev_l (fs_remove fs k).
Proof. intros fs k Hs H. exact (links_off_dev_l_sub _ _ (look_sub_remove fs k Hs) H). Qed.

(** And from the starting image's boolean clause. *)
Lemma links_off_dev_start : forall fs, links_off_devb fs = true -> links_off_dev_l fs.
Proof. exact links_off_dev_l_of. Qed.

(* ------------------------------------------------------------------------- *)
(* Run's device-link clause gives [links_off_devb]                           *)
(* ------------------------------------------------------------------------- *)

(** [Run.links_off_devicesb] (lps 7706b902) asks, of every link key, that the walk from the root in the following
    full mode [WalkFull true false] end at no device (and at no folder of /dev, and that the body have no "..").
    [links_off_devb] asks it in BOTH following modes of the harness's opens, [WalkFull true false] and
    [WalkCreate true].  The bridge: a [WalkCreate true] walk that ends at an entry ends at the same entry in
    [WalkFull true false] (the two modes differ only where the create mode answers [RParent] before a last name
    followed by a separator). *)

(** Two follow continuations that agree on every walk that ends at an entry. *)
Definition cf_nrel (n1 n2 : option Fs.FollowK) : Prop :=
  match n1, n2 with
  | None, None => True
  | Some g1, Some g2 => forall f d k e cs lk ts lg k' x,
      Fs.wr_res (g1 f d k e cs lk ts lg) = Fs.RFound k' x -> Fs.wr_res (g2 f d k e cs lk ts lg) = Fs.RFound k' x
  | _, _ => False
  end.

Lemma walk_comps_create_full : forall fs fd n1 n2, cf_nrel n1 n2 ->
  forall cs f d k e lk ts lg k' x,
  Fs.wr_res (Fs.walk_comps fs (Fs.WalkCreate true) fd n1 f d k e cs lk ts lg) = Fs.RFound k' x ->
  Fs.wr_res (Fs.walk_comps fs (Fs.WalkFull true false) fd n2 f d k e cs lk ts lg) = Fs.RFound k' x.
Proof.
  intros fs fd n1 n2 Hn cs.
  induction cs as [|c r IH]; intros f d k e lk ts lg k' x;
    cbn [Fs.walk_comps Fs.mode_parent Fs.mode_create andb].
  - exact (fun H => H).
  - destruct (negb (Fs.comp_nonempty c)); [apply IH|].
    destruct e as [i| |dk|b0]; try exact (fun H => H).
    destruct (Fs.comp_kind c); cbv beta iota;
      [ | apply IH
        | destruct (Fs.fs_lookup fs (Fs.path_parent k)); [apply IH | exact (fun H => H)]
        | ].
    all: destruct (Fs.at_outside k c); cbv beta iota; [exact (fun H => H)|].
    all: destruct (Fs.last_slash r); cbv beta iota; [intros Hc; cbn in Hc; discriminate Hc|].
    all: destruct (Fs.fs_lookup fs (Fs.child_key k c)) as [[i| |dk|b]|]; cbv beta iota;
      try apply IH; try exact (fun H => H).
    all: destruct (negb (Fs.comps_done r) || (f || false)); cbv beta iota; [|apply IH].
    all: destruct n1 as [g1|], n2 as [g2|]; cbn [cf_nrel] in Hn; try contradiction; cbv beta iota.
    all: try exact (fun H => H).
    all: destruct (Fs.fs_lookup fs (Fs.link_start k b)); cbv beta iota; [|exact (fun H => H)].
    all: intros Hc; exact (Hn _ _ _ _ _ _ _ _ _ _ Hc).
Qed.

Lemma walk_create_full : forall fs n f d k e cs lk ts fd lg k' x,
  Fs.wr_res (Fs.walk fs (Fs.WalkCreate true) n f d k e cs lk ts fd lg) = Fs.RFound k' x ->
  Fs.wr_res (Fs.walk fs (Fs.WalkFull true false) n f d k e cs lk ts fd lg) = Fs.RFound k' x.
Proof.
  intros fs n. induction n as [|n IH]; intros f d k e cs lk ts fd lg k' x; rewrite !Fs.walk_unfold;
    apply walk_comps_create_full; cbn [Fs.walk_next cf_nrel]; [exact I|].
  intros f' d' k1 e1 cs1 lk1 ts1 lg1 k2 x2. apply IH.
Qed.

Lemma resolve_create_full : forall fs c p k' x,
  Fs.wr_res (Fs.resolve_res (Fs.WalkCreate true) fs c p) = Fs.RFound k' x ->
  Fs.wr_res (Fs.resolve_res (Fs.WalkFull true false) fs c p) = Fs.RFound k' x.
Proof.
  intros fs c p k' x. unfold Fs.resolve_res, Fs.walk_from. cbn [Fs.mode_follow Fs.mode_dir].
  destruct (Fs.fs_lookup fs (Fs.resolve_start c p)); [apply walk_create_full | exact (fun H => H)].
Qed.

(** Run's device-link clause gives [links_off_devb], in both following modes. *)
Lemma links_off_devb_of_run : forall fs, Run.links_off_devicesb fs = true -> links_off_devb fs = true.
Proof.
  intros fs H. unfold Run.links_off_devicesb in H. unfold links_off_devb.
  rewrite forallb_forall in H |- *. intros [q en] Hin. specialize (H _ Hin). cbn [fst snd] in H |- *.
  destruct en as [i| |dk|b]; try reflexivity.
  apply andb_true_iff in H as [_ H].
  assert (Hf : walks_to_devb (Fs.WalkFull true false) fs q = false).
  { revert H. unfold Run.link_off_devicesb, Fs.resolve, walks_to_devb. cbv beta iota zeta.
    destruct (Fs.wr_res (Fs.resolve_res (Fs.WalkFull true false) fs Fs.root q)) as [k1 e1| | | | | |]; intros H;
      try reflexivity.
    destruct e1; try reflexivity. cbn in H. discriminate H. }
  assert (Hc : walks_to_devb (Fs.WalkCreate true) fs q = false).
  { revert Hf. unfold walks_to_devb.
    destruct (Fs.wr_res (Fs.resolve_res (Fs.WalkCreate true) fs Fs.root q)) as [k1 e1| | | | | |] eqn:E; intros Hf;
      try reflexivity.
    destruct e1 as [i| |dk|b']; try reflexivity.
    rewrite (resolve_create_full fs Fs.root q k1 (Fs.EDev dk) E) in Hf. cbn in Hf. discriminate Hf. }
  unfold link_dev_modes. cbn [forallb]. rewrite Hf, Hc. reflexivity.
Qed.
