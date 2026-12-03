(* SPDX-License-Identifier: MIT *)
(** * Lib.OpenSafeR (       edition or2, lps         ): the api driver's read-only open of argv[1] (node NOpenR)
    is safe and resolves to no device, from the launch clauses of [Run.valid_image].

    [fs_launch fs cwd] collects the clauses of [Run.valid_image] that speak of the image and the working folder:
    a well-formed image, a canonical working folder that is a folder, every device under /dev, the working folder
    outside /proc and /sys, off the root ([Run.cwd_off_rootb]) and outside /dev ([Run.cwd_off_devb]), no link body
    with a component proc or sys ([Run.links_off_proc_sysb]), and no starting link that leads to a device or into
    /dev ([Run.links_off_devicesb]).

    - [ores_safe_operand]: a nonempty name with no slash, not "..", with no NUL, resolves from such a working
      folder to an outcome that [ores_safe] accepts: modeled ([WalkSafe.ores_noslash_modeled]) and no device.  A
      device at the name's own key is excluded by the device clauses; a link there is followed, and its walk is
      the walk of the link's key from the root ([link_walk_eq]), which [Run.links_off_devicesb] reads.
    - [openr_nsafe]: the node's [nsafe] with a free descriptor. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RelSpec RelSpecF OpenShort Nodes NodesEvs WalkSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

(*        or3: four small facts stated here rather than taken from LinuxProcessSemantics.Common.FileSim, whose
   Require loads the model's Common PropExec / CatExec / SeqExec / StreamExec and so shadows this tree's own modules
   of those names for every reader. *)
Lemma with_fds_fs_r : forall f m, m_fs (with_fds f m) = m_fs m.
Proof. reflexivity. Qed.
Lemma m_cwd_with_fds_r : forall f m, m_cwd (with_fds f m) = m_cwd m.
Proof. reflexivity. Qed.
Lemma no_nul_existsb_r : forall a, ~ In (Z_to_bv 8 0) a -> existsb (fun b => bv_eqb b path_nul_byte) a = false.
Proof.
  intros a Hni. apply Bool.not_true_iff_false. intros He.
  apply existsb_exists in He as (b & HIn & Heq). apply bv_eqb_eq in Heq. subst b. exact (Hni HIn).
Qed.
Lemma inits_snoc_r : forall {A} (l : list A) (x : A), inits (l ++ [x]) = inits l ++ [l ++ [x]].
Proof.
  induction l as [|y l IH]; intro x; cbn [inits app]; [reflexivity|].
  rewrite IH, map_app. cbn [map app]. reflexivity.
Qed.
Lemma in_dev_subtree_child_r : forall k c, canonical_key k = true -> comp_ok c = true ->
  in_dev_subtree (child_key k c) = (in_dev_subtree k || path_eqb dev_dir (child_key k c))%bool.
Proof.
  intros k c Hk Hc. unfold in_dev_subtree, key_chain.
  assert (Hcomps : key_comps (child_key k c) = key_comps k ++ [c]).
  { unfold child_key. apply key_comps_of_comps. apply Forall_app. split; [now apply key_comps_ok | now constructor]. }
  rewrite Hcomps, inits_snoc_r, map_app, existsb_app. cbn [map existsb orb].
  unfold child_key. rewrite Bool.orb_false_r. reflexivity.
Qed.

Definition fs_launch (fs : Fs.Fs) (cwd : path) : Prop :=
  Fs.wf_fs fs /\ Fs.canonical_key cwd = true /\ Fs.fs_lookup fs cwd = Some Fs.EDir
  /\ Run.devices_in_dev_subtreeb fs = true /\ Run.outside_proc_sysb cwd = true
  /\ Run.cwd_off_rootb cwd = true /\ Run.links_off_proc_sysb fs = true
  /\ Run.links_off_devicesb fs = true /\ Run.cwd_off_devb cwd = true.

Lemma fs_launch_of_valid_image : forall inp, Run.valid_image inp -> fs_launch (in_fs inp) (in_cwd inp).
Proof.
  intros inp H. unfold Run.valid_image in H.
  destruct H as (A & B & C & D & _ & _ & _ & E & _ & _ & F & G & I & J).
  unfold fs_launch. tauto.
Qed.

Lemma cwd_not_root_of : forall c, Run.cwd_off_rootb c = true -> path_eqb c root = false.
Proof. intros c H. unfold Run.cwd_off_rootb in H. destruct (Fs.path_eqb c Fs.root); [discriminate H| reflexivity]. Qed.

Lemma cwd_off_dev_of : forall c, Run.cwd_off_devb c = true -> in_dev_subtree c = false.
Proof. intros c H. unfold Run.cwd_off_devb in H. destruct (Fs.in_dev_subtree c); [discriminate H| reflexivity]. Qed.

Lemma outside_proc_sys_of : forall c, Run.outside_proc_sysb c = true -> in_proc_sys_subtree c = false.
Proof. intros c H. unfold Run.outside_proc_sysb in H. destruct (Fs.in_proc_sys_subtree c); [discriminate H| reflexivity]. Qed.

(** ** The walk's outcome does not depend on the -ENAMETOOLONG fact it carries. *)
Definition next_lg (next : option FollowK) : Prop :=
  match next with
  | None => True
  | Some go => forall f d k e cs lk ts lg lg', wr_res (go f d k e cs lk ts lg) = wr_res (go f d k e cs lk ts lg')
  end.

Lemma walk_comps_lg : forall fs md cs fd next f d k e lk ts lg lg', next_lg next ->
  wr_res (walk_comps fs md fd next f d k e cs lk ts lg) = wr_res (walk_comps fs md fd next f d k e cs lk ts lg').
Proof.
  intros fs md cs. induction cs as [|c r IH]; intros fd next f d k e lk ts lg lg' Hn; cbn [walk_comps].
  - destruct (mode_parent md); [destruct e|]; reflexivity.
  - destruct (negb (comp_nonempty c)); [apply IH; exact Hn|].
    destruct e; try reflexivity.
    destruct (mode_parent md && comps_done r); [reflexivity|].
    destruct (comp_kind c).
    all: repeat match goal with
         | |- wr_res (if ?b then _ else _) = wr_res (if ?b then _ else _) => destruct b
         | |- wr_res (match ?x with _ => _ end) = wr_res (match ?x with _ => _ end) => destruct x
         end.
    all: try reflexivity.
    all: try (apply IH; exact Hn).
    all: cbn [next_lg] in Hn; apply Hn.
Qed.

Lemma walk_lg : forall fs md n f d k e cs lk ts fd lg lg',
  wr_res (walk fs md n f d k e cs lk ts fd lg) = wr_res (walk fs md n f d k e cs lk ts fd lg').
Proof.
  intros fs md n. induction n as [|n IH]; intros; rewrite !walk_unfold; apply walk_comps_lg; cbn [next_lg walk_next].
  - exact I.
  - intros. apply IH.
Qed.

(** ** One step of the full read walk ([WalkFull true false]) at a folder, into a child that is a folder. *)
Lemma comp_ok_kind : forall c, comp_ok c = true -> comp_kind c = LastNorm.
Proof.
  intros c Hc. unfold comp_kind. rewrite (comp_ok_not_dot c Hc), (comp_ok_not_dotdot c Hc). reflexivity.
Qed.

Lemma comps_done_snoc : forall r a, comp_nonempty a = true -> comps_done (r ++ [a]) = false.
Proof.
  intros r a Ha. unfold comps_done. rewrite forallb_app. cbn [forallb]. rewrite Ha. cbn [negb andb]. apply andb_false_r.
Qed.

Lemma walk_comps_dir_step : forall fs fd next f d k c r lk ts lg,
  comp_ok c = true -> at_outside k c = false -> comps_done r = false ->
  fs_lookup fs (child_key k c) = Some EDir ->
  walk_comps fs (WalkFull true false) fd next f d k EDir (c :: r) lk ts lg
  = walk_comps fs (WalkFull true false) fd next f d (child_key k c) EDir r (upd_kind r c lk) (upd_slash r ts)
      (lg || comp_too_long c).
Proof.
  intros fs fd next f d k c r lk ts lg Hc Ho Hr Hl. cbn [walk_comps].
  rewrite (comp_ok_nonempty c Hc). cbn [negb mode_parent andb].
  rewrite (comp_ok_kind c Hc), Ho. cbn [mode_create andb]. rewrite Hl.
  assert (Hs : last_slash r = false) by (unfold last_slash; rewrite Hr; reflexivity).
  rewrite Hs, !orb_false_r. reflexivity.
Qed.

(** ** The ancestors of a folder key of a well-formed image are folders. *)
Lemma ancestors_dir : forall fs suf q pre,
  wf_fs fs -> canonical_key q = true -> fs_lookup fs q = Some EDir -> key_comps q = pre ++ suf ->
  fs_lookup fs (key_of_comps pre) = Some EDir.
Proof.
  intros fs suf. induction suf as [|x suf IH] using rev_ind; intros q pre Hwf Hq Hl Hk.
  - rewrite app_nil_r in Hk. rewrite <- Hk, (key_of_comps_comps q Hq). exact Hl.
  - assert (Hall : Forall (fun c => comp_ok c = true) (pre ++ suf ++ [x])) by (rewrite <- Hk; apply key_comps_ok; exact Hq).
    assert (Hall' : Forall (fun c => comp_ok c = true) (pre ++ suf)).
    { rewrite app_assoc in Hall. apply Forall_app in Hall as [H _]. exact H. }
    pose proof Hwf as (_ & _ & _ & Hpar).
    pose proof (fs_lookup_in fs q EDir Hl) as Hin.
    rewrite Forall_forall in Hpar. specialize (Hpar _ Hin). cbn [fst] in Hpar. unfold parent_is_dir in Hpar.
    assert (Hnn : pre ++ suf ++ [x] <> []).
    { intros H. apply app_eq_nil in H as [_ H]. apply app_eq_nil in H as [_ H]. discriminate H. }
    assert (Hnr : path_eqb q root = false).
    { destruct (path_eqb q root) eqn:E; [|reflexivity]. apply path_eqb_eq in E. subst q.
      change (key_comps root) with (@nil path) in Hk. exfalso. apply Hnn. symmetry. exact Hk. }
    rewrite Hnr in Hpar. cbn [orb] in Hpar.
    assert (Ep : path_parent q = key_of_comps (pre ++ suf)).
    { unfold path_parent. rewrite Hk, app_assoc, removelast_last. reflexivity. }
    rewrite Ep in Hpar.
    destruct (fs_lookup fs (key_of_comps (pre ++ suf))) as [[| | |]|] eqn:E; try discriminate Hpar.
    apply (IH (key_of_comps (pre ++ suf)) pre Hwf).
    + apply canonical_key_of_comps. exact Hall'.
    + exact E.
    + apply key_comps_of_comps. exact Hall'.
Qed.

Lemma key_of_comps_ne_root : forall pre, pre <> [] -> Forall (fun c => comp_ok c = true) pre ->
  path_eqb (key_of_comps pre) root = false.
Proof.
  intros pre Hne Hall. destruct (path_eqb (key_of_comps pre) root) eqn:E; [|reflexivity].
  apply path_eqb_eq in E. pose proof (key_comps_of_comps pre Hall) as K. rewrite E in K.
  change (key_comps root) with (@nil path) in K. exfalso. apply Hne. symmetry. exact K.
Qed.

Lemma in_inits_nil : forall {A} (l : list A), In [] (inits l).
Proof. intros A l. destruct l; cbn [inits]; left; reflexivity. Qed.

Lemma root_comp_not_proc_sys : forall cwd c rest, key_comps cwd = c :: rest ->
  in_proc_sys_subtree cwd = false -> at_outside root c = false.
Proof.
  intros cwd c rest Hk Hps. unfold at_outside. rewrite path_eqb_refl. cbn [andb].
  assert (Hin : In (key_of_comps [c]) (key_chain cwd)).
  { unfold key_chain. rewrite Hk. apply in_map. cbn [inits]. right. apply in_map. apply in_inits_nil. }
  destruct (path_eqb c proc_comp) eqn:E1; [|destruct (path_eqb c sys_comp) eqn:E2; [|reflexivity]].
  - exfalso. apply path_eqb_eq in E1. subst c.
    assert (Ht : in_proc_sys_subtree cwd = true).
    { unfold in_proc_sys_subtree. apply existsb_exists. exists (key_of_comps [proc_comp]). split; [exact Hin|].
      assert (Ep : proc_key = key_of_comps [proc_comp]) by reflexivity. rewrite <- Ep, path_eqb_refl. reflexivity. }
    congruence.
  - exfalso. apply path_eqb_eq in E2. subst c.
    assert (Ht : in_proc_sys_subtree cwd = true).
    { unfold in_proc_sys_subtree. apply existsb_exists. exists (key_of_comps [sys_comp]). split; [exact Hin|].
      assert (Ep : sys_key = key_of_comps [sys_comp]) by reflexivity. rewrite <- Ep, path_eqb_refl. apply orb_true_r. }
    congruence.
Qed.

(** ** From the root along the working folder's components: the walk reaches the working folder, a folder. *)
Lemma dir_chain : forall fs cwd a, wf_fs fs -> canonical_key cwd = true -> fs_lookup fs cwd = Some EDir ->
  in_proc_sys_subtree cwd = false -> comp_nonempty a = true ->
  forall suf pre fd next f d lk ts lg, key_comps cwd = pre ++ suf ->
  exists lk' ts' lg', walk_comps fs (WalkFull true false) fd next f d (key_of_comps pre) EDir (suf ++ [a]) lk ts lg
                    = walk_comps fs (WalkFull true false) fd next f d cwd EDir [a] lk' ts' lg'.
Proof.
  intros fs cwd a Hwf Hc Hl Hps Ha suf. induction suf as [|c suf IH]; intros pre fd next f d lk ts lg Hk.
  - rewrite app_nil_r in Hk. rewrite <- Hk, (key_of_comps_comps cwd Hc). exists lk, ts, lg. reflexivity.
  - assert (Hall : Forall (fun c => comp_ok c = true) (pre ++ c :: suf)) by (rewrite <- Hk; apply key_comps_ok; exact Hc).
    apply Forall_app in Hall as [Hpre Hcs]. inversion Hcs as [|? ? Hcc Hsuf]; subst.
    assert (Ech : child_key (key_of_comps pre) c = key_of_comps (pre ++ [c])).
    { unfold child_key. rewrite (key_comps_of_comps pre Hpre). reflexivity. }
    assert (Hout : at_outside (key_of_comps pre) c = false).
    { destruct pre as [|p0 pre'].
      - exact (root_comp_not_proc_sys cwd c suf Hk Hps).
      - unfold at_outside. rewrite (key_of_comps_ne_root (p0 :: pre') ltac:(discriminate) Hpre). reflexivity. }
    assert (Hdir : fs_lookup fs (key_of_comps (pre ++ [c])) = Some EDir).
    { apply (ancestors_dir fs suf cwd (pre ++ [c]) Hwf Hc Hl). rewrite <- app_assoc. exact Hk. }
    change ((c :: suf) ++ [a]) with (c :: (suf ++ [a])).
    rewrite (walk_comps_dir_step fs fd next f d (key_of_comps pre) c (suf ++ [a]) lk ts lg Hcc Hout
               (comps_done_snoc suf a Ha)) by (rewrite Ech; exact Hdir).
    rewrite Ech. apply IH. rewrite <- app_assoc. exact Hk.
Qed.

(** ** At the working folder, a link at the name's key: the outcome is the followed walk's, whatever the walk
    carried in. *)
Lemma cwd_link_res : forall fs cwd a b fd n d lk ts lg lk' ts' lg',
  comp_ok a = true -> at_outside cwd a = false -> fs_lookup fs (child_key cwd a) = Some (ELink b) ->
  wr_res (walk_comps fs (WalkFull true false) fd (walk_next fs (WalkFull true false) n fd) true d cwd EDir [a] lk ts lg)
  = wr_res (walk_comps fs (WalkFull true false) fd (walk_next fs (WalkFull true false) n fd) true d cwd EDir [a] lk' ts' lg').
Proof.
  intros fs cwd a b fd n d lk ts lg lk' ts' lg' Ha Ho Hlk. cbn [walk_comps].
  unfold upd_kind, upd_slash. rewrite (comp_ok_nonempty a Ha), (comp_ok_kind a Ha), Ho. cbn [negb mode_parent mode_create andb].
  rewrite Hlk. cbn [comps_done forallb negb orb].
  destruct n as [|n]; cbn [walk_next]; [reflexivity|].
  destruct (fs_lookup fs (link_start cwd b)); [apply walk_lg| reflexivity].
Qed.

Lemma key_of_comps_snoc : forall l a, key_of_comps (l ++ [a]) = path_join (l ++ [a]).
Proof. intros l a. destruct l; reflexivity. Qed.

(** The followed walk of a link at the name's key IS the walk of that key from the root. *)
Lemma link_walk_eq : forall fs cwd a b, fs_launch fs cwd -> comp_ok a = true ->
  fs_lookup fs (child_key cwd a) = Some (ELink b) ->
  wr_res (resolve_res (WalkFull true false) fs root (child_key cwd a))
  = wr_res (resolve_res (WalkFull true false) fs cwd a).
Proof.
  intros fs cwd a b HL Ha Hlk.
  pose proof HL as (Hwf & Hc & Hl & _ & Hps & Hroot & _).
  pose proof (outside_proc_sys_of cwd Hps) as Hps'.
  pose proof (cwd_not_root_of cwd Hroot) as Hnr.
  assert (Ho : at_outside cwd a = false) by (unfold at_outside; rewrite Hnr; reflexivity).
  assert (Hall : Forall (fun c => comp_ok c = true) (key_comps cwd ++ [a])).
  { apply Forall_app. split; [apply key_comps_ok; exact Hc| constructor; [exact Ha| constructor]]. }
  assert (Hsp : path_split (child_key cwd a) = [] :: key_comps cwd ++ [a]).
  { unfold child_key. rewrite key_of_comps_snoc. apply path_split_join. exact Hall. }
  assert (Hs0 : resolve_start root (child_key cwd a) = root)
    by (unfold resolve_start; destruct (path_absolute _); reflexivity).
  assert (Hs1 : resolve_start cwd a = cwd).
  { unfold resolve_start, path_absolute. destruct a as [|x r]; [discriminate (comp_ok_nonempty _ Ha)|].
    rewrite (comp_ok_not_slash_head _ x r Ha eq_refl). reflexivity. }
  pose proof Hwf as (_ & _ & Hr0 & _).
  unfold resolve_res, walk_from. rewrite Hs0, Hs1, Hl, Hr0, Hsp, (path_split_plain a Ha), !walk_unfold.
  cbn [mode_follow mode_dir].
  match goal with
  | |- wr_res (walk_comps ?fs0 ?md0 ?fd0 ?nx ?f0 ?d0 ?k0 ?e0 ([] :: ?L) ?lk0 ?ts0 ?lg0) = _ =>
      change (walk_comps fs0 md0 fd0 nx f0 d0 k0 e0 ([] :: L) lk0 ts0 lg0)
        with (walk_comps fs0 md0 fd0 nx f0 d0 k0 e0 L lk0 ts0 lg0)
  end.
  match goal with
  | |- wr_res (walk_comps _ _ ?fd0 ?nx ?f0 ?d0 _ _ _ ?lk0 ?ts0 ?lg0) = _ =>
      destruct (dir_chain fs cwd a Hwf Hc Hl Hps' (comp_ok_nonempty a Ha) (key_comps cwd) [] fd0 nx f0 d0 lk0 ts0 lg0
                  eq_refl) as (lk' & ts' & lg' & E)
  end.
  change (key_of_comps []) with root in E. rewrite E.
  apply (cwd_link_res fs cwd a b); assumption.
Qed.

(** ** No device at the name's own key, from the device clauses. *)
Lemma child_not_dev : forall fs cwd a dk, canonical_key cwd = true -> Run.devices_in_dev_subtreeb fs = true ->
  in_dev_subtree cwd = false -> path_eqb cwd root = false -> comp_ok a = true ->
  fs_lookup fs (child_key cwd a) <> Some (EDev dk).
Proof.
  intros fs cwd a dk Hcan Hdev Hout Hnr Ha Hlk.
  pose proof (Run.devices_in_dev_subtreeb_sound _ Hdev _ _ Hlk) as Hin.
  rewrite (in_dev_subtree_child_r _ _ Hcan Ha) in Hin.
  rewrite Hout in Hin. cbn [orb] in Hin.
  apply path_eqb_eq in Hin.
  assert (Hroot : cwd = root).
  { assert (Hp : path_parent (child_key cwd a) = cwd) by (apply path_parent_child; assumption).
    rewrite <- Hp, <- Hin. reflexivity. }
  rewrite Hroot, path_eqb_refl in Hnr. discriminate.
Qed.

(** A name that is a component, from a folder off the root: one lookup ([Fs.resolve_plain_name] without the
    length bound, which only gave it [comp_ok]). *)
Lemma resolve_comp_name : forall fs cwd a,
  fs_lookup fs cwd = Some EDir -> comp_ok a = true -> at_outside cwd a = false ->
  (forall b, fs_lookup fs (child_key cwd a) <> Some (ELink b)) ->
  wr_res (resolve_res (WalkFull true false) fs cwd a)
  = match fs_lookup fs (child_key cwd a) with Some e => RFound (child_key cwd a) e | None => RMissing cwd a end.
Proof.
  intros fs cwd a Hcwd Ha Hout Hlink.
  assert (Hne : comp_nonempty a = true) by (apply comp_ok_nonempty; exact Ha).
  assert (Hs : resolve_start cwd a = cwd).
  { destruct a as [|b r]; [discriminate Hne|]. unfold resolve_start, path_absolute.
    now rewrite (comp_ok_not_slash_head _ b r Ha eq_refl). }
  unfold resolve_res, walk_from.
  rewrite Hs, Hcwd, walk_unfold, (path_split_plain a Ha).
  cbn [walk_comps]. unfold upd_kind, upd_slash. rewrite Hne, (comp_ok_kind a Ha), Hout.
  destruct (fs_lookup fs (child_key cwd a)) as [[i| |dk|b]|] eqn:Hc; try reflexivity.
  exfalso. exact (Hlink b eq_refl).
Qed.

(** ** The open's outcome is no device. *)
Lemma openr_no_dev : forall fs cwd p k dk, fs_launch fs cwd -> p <> [] -> path_has_slash p = false ->
  path_eqb p dotdot_comp = false -> ~ In (Z_to_bv 8 0) p ->
  wr_res (resolve_res (WalkFull true false) fs cwd p) <> RFound k (EDev dk).
Proof.
  intros fs cwd p k dk HL Hne Hsl Hdd Hnul.
  pose proof HL as (Hwf & Hc & Hl & Hdev & Hps & Hroot & Hlp & Hld & Hcd).
  pose proof (cwd_not_root_of cwd Hroot) as Hnr.
  pose proof (cwd_off_dev_of cwd Hcd) as Hcd'.
  destruct (path_eqb p dot_comp) eqn:Hd.
  { apply path_eqb_eq in Hd. subst p. pose proof (resolve_dot (WalkFull true false) fs cwd eq_refl Hl) as R.
    unfold resolve in R. injection R as R1 _ _. rewrite R1. discriminate. }
  assert (Hns : existsb (fun b => bv_eqb b path_slash_byte) p = false).
  { destruct (existsb (fun b => bv_eqb b path_slash_byte) p) eqn:E; [|reflexivity]. exfalso.
    apply existsb_exists in E as (x & Hx & E).
    assert (Hy : existsb (fun c => bv_eqb c slash_byte) p = true)
      by (apply existsb_exists; exists x; split; [exact Hx| exact E]).
    unfold path_has_slash in Hsl. congruence. }
  assert (Ha : comp_ok p = true).
  { unfold comp_ok. rewrite Hd, Hdd, Hns, (no_nul_existsb_r p Hnul).
    destruct p as [|x r]; [congruence| reflexivity]. }
  assert (Ho : at_outside cwd p = false) by (unfold at_outside; rewrite Hnr; reflexivity).
  destruct (fs_lookup fs (child_key cwd p)) as [e|] eqn:Hlk.
  - destruct e as [i| |dk'|b].
    + rewrite (resolve_comp_name fs cwd p Hl Ha Ho) by (intros b; rewrite Hlk; discriminate). rewrite Hlk. discriminate.
    + rewrite (resolve_comp_name fs cwd p Hl Ha Ho) by (intros b; rewrite Hlk; discriminate). rewrite Hlk. discriminate.
    + exfalso. exact (child_not_dev fs cwd p dk' Hc Hdev Hcd' Hnr Ha Hlk).
    + rewrite <- (link_walk_eq fs cwd p b HL Ha Hlk). intros E.
      pose proof (Run.links_off_devicesb_at fs _ b Hld Hlk) as [_ H].
      unfold Run.link_off_devicesb, resolve in H. rewrite E in H. discriminate H.
  - rewrite (resolve_comp_name fs cwd p Hl Ha Ho) by (intros b; rewrite Hlk; discriminate). rewrite Hlk. discriminate.
Qed.

(** ** The hub's read-word open outcome of argv[1] is one [ores_safe] accepts. *)
Lemma ores_safe_of_parts : forall r, res_modeled r -> (forall k dk, r <> RFound k (EDev dk)) -> ores_safe r.
Proof.
  intros r Hm Hd. destruct r as [k e| | | | | |]; cbn in Hm |- *; try tauto.
  destruct e as [i| |dk|b]; try exact I. exact (Hd k dk eq_refl).
Qed.

Lemma ores_safe_operand : forall mo p, fs_launch (m_fs mo) (m_cwd mo) -> p <> [] -> path_has_slash p = false ->
  path_eqb p dotdot_comp = false -> ~ In (Z_to_bv 8 0) p -> ores_safe (ores_of 0 mo p).
Proof.
  intros mo p HL Hne Hsl Hdd Hnul.
  pose proof HL as (_ & _ & _ & _ & _ & Hroot & Hlp & _).
  apply ores_safe_of_parts.
  - apply WalkSafe.ores_noslash_modeled; [exact Hroot| exact Hlp| exact Hne| exact Hsl].
  - intros k dk. unfold ores_of. change (oword_md 0) with (WalkFull true false).
    exact (openr_no_dev (m_fs mo) (m_cwd mo) p k dk HL Hne Hsl Hdd Hnul).
Qed.

(** ** The node's [nsafe]: the driver's read-only open of argv[1], with a free descriptor. *)
Lemma openr_nsafe : forall mo p, fs_launch (m_fs mo) (m_cwd mo) -> path_has_slash p = false ->
  lowest_fd_none (m_fds mo) = false -> nsafe (NOpenR p) mo.
Proof.
  intros mo p HL Hp Hfree. pose proof HL as (_ & _ & _ & _ & _ & Hroot & Hlp & _). cbn [nsafe].
  destruct (orel0x_cases p) as [(Hne & Hlen) | Hs]; [right| left; exact Hs].
  split; [exact Hne|]. split; [exact Hlen|]. split; [exact (noslash_procfd p Hp)|].
  split; [exact (WalkSafe.ores_noslash_modeled mo p Hroot Hlp Hne Hp)| exact Hfree].
Qed.

(** ** The model invariant the driver's run keeps: the launch clauses on its file system, and no device descriptor.
    Every step of the driver keeps it: the memory steps leave the descriptors and the file system alone
    ([vm_only]); the io steps of [mx_node] write nothing to either but a file entry; the read-only open of argv[1]
    adds a folder or file entry ([nstep_dec_openr] with [ores_safe_operand]). *)
Definition nd_entry (e : FdEntry) : Prop :=
  match e with FdDevNull _ _ | FdUrandom _ _ => False | _ => True end.

Definition no_dev_fds (fds : list (word * FdEntry)) : Prop := forall k e, In (k, e) fds -> nd_entry e.

Definition MX (mo : Model) : Prop := fs_launch (m_fs mo) (m_cwd mo) /\ no_dev_fds (m_fds mo).

Lemma fd_lookup_In : forall fds fd e, fd_lookup fds fd = Some e -> exists k, In (k, e) fds.
Proof.
  induction fds as [|[k0 e0] r IH]; intros fd e H; cbn [fd_lookup] in H; [discriminate H|].
  destruct (bv_eqb k0 fd).
  - injection H as <-. exists k0. left. reflexivity.
  - destruct (IH fd e H) as [k Hk]. exists k. right. exact Hk.
Qed.

Lemma no_dev_fds_insert : forall fds fd e, no_dev_fds fds -> nd_entry e -> no_dev_fds (fd_insert fds fd e).
Proof.
  intros fds fd e H He k e' [E|Hin].
  - injection E as _ <-. exact He.
  - apply filter_In in Hin as [Hin _]. exact (H k e' Hin).
Qed.

Lemma no_dev_fds_remove : forall fds fd, no_dev_fds fds -> no_dev_fds (fd_remove fds fd).
Proof. intros fds fd H k e Hin. apply filter_In in Hin as [Hin _]. exact (H k e Hin). Qed.

Lemma MX_frame : forall mo mo', m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo -> m_cwd mo' = m_cwd mo -> MX mo -> MX mo'.
Proof. intros mo mo' E1 E2 E3 [H1 H2]. split; [rewrite E2, E3; exact H1| rewrite E1; exact H2]. Qed.

Lemma MX_vm_only : forall mo mo', vm_only mo mo' -> MX mo -> MX mo'.
Proof.
  intros mo mo' (E1 & E2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & E3 & _). apply MX_frame; assumption.
Qed.

Lemma MX_with_fds : forall f mo, no_dev_fds f -> MX mo -> MX (with_fds f mo).
Proof.
  intros f mo Hf [H1 _]. split; [| exact Hf].
  rewrite with_fds_fs_r, m_cwd_with_fds_r. exact H1.
Qed.

Lemma MX_nread : forall fd buf cnt mo, MX mo -> nsafe (NRead fd buf cnt) mo.
Proof.
  intros fd buf cnt mo [_ Hnd]. cbn [nsafe].
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|] eqn:Hlk; [|exact I].
  destruct (fd_lookup_In _ _ _ Hlk) as [k Hin]. pose proof (Hnd k e Hin) as He.
  destruct e; cbn in He |- *; tauto.
Qed.

(** The launch model: the three channels, the image's file system. *)
Lemma no_dev_fds_init3 :
  no_dev_fds [ (Z_to_bv 64 0, FdChannel (Z_to_bv 64 0)); (Z_to_bv 64 1, FdChannel (Z_to_bv 64 1));
               (Z_to_bv 64 2, FdChannel (Z_to_bv 64 2)) ].
Proof. intros k e [H|[H|[H|[]]]]; injection H as _ <-; exact I. Qed.

Lemma MX_init : forall rs brk0 mbase sp lim inp, Run.valid_image inp -> MX (init_model rs brk0 mbase sp lim inp).
Proof. intros rs brk0 mbase sp lim inp H. split; [exact (fs_launch_of_valid_image inp H)| exact no_dev_fds_init3]. Qed.

(** The io steps that write no descriptor but a file entry, and no file system. *)
Definition mx_node (n : node) : Prop :=
  match n with
  | NWrite _ _ | NWritev _ _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NSetTid | NExit _ => True
  | _ => False
  end.

Lemma mx_node_plain : forall n, mx_node n -> plain_node n.
Proof. intros n H. destruct n; cbn in H |- *; tauto. Qed.

Lemma MX_after_writev : forall fd bufs mo rsp mo' evs, MX mo -> nstep (NWritev fd bufs) mo rsp mo' evs -> MX mo'.
Proof. intros fd bufs mo rsp mo' evs HM [-> _]. exact HM. Qed.

Lemma MX_after_write : forall fd bs mo rsp mo' evs, MX mo -> nstep (NWrite fd bs) mo rsp mo' evs -> MX mo'.
Proof. intros fd bs mo rsp mo' evs HM (k & _ & _ & -> & _). exact HM. Qed.

Lemma MX_after_ioctl : forall fd req mo rsp mo' evs, MX mo -> nstep (NIoctl fd req) mo rsp mo' evs -> MX mo'.
Proof. intros fd req mo rsp mo' evs HM (_ & _ & ->). exact HM. Qed.

Lemma MX_after_exit : forall c mo rsp mo' evs, MX mo -> nstep (NExit c) mo rsp mo' evs -> MX mo'.
Proof. intros c mo rsp mo' evs _ H. destruct H. Qed.

Lemma MX_after_settid : forall mo rsp mo' evs, MX mo -> nstep NSetTid mo rsp mo' evs -> MX mo'.
Proof.
  intros mo rsp mo' evs HM (_ & t & _ & H). destruct (m_tid mo); destruct H as [_ ->]; [exact HM|].
  revert HM. apply MX_frame; reflexivity.
Qed.

Lemma MX_after_close : forall fd mo rsp mo' evs, MX mo -> nstep (NClose fd) mo rsp mo' evs -> MX mo'.
Proof.
  intros fd mo rsp mo' evs HM (_ & _ & H).
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); destruct H as [_ ->]; [| exact HM].
  apply MX_with_fds; [apply no_dev_fds_remove; exact (proj2 HM)| exact HM].
Qed.

Lemma MX_after_read : forall fd buf cnt mo rsp mo' evs, MX mo -> nstep (NRead fd buf cnt) mo rsp mo' evs -> MX mo'.
Proof.
  intros fd buf cnt mo rsp mo' evs HM (_ & H).
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|]; [destruct e; try contradiction| destruct H as [_ ->]; exact HM].
  all: try (destruct H as [_ ->]; exact HM).
  revert H. cbv beta iota zeta.
  match goal with |- (if ?b then _ else _) -> _ => destruct b end; intros [_ ->]; [exact HM|].
  apply MX_with_fds; [apply no_dev_fds_insert; [exact (proj2 HM)| exact I]| exact HM].
Qed.

Lemma MX_after_node : forall n mo rsp mo' evs, mx_node n -> MX mo -> nstep n mo rsp mo' evs -> MX mo'.
Proof.
  intros n mo rsp mo' evs Hn HM Hst. destruct n; cbn [mx_node] in Hn; try contradiction.
  all: first [ exact (MX_after_writev _ _ _ _ _ _ HM Hst) | exact (MX_after_write _ _ _ _ _ _ HM Hst)
             | exact (MX_after_ioctl _ _ _ _ _ _ HM Hst) | exact (MX_after_exit _ _ _ _ _ HM Hst)
             | exact (MX_after_settid _ _ _ _ HM Hst) | exact (MX_after_close _ _ _ _ _ HM Hst)
             | exact (MX_after_read _ _ _ _ _ _ _ HM Hst) ].
Qed.

(** argv[1] as the driver's open names it: no slash, not "..", no NUL. *)
Definition argok (p : path) : Prop :=
  path_has_slash p = false /\ path_eqb p dotdot_comp = false /\ ~ In (Z_to_bv 8 0) p.

Lemma ores_safe_argok : forall mo p, MX mo -> argok p -> p <> [] -> ores_safe (ores_of 0 mo p).
Proof. intros mo p [HL _] (Hs & Hd & Hn) Hne. exact (ores_safe_operand mo p HL Hne Hs Hd Hn). Qed.

Lemma openr_nsafe_MX : forall mo p, MX mo -> argok p -> lowest_fd_none (m_fds mo) = false -> nsafe (NOpenR p) mo.
Proof. intros mo p [HL _] (Hs & _ & _) Hf. exact (openr_nsafe mo p HL Hs Hf). Qed.
