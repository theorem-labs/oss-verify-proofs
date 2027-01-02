(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtLinkDev — lps         's device-link clause read at a link one name below the working folder.

    [Run.link_off_devicesb F k] asks that the walk of the link key [k] from the root, as an open without O_NOFOLLOW
    walks it ([Fs.WalkFull true false], the full follow budget), end at no device.  When [k] is a child of the
    working folder [C], that walk passes [C]'s folders, meets the link at [k] and follows its body from
    [Fs.link_start C b] with one unit of the budget spent.  [link_follow_dev] states that this walk of the body ends
    at no device, whatever the last-name kind, separator, link count and too-long fields it carries. *)

From Stdlib Require Import List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs Run.
Import ListNotations.

(** one unit of the follow budget *)
Lemma walk_S1 : forall F md n f d k e cs lk ts fd lg,
  walk F md (S n) f d k e cs lk ts fd lg =
  walk_comps F md fd (Some (fun f d k e cs lk ts lg => walk F md n f d k e cs lk ts (S fd) lg)) f d k e cs lk ts lg.
Proof. reflexivity. Qed.

(** ** The walk's answer reads neither the last-name kind, nor the separator, nor the link count, nor the
       too-long fact *)

Section Indep.
Variable F : Fs.
Variable md : WalkMode.

Lemma wc_res_indep : forall fd fd' (next next' : option FollowK),
  match next, next' with
  | None, None => True
  | Some go, Some go' => forall f d k e cs lk ts lg lk' ts' lg',
      wr_res (go f d k e cs lk ts lg) = wr_res (go' f d k e cs lk' ts' lg')
  | _, _ => False
  end ->
  forall cs f d k e lk ts lg lk' ts' lg',
  wr_res (walk_comps F md fd next f d k e cs lk ts lg) = wr_res (walk_comps F md fd' next' f d k e cs lk' ts' lg').
Proof.
  intros fd fd' next next' HN cs. induction cs as [|c r IH]; intros f d k e lk ts lg lk' ts' lg'.
  - cbn [walk_comps]. destruct (mode_parent md), e; try destruct d; reflexivity.
  - cbn [walk_comps]. destruct (negb (comp_nonempty c)); [apply IH|].
    destruct e; cbn beta iota; try reflexivity.
    destruct (mode_parent md && comps_done r); cbn beta iota; [reflexivity|].
    destruct (comp_kind c); cbn beta iota; try apply IH;
      try (destruct (fs_lookup F (path_parent k)); cbn beta iota; [apply IH| reflexivity]).
    all: destruct (at_outside k c); cbn beta iota; [reflexivity|].
    all: destruct (mode_create md && last_slash r); cbn beta iota; [reflexivity|].
    all: destruct (fs_lookup F (child_key k c)) as [[i| |dv|b]|]; cbn beta iota; try apply IH; try reflexivity.
    all: destruct (negb (comps_done r) || (f || last_slash r)); cbn beta iota; [|apply IH].
    all: destruct next as [go|], next' as [go'|]; cbn in HN; cbn beta iota; try contradiction; try reflexivity.
    all: destruct (fs_lookup F (link_start k b)); cbn beta iota; [apply HN| reflexivity].
Qed.

Lemma walk_res_indep : forall n f d k e cs lk ts fd lg lk' ts' fd' lg',
  wr_res (walk F md n f d k e cs lk ts fd lg) = wr_res (walk F md n f d k e cs lk' ts' fd' lg').
Proof.
  induction n as [|n IH]; intros f d k e cs lk ts fd lg lk' ts' fd' lg'; cbn [walk].
  - apply wc_res_indep. exact I.
  - apply wc_res_indep. cbn beta iota. intros. apply IH.
Qed.
End Indep.

(** ** From the root down a working folder's own folders *)

(** the first component, if any, is neither "proc" nor "sys" *)
Definition head_ok (cs : list path) : Prop :=
  match cs with
  | [] => True
  | c :: _ => path_eqb c proc_comp = false /\ path_eqb c sys_comp = false
  end.

Lemma removelast_snoc : forall {A} (l : list A) (a : A), removelast (l ++ [a]) = l.
Proof.
  induction l as [|x l IH]; intros a; [reflexivity|].
  change ((x :: l) ++ [a]) with (x :: (l ++ [a])).
  destruct l as [|y l]; [reflexivity|].
  change (removelast (x :: ((y :: l) ++ [a]))) with (x :: removelast ((y :: l) ++ [a])).
  rewrite IH. reflexivity.
Qed.

Lemma key_comps_root : key_comps root = [].
Proof. vm_compute. reflexivity. Qed.

Lemma existsb_false_in : forall {A} (f : A -> bool) l x, existsb f l = false -> In x l -> f x = false.
Proof.
  intros A f l x H Hx. destruct (f x) eqn:E; [|reflexivity]. exfalso.
  assert (T : existsb f l = true) by (apply existsb_exists; exists x; split; [exact Hx| exact E]).
  rewrite H in T. discriminate T.
Qed.

Section Descent.
Variable F : Fs.
Variable md : WalkMode.
Hypothesis MP : mode_parent md = false.
Hypothesis MC : mode_create md = false.
Hypothesis WF : wf_fs F.

(** a walk from the root over the components [cs] of a folder of the image, with more to walk after them, stands
    on that folder with the same flags, kind and separator *)
Lemma descend : forall cs fd next f d r lk ts lg,
  Forall (fun c => comp_ok c = true) cs -> head_ok cs ->
  fs_lookup F (key_of_comps cs) = Some EDir -> comps_done r = false ->
  exists lg', walk_comps F md fd next f d root EDir (cs ++ r) lk ts lg
              = walk_comps F md fd next f d (key_of_comps cs) EDir r lk ts lg'.
Proof using F md MP MC WF.
  induction cs as [|c cs IH] using rev_ind; intros fd next f d r lk ts lg HA HH HL HR.
  - exists lg. reflexivity.
  - assert (HA0 := HA). apply Forall_app in HA as [HA1 HA2].
    inversion HA2 as [|? ? Hc _]; subst.
    assert (HKc : key_comps (key_of_comps (cs ++ [c])) = cs ++ [c]) by (apply key_comps_of_comps; exact HA0).
    assert (HP : fs_lookup F (key_of_comps cs) = Some EDir).
    { destruct WF as [_ [_ [_ WP]]]. rewrite Forall_forall in WP.
      pose proof (WP _ (fs_lookup_in F _ _ HL)) as P. cbn [fst] in P.
      apply parent_is_dir_lookup in P as [P|P].
      - exfalso. apply path_eqb_eq in P. apply (f_equal key_comps) in P.
        rewrite HKc, key_comps_root in P. destruct cs; discriminate P.
      - unfold path_parent in P. rewrite HKc, removelast_snoc in P. exact P. }
    assert (HH1 : head_ok cs) by (destruct cs as [|c0 cs']; [exact I| exact HH]).
    assert (HR1 : comps_done (c :: r) = false).
    { unfold comps_done. cbn [forallb]. rewrite (comp_ok_nonempty c Hc). reflexivity. }
    destruct (IH fd next f d (c :: r) lk ts lg HA1 HH1 HP HR1) as [lg1 E1].
    exists (lg1 || comp_too_long c).
    rewrite <- app_assoc. cbn [app]. rewrite E1.
    assert (HO : at_outside (key_of_comps cs) c = false).
    { unfold at_outside. destruct cs as [|c0 cs'].
      - cbn [app head_ok] in HH. destruct HH as [H1 H2]. rewrite H1, H2.
        destruct (path_eqb _ _); reflexivity.
      - destruct (path_eqb (key_of_comps (c0 :: cs')) root) eqn:E; [|reflexivity].
        exfalso. apply path_eqb_eq in E. apply (f_equal key_comps) in E.
        rewrite key_comps_of_comps in E by exact HA1. rewrite key_comps_root in E. discriminate E. }
    assert (HK : child_key (key_of_comps cs) c = key_of_comps (cs ++ [c])).
    { unfold child_key. rewrite key_comps_of_comps by exact HA1. reflexivity. }
    cbn [walk_comps]. rewrite (comp_ok_nonempty c Hc), MP. cbn [negb andb].
    unfold comp_kind. rewrite (comp_ok_not_dot c Hc), (comp_ok_not_dotdot c Hc).
    rewrite HO, MC. cbn [andb]. rewrite HK, HL.
    unfold upd_kind, upd_slash, last_slash. rewrite HR. cbn [andb]. rewrite !orb_false_r. reflexivity.
Qed.
End Descent.

(** a working folder outside /proc and /sys has a first component that is neither *)
Lemma head_ok_of_outside : forall C, Run.outside_proc_sysb C = true -> head_ok (key_comps C).
Proof.
  intros C OPS. destruct (key_comps C) as [|c0 cs0] eqn:KC; [exact I|]. cbn [head_ok].
  assert (IN : In (key_of_comps [c0]) (key_chain C)).
  { unfold key_chain. rewrite KC. apply in_map. cbn [inits]. right. apply in_map.
    destruct cs0; cbn [inits]; left; reflexivity. }
  unfold Run.outside_proc_sysb, in_proc_sys_subtree in OPS. apply negb_true_iff in OPS.
  pose proof (existsb_false_in _ _ _ OPS IN) as P0. cbv beta in P0.
  apply orb_false_iff in P0 as [P1 P2].
  assert (PK : proc_key = key_of_comps [proc_comp]) by (vm_compute; reflexivity).
  assert (SK : sys_key = key_of_comps [sys_comp]) by (vm_compute; reflexivity).
  split.
  - destruct (path_eqb c0 proc_comp) eqn:E; [|reflexivity]. apply path_eqb_eq in E. subst c0.
    rewrite PK, path_eqb_refl in P1. discriminate P1.
  - destruct (path_eqb c0 sys_comp) eqn:E; [|reflexivity]. apply path_eqb_eq in E. subst c0.
    rewrite SK, path_eqb_refl in P2. discriminate P2.
Qed.

(** ** The clause at a link one name below the working folder *)

Lemma link_follow_dev : forall F md C p b e0,
  md = WalkFull true false ->
  wf_fs F -> canonical_key C = true -> fs_lookup F C = Some EDir ->
  path_eqb C root = false -> Run.outside_proc_sysb C = true -> comp_ok p = true ->
  fs_lookup F (child_key C p) = Some (ELink b) -> fs_lookup F (link_start C b) = Some e0 ->
  Run.link_off_devicesb F (child_key C p) = true ->
  forall (n : nat) (f d : bool), n = 39%nat -> f = true -> d = false ->
  forall lk ts fd lg kk dv,
  wr_res (walk F md n f d (link_start C b) e0 (path_split (link_text b)) lk ts fd lg) <> RFound kk (EDev dv).
Proof.
  intros F md C p b e0 -> WF HCK HC HR OPS OK L L0 HD n f d -> -> -> lk ts fd lg kk dv.
  assert (FA : Forall (fun c => comp_ok c = true) (key_comps C ++ [p]))
    by (apply Forall_app; split; [apply key_comps_ok; exact HCK| constructor; [exact OK| constructor]]).
  assert (SP : path_split (child_key C p) = [] :: (key_comps C ++ [p])).
  { unfold child_key. destruct (key_comps C ++ [p]) as [|c0 cs0] eqn:E.
    - destruct (key_comps C); discriminate E.
    - cbn [key_of_comps]. rewrite <- E. apply path_split_join. rewrite E. exact FA. }
  assert (WR : fs_lookup F root = Some EDir) by (destruct WF as [_ [_ [W _]]]; exact W).
  assert (HH : head_ok (key_comps C)) by exact (head_ok_of_outside C OPS).
  assert (CDp : comps_done [p] = false).
  { unfold comps_done. cbn [forallb]. rewrite (comp_ok_nonempty p OK). reflexivity. }
  assert (HLC : fs_lookup F (key_of_comps (key_comps C)) = Some EDir)
    by (rewrite (key_of_comps_comps C HCK); exact HC).
  unfold Run.link_off_devicesb, Fs.resolve, Fs.resolve_res, Fs.walk_from in HD.
  replace (Fs.resolve_start root (child_key C p)) with root in HD
    by (unfold Fs.resolve_start; destruct (path_absolute _); reflexivity).
  rewrite WR, SP in HD. cbn beta iota zeta in HD. change link_max with (S 39) in HD. rewrite walk_S1 in HD.
  cbn [walk_comps comp_nonempty length Nat.eqb negb mode_follow mode_dir] in HD.
  match type of HD with
  | context [walk_comps F ?md0 ?fd0 ?nx ?f0 ?d0 root EDir (key_comps C ++ [p]) ?lk0 ?ts0 ?lg0] =>
      destruct (descend F md0 eq_refl eq_refl WF (key_comps C) fd0 nx f0 d0 [p] lk0 ts0 lg0
                  (key_comps_ok C HCK) HH HLC CDp) as [lg1 E1];
      rewrite E1 in HD
  end.
  rewrite (key_of_comps_comps C HCK) in HD.
  cbn [walk_comps] in HD. rewrite (comp_ok_nonempty p OK) in HD. cbn [negb mode_parent andb] in HD.
  unfold comp_kind in HD. rewrite (comp_ok_not_dot p OK), (comp_ok_not_dotdot p OK) in HD.
  unfold at_outside in HD. rewrite HR in HD. cbn [andb mode_create] in HD.
  rewrite L in HD. cbn [comps_done forallb negb orb andb last_slash comps_trailing] in HD.
  rewrite L0 in HD. cbn [orb] in HD. rewrite app_nil_r in HD.
  rewrite (walk_res_indep F (WalkFull true false) 39%nat true false (link_start C b) e0 (path_split (link_text b))
             _ _ _ _ lk ts fd lg) in HD.
  intros Heq. rewrite Heq in HD. cbn in HD. discriminate HD.
Qed.
