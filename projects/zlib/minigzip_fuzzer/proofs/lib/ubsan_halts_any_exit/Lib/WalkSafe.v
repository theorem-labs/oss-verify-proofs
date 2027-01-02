(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: a walk that never leaves the model, under the two launch clauses. *)

(** * WalkSafe: no walk ends in [ROutside] (or, outside the parent and create modes, in [RParent]) when the
    working folder is not the root and no link body has a component "proc" or "sys".

    The two booleans [cwd_off_rootb] and [links_off_proc_sysb] carry the names and the meaning of the two
    launch clauses #2049 will add at the end of [Run.valid_image] (the working folder is not "/"; no link of
    the starting image has a body with a component "proc" or "sys").  They are LOCAL definitions until the real
    ones land; every lemma here takes them as hypotheses only.           e2: the third launch clause (team-lead
    07:28Z: no starting symbolic link resolves, after following, to a device entry) is the LOCAL boolean
    [links_off_devb], with its read-backs [links_off_dev_lookup] / [links_off_dev_res]; no walk lemma here uses it.

    - [walk_comps_ok] / [walk_ok]: the invariant "every component still to walk is neither proc nor sys, or the
      walk stands off the root and only the first component may be one" is kept by every step, and a lookup of
      proc or sys at the root (the only way to [ROutside]) needs its failure.
    - [resolve_ok]: from a working folder off the root, a pathname of one component resolves to a modeled
      outcome ([RelSpec.res_modeled]).
    - [ores_plain_modeled]: the hub's read-word outcome of a plain name is modeled. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import RelSpec RelSpecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

(** A component that is neither "proc" nor "sys". *)
Definition nps (c : path) : bool := negb (path_eqb c proc_comp || path_eqb c sys_comp).

(** LOCAL launch clause 1: the working folder is not the root. *)
Definition cwd_off_rootb (c : path) : bool := negb (path_eqb c root).

(** LOCAL launch clause 2: no link of the image has a body with a component "proc" or "sys". *)
Definition links_off_proc_sysb (fs : Fs.Fs) : bool :=
  forallb (fun ke => match snd ke with ELink b => forallb nps (path_split (link_text b)) | _ => true end)
          (fs_tree fs).

Lemma links_off_lookup : forall fs k b,
  links_off_proc_sysb fs = true -> fs_lookup fs k = Some (ELink b) -> forallb nps (path_split (link_text b)) = true.
Proof.
  intros fs k b H Hk. unfold links_off_proc_sysb in H. unfold fs_lookup in Hk.
  induction (fs_tree fs) as [|[q e] t IH]; cbn [tree_lookup] in Hk; [discriminate Hk|].
  cbn [forallb] in H. apply andb_true_iff in H as [H1 H2].
  destruct (path_eqb k q); [injection Hk as ->; exact H1| exact (IH H2 Hk)].
Qed.

(** LOCAL launch clause 3 (         e2; team-lead 07:28Z, from OSSV-286's architect 07:20Z): no symbolic link of
    the starting image resolves, after following, to a device entry.  "Following" is the walk an open does from the
    root on the link's own key, in both following modes of the harness's opens: [WalkFull true false] (an O_RDONLY
    open) and [WalkCreate true] (a create without O_EXCL), [Sys.Fs.Open.open_walk_mode].  Like the two clauses above
    it is a LOCAL definition until #2049's own clause lands; a lemma takes it as a hypothesis only. *)
Definition link_dev_modes : list WalkMode := [WalkFull true false; WalkCreate true].

(** The walk of [k] from the root in mode [md] ends at a device entry. *)
Definition walks_to_devb (md : WalkMode) (fs : Fs.Fs) (k : path) : bool :=
  match wr_res (resolve_res md fs root k) with
  | RFound _ (EDev _) => true
  | _ => false
  end.

Definition links_off_devb (fs : Fs.Fs) : bool :=
  forallb (fun ke => match snd ke with
                     | ELink _ => forallb (fun md => negb (walks_to_devb md fs (fst ke))) link_dev_modes
                     | _ => true
                     end)
          (fs_tree fs).

(** The read-back: a link of such an image, followed in either mode, does not end at a device. *)
Lemma links_off_dev_lookup : forall fs k b md,
  links_off_devb fs = true -> fs_lookup fs k = Some (ELink b) -> In md link_dev_modes ->
  walks_to_devb md fs k = false.
Proof.
  intros fs k b md H Hk Hm. unfold links_off_devb in H. unfold fs_lookup in Hk.
  induction (fs_tree fs) as [|[q e] t IH]; cbn [tree_lookup] in Hk; [discriminate Hk|].
  cbn [forallb] in H. apply andb_true_iff in H as [H1 H2].
  destruct (path_eqb k q) eqn:Ekq; [| exact (IH H2 Hk)].
  injection Hk as ->. apply path_eqb_eq in Ekq. subst q.
  change (forallb (fun md0 => negb (walks_to_devb md0 fs k)) link_dev_modes = true) in H1.
  rewrite forallb_forall in H1. apply negb_true_iff. exact (H1 md Hm).
Qed.

Lemma links_off_dev_res : forall fs k b md k' dk,
  links_off_devb fs = true -> fs_lookup fs k = Some (ELink b) -> In md link_dev_modes ->
  wr_res (resolve_res md fs root k) <> RFound k' (EDev dk).
Proof.
  intros fs k b md k' dk H Hk Hm E.
  pose proof (links_off_dev_lookup fs k b md H Hk Hm) as F. unfold walks_to_devb in F. rewrite E in F.
  discriminate F.
Qed.

(** The walk's invariant on the key it stands on and the components still to walk. *)
Definition winv (k : path) (cs : list path) : Prop :=
  forallb nps cs = true \/ (path_eqb k root = false /\ forallb nps (tl cs) = true).

Lemma winv_rest : forall k c r, winv k (c :: r) -> forallb nps r = true.
Proof.
  intros k c r [H | [_ H]]; [cbn [forallb] in H; apply andb_true_iff in H as [_ H]|]; exact H.
Qed.

Lemma winv_tail : forall k k' c r, winv k (c :: r) -> winv k' r.
Proof. intros k k' c r H. left. exact (winv_rest _ _ _ H). Qed.

Lemma winv_outside : forall k c r, winv k (c :: r) -> at_outside k c = false.
Proof.
  intros k c r [H | [Hk _]]; unfold at_outside.
  - cbn [forallb] in H. apply andb_true_iff in H as [H _]. unfold nps in H.
    destruct (path_eqb c proc_comp || path_eqb c sys_comp); [discriminate H|]. apply andb_false_r.
  - rewrite Hk. reflexivity.
Qed.

Section WalkSafe.
Variable fs : Fs.Fs.
Variable md : WalkMode.
Hypothesis Hmp : mode_parent md = false.
Hypothesis Hmc : mode_create md = false.
Hypothesis Hlinks : links_off_proc_sysb fs = true.

Definition next_ok (next : option FollowK) : Prop :=
  match next with
  | None => True
  | Some go => forall f d k e cs lk ts lg, forallb nps cs = true -> res_modeled (wr_res (go f d k e cs lk ts lg))
  end.

Lemma walk_comps_ok : forall cs fd next f d k e lk ts lg,
  winv k cs -> next_ok next -> res_modeled (wr_res (walk_comps fs md fd next f d k e cs lk ts lg)).
Proof.
  induction cs as [|c r IH]; intros fd next f d k e lk ts lg HI Hn; cbn [walk_comps].
  - rewrite Hmp. cbn [wr_res]. destruct e; try destruct d; exact I.
  - destruct (negb (comp_nonempty c)); [apply IH; [eapply winv_tail; exact HI| exact Hn]|].
    destruct e; try exact I.
    rewrite Hmp. cbn [andb].
    destruct (comp_kind c).
    all: try (apply IH; [eapply winv_tail; exact HI| exact Hn]).
    all: try (destruct (fs_lookup fs (path_parent k)) as [e'|];
              [apply IH; [eapply winv_tail; exact HI| exact Hn] | exact I]).
    all: rewrite (winv_outside _ _ _ HI), Hmc; cbn [andb].
    all: destruct (fs_lookup fs (child_key k c)) as [[i| |dk|b]|] eqn:Hc;
      try (apply IH; [eapply winv_tail; exact HI| exact Hn]);
      try (destruct (comps_done r); exact I).
    all: destruct (negb (comps_done r) || (f || last_slash r));
      [| apply IH; [eapply winv_tail; exact HI| exact Hn]].
    all: destruct next as [go|]; [|exact I].
    all: destruct (fs_lookup fs (link_start k b)) as [e0|]; [|exact I].
    all: apply Hn; rewrite forallb_app; apply andb_true_intro; split;
      [ exact (links_off_lookup fs _ b Hlinks Hc)
      | exact (winv_rest _ _ _ HI) ].
Qed.

Lemma walk_ok : forall n f d k e cs lk ts fd lg,
  winv k cs -> res_modeled (wr_res (walk fs md n f d k e cs lk ts fd lg)).
Proof.
  induction n as [|n IH]; intros f d k e cs lk ts fd lg HI; rewrite walk_unfold; apply walk_comps_ok; try exact HI.
  - exact I.
  - intros f' d' k' e' cs' lk' ts' lg' Hcs. apply IH. left. exact Hcs.
Qed.

End WalkSafe.

(** From a working folder off the root, a one-component pathname resolves to a modeled outcome. *)
Lemma resolve_ok : forall md fs cwd p,
  mode_parent md = false -> mode_create md = false ->
  cwd_off_rootb cwd = true -> links_off_proc_sysb fs = true ->
  resolve_start cwd p = cwd -> path_split p = [p] ->
  res_modeled (wr_res (resolve_res md fs cwd p)).
Proof.
  intros md fs cwd p Hmp Hmc Hcwd Hl Hs Hp. unfold resolve_res, walk_from. rewrite Hs.
  destruct (fs_lookup fs cwd) as [e|]; [|exact I].
  apply walk_ok; [exact Hmp| exact Hmc| exact Hl|]. rewrite Hp. right.
  split; [unfold cwd_off_rootb in Hcwd; destruct (path_eqb cwd root); [discriminate Hcwd| reflexivity]| reflexivity].
Qed.

(** The hub's read-word open outcome ([RelSpecF.ores_of] at word 0) of a plain name is modeled, from a working
    folder off the root on an image whose links avoid proc and sys. *)
Lemma ores_plain_modeled : forall mo p,
  cwd_off_rootb (m_cwd mo) = true -> links_off_proc_sysb (m_fs mo) = true -> comp_ok p = true ->
  res_modeled (ores_of 0 mo p).
Proof.
  intros mo p Hcwd Hl Hp. unfold ores_of.
  assert (Hs : resolve_start (m_cwd mo) p = m_cwd mo).
  { destruct p as [|b r]; [discriminate (comp_ok_nonempty _ Hp)|]. unfold resolve_start, path_absolute.
    now rewrite (comp_ok_not_slash_head _ b r Hp eq_refl). }
  apply resolve_ok; [reflexivity| reflexivity| exact Hcwd| exact Hl| exact Hs| exact (path_split_plain p Hp)].
Qed.

(**          h1: any name with no slash, not only a [comp_ok] one ("." included, and names of any length). *)
Lemma noslash_split : forall p, path_has_slash p = false -> path_split p = [p].
Proof.
  intros p H. unfold path_split.
  assert (Hns : forall b, In b p -> bv_eqb b path_slash_byte = false).
  { intros b Hb. destruct (bv_eqb b path_slash_byte) eqn:E; [|reflexivity]. exfalso.
    assert (Hx : existsb (fun c => bv_eqb c slash_byte) p = true)
      by (apply existsb_exists; exists b; split; [exact Hb| exact E]).
    unfold path_has_slash in H. congruence. }
  assert (H2 := path_split_aux_app_noslash p [] [] Hns).
  rewrite !app_nil_r in H2. rewrite H2. cbn [path_split_aux]. rewrite rev_involutive. reflexivity.
Qed.

(** A name with no slash is no /proc/self/fd name. *)
Lemma noslash_procfd : forall p, path_has_slash p = false -> proc_self_fd p = None.
Proof.
  intros [|b r] H; [reflexivity|]. unfold path_has_slash in H. cbn [existsb] in H.
  apply orb_false_iff in H as [Hb _].
  unfold proc_self_fd, proc_self_fd_prefix. cbn [path_strip_prefix].
  destruct (bv_eqb (Z_to_bv 8 47) b) eqn:E; [|reflexivity].
  apply bv_eqb_eq in E. subst b. unfold slash_byte in Hb. rewrite bv_eqb_refl in Hb. discriminate Hb.
Qed.

(** The hub's read-word open outcome of a nonempty name with no slash is modeled, from a working folder off the
    root on an image whose links avoid proc and sys (the two launch clauses, as lemma hypotheses). *)
Lemma ores_noslash_modeled : forall mo p,
  cwd_off_rootb (m_cwd mo) = true -> links_off_proc_sysb (m_fs mo) = true -> p <> [] -> path_has_slash p = false ->
  res_modeled (ores_of 0 mo p).
Proof.
  intros mo p Hcwd Hl Hne Hp. unfold ores_of.
  assert (Hs : resolve_start (m_cwd mo) p = m_cwd mo).
  { destruct p as [|b r]; [congruence|]. unfold resolve_start. cbn [path_absolute].
    unfold path_has_slash in Hp. cbn [existsb] in Hp. apply orb_false_iff in Hp as [Hb _].
    replace (bv_eqb b path_slash_byte) with false by (symmetry; exact Hb). reflexivity. }
  apply resolve_ok; [reflexivity| reflexivity| exact Hcwd| exact Hl| exact Hs| exact (noslash_split p Hp)].
Qed.
