(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-11: a walk that never leaves the model, under the two launch clauses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RelSpec RelSpecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

 
Definition nps (c : path) : bool := negb (path_eqb c proc_comp || path_eqb c sys_comp).

 
Definition cwd_off_rootb (c : path) : bool := negb (path_eqb c root).

 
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

 
Lemma noslash_procfd : forall p, path_has_slash p = false -> proc_self_fd p = None.
Proof.
  intros [|b r] H; [reflexivity|]. unfold path_has_slash in H. cbn [existsb] in H.
  apply orb_false_iff in H as [Hb _].
  unfold proc_self_fd, proc_self_fd_prefix. cbn [path_strip_prefix].
  destruct (bv_eqb (Z_to_bv 8 47) b) eqn:E; [|reflexivity].
  apply bv_eqb_eq in E. subst b. unfold slash_byte in Hb. rewrite bv_eqb_refl in Hb. discriminate Hb.
Qed.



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
