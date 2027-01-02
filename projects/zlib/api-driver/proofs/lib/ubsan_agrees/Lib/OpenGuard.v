(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)

(** Domain facts of the #2049 file model for a one-component name and for fstat on an opened descriptor:
    the walk of such a name ends in a found, missing or absent entry, the name is not a /proc/self/fd
    name, and fstat on an opened kind with a usable stat pin is modeled. *)
From Stdlib Require Import List ZArith Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Stat.
Import ListNotations.

Definition local_result (r : Resolved) : Prop := match r with
  | RFound _ _ | RMissing _ _ | RAbsent _ => True | _ => False end.

Lemma one_component_local fs cwd p :
  p <> [] -> (forall b, In b p -> bv_eqb b path_slash_byte = false) -> at_outside cwd p = false ->
  fs_lookup fs cwd = Some EDir ->
  local_result (wr_res (resolve_res (WalkFull false false) fs cwd p)).
Proof.
  intros Non NoSlash Local D.
  assert (Start : resolve_start cwd p = cwd).
  { destruct p as [|b rest]; [contradiction|]. unfold resolve_start,path_absolute.
    rewrite (NoSlash b (or_introl eq_refl)). reflexivity. }
  assert (Split : path_split p = [p]).
  { unfold path_split. pose proof (path_split_aux_app_noslash p [] [] NoSlash) as E.
    rewrite !app_nil_r in E. rewrite E. cbn [path_split_aux]. rewrite rev_involutive. reflexivity. }
  assert (NE : comp_nonempty p = true) by (destruct p; [contradiction|reflexivity]).
  unfold resolve_res,walk_from. rewrite Start,D,walk_unfold,Split. cbn [walk_comps]. rewrite NE.
  destruct (comp_kind p); cbn [mode_parent mode_follow mode_dir mode_create walk_comps] in *;
    rewrite ?Local; cbn [negb andb orb];
    repeat match goal with |- context [fs_lookup ?s ?k] => destruct (fs_lookup s k) as [[?| |?|?]|] end;
    exact I.
Qed.

Lemma no_slash_procfd p :
  p <> [] -> (forall b, In b p -> bv_eqb b path_slash_byte = false) -> proc_self_fd p = None.
Proof.
  intros Non NoSlash. destruct p as [|b rest]; [contradiction|].
  assert (H : bv_eqb path_slash_byte b = false).
  { destruct (bv_eqb path_slash_byte b) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst b.
    specialize (NoSlash _ (or_introl eq_refl)). rewrite bv_eqb_refl in NoSlash. discriminate. }
  unfold proc_self_fd. cbn [proc_self_fd_prefix path_strip_prefix].
  change (bv_eqb (Z_to_bv 8 47) b = false) in H. rewrite H. reflexivity.
Qed.

Definition dev_stat_id m fd d path := if dev_sole_node (m_fs m) d path then IdDev path else IdDevFd fd d.

Definition open_pin m fd e : option (StatId * (list byte -> bool)) := match e with
 | FdFile ino _ => Some (IdIno ino,stat_reg_fixed) | FdDir path => Some (IdDir path,stat_dir_fixed)
 | FdDevNull _ _ => Some (dev_stat_id m fd DevNull devnull_path,stat_devnull_ok)
 | FdUrandom _ _ => Some (dev_stat_id m fd DevUrandom urandom_path,stat_urandom_ok) | _ => None end.

Definition usable_stat_pin m id ok := forall sp, statpin_lookup (m_statpins m) id = Some sp ->
  (stat_buf_wf (sp_bytes sp) && ok (sp_bytes sp))%bool = true.

(** fstat on an opened kind, with an accessible and writable destination and a usable pin, is modeled,
    and every answer delivers well-formed stat bytes. *)
Theorem mapped_stat_in_domain i m e id ok bytes :
  let fd := fd32 (in_arg i 0) in let buf := in_arg i 1 in
  bv_unsigned (in_sysno i) = 80%Z -> fd_lookup (m_fds m) fd = Some e -> open_pin m fd e = Some (id,ok) ->
  access_okb buf STAT_SIZE = true -> read_bytes_map (in_wmem i) buf (Z_to_bv 64 STAT_SIZE) = Some bytes ->
  usable_stat_pin m id ok -> ~ syscall_spec i m Unmodeled /\
  forall eff m' es, syscall_spec i m (Ok eff m' es) ->
    exists bs, es = [] /\ eff = mkEffect (Z_to_bv 64 0) [(buf,bs)] [] /\ stat_buf_wf bs = true.
Proof.
  intros fd buf Nr Fd Pin Access Read Usable.
  assert (Spec : forall o, syscall_spec i m o <-> fstat_spec fd buf i m o).
  { intro o. unfold syscall_spec,dispatch. rewrite Nr. reflexivity. }
  Local Tactic Notation "reduce_check" hyp(H) hyp(Fd) hyp(e) hyp(Pin) hyp(Usable) hyp(Access) hyp(Read) :=
    unfold check_fstat in H; rewrite Fd in H; destruct e; cbn [open_pin] in Pin; try discriminate;
    injection Pin as <- <-;
    unfold check_fstat_file,check_fstat_dir,check_fstat_devnull,check_fstat_urandom,check_fstat_devfd in H;
    unfold dev_stat_id in Usable;
    repeat match type of H with context [if dev_sole_node ?fs ?d ?k then _ else _] => destruct (dev_sole_node fs d k) eqn:? end;
    unfold check_fstat_chrdev,check_fstat_pinned in H;
    rewrite Access,Read in H; cbn [negb] in H;
    match type of H with context [statpin_lookup ?pins ?id] => destruct (statpin_lookup pins id) eqn:? end;
    try match goal with F : statpin_lookup _ _ = Some ?q |- _ => rewrite (Usable q F) in H; cbn [negb] in H end.
  split.
  - intro Out. apply Spec in Out. pose proof (check_fstat_complete_unmodeled i fd buf m (mkEffect (Z_to_bv 64 0) [] []) Out) as H.
    reduce_check H Fd e Pin Usable Access Read; eapply check_fstat_deliver_gen_no_unmodeled; exact H.
  - intros eff m' es Out. apply Spec in Out. apply check_fstat_complete_ok in Out.
    reduce_check Out Fd e Pin Usable Access Read; apply check_fstat_deliver_gen_ok in Out as (bs & -> & -> & W & _); exists bs; auto.
Qed.
