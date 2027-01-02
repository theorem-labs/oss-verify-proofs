(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem ITree RelSpec RelSpecF OpenShort Nodes Decode DecodeR NodesEvs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma openr_err_not_val : forall e fd, (1 <= e <= 4095) -> dec_open (efferr_r e) = Some (SVal fd) -> False.
Proof. intros e fd He Hd. unfold dec_open in Hd. rewrite (dec_plain_err _ [] e He) in Hd. discriminate. Time Qed.





Lemma open_fsys_kept : forall mo X A (unpin : bool),
  m_fsys (with_fds X (if unpin then with_fd_unpinned A mo else mo)) = m_fsys mo.
Proof. intros mo X A unpin. destruct unpin; reflexivity. Time Qed.

Lemma open_slot_lookup : forall mo F A ent (unpin : bool),
  fd_lookup (m_fds (with_fds (fd_insert F A ent) (if unpin then with_fd_unpinned A mo else mo))) A = Some ent.
Proof. intros. destruct unpin; rewrite m_fds_with_fds, fd_lookup_insert, bv_eqb_refl; reflexivity. Time Qed.

Lemma open_val_slot : forall (A : word) fd, dec_open (mkEffect A [] []) = Some (SVal fd) -> Z_to_bv 64 fd = A.
Proof.
  intros A fd Hd. unfold dec_open in Hd. apply dec_plain_Some in Hd as (ci & Erv & _ & Hrng).
  apply (f_equal eff_ret) in Erv. cbn [eff_ret eff0_ci] in Erv. exact (eq_sym Erv).
Time Qed.

Lemma open_ok_fd : forall mo ent (unpin : bool) rsp mo' fd,
  open_ok_rel mo ent unpin rsp mo' -> dec_open rsp = Some (SVal fd) ->
  m_fsys mo' = m_fsys mo /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None /\ fd_lookup (m_fds mo') (Z_to_bv 64 fd) = Some ent.
Proof.
  intros mo ent unpin rsp mo' fd H Hd. unfold open_ok_rel in H.
  destruct H as [(e & HIn & -> & ->) | (Hlk & -> & ->)].
  - exfalso. exact (openr_err_not_val e fd (openat_errnos_range _ HIn) Hd).
  - rewrite (open_val_slot _ _ Hd). split; [apply open_fsys_kept|]. split; [exact Hlk| apply open_slot_lookup].
Time Qed.

Lemma nstep_openr_file : forall path mo rsp mo' evs fd,
  nstep (NOpenR path) mo rsp mo' evs -> dec_open rsp = Some (SVal fd) ->
  m_fsys mo' = m_fsys mo /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None /\
  exists ent, fd_lookup (m_fds mo') (Z_to_bv 64 fd) = Some ent /\
    (forall ino off, ent = FdFile ino off -> off = Z_to_bv 64 0 /\ exists k, ores_of 0 mo path = Fs.RFound k (Fs.EFile ino)).
Proof.
  intros path mo rsp mo' evs fd [_ H] Hd.
  assert (Herr : forall e, (1 <= e <= 4095) -> rsp = efferr_r e -> False).
  { intros e He ->. exact (openr_err_not_val e fd He Hd). }
  assert (Hok : forall ent unpin, open_ok_rel mo ent unpin rsp mo' ->
            m_fsys mo' = m_fsys mo /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None /\
            fd_lookup (m_fds mo') (Z_to_bv 64 fd) = Some ent).
  { intros ent unpin Ho. exact (open_ok_fd mo ent unpin rsp mo' fd Ho Hd). }
  destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
  2:{ destruct (orel0x_short path mo rsp mo' Hs H) as [-> (e & -> & He)]. exfalso.
      apply (Herr e); [exact (orel0x_short_range e He)| reflexivity]. }
  apply orel0x_plain in H; [|exact Hne|exact Hl].
  destruct H as [(e & HIn & -> & ->) | H].
  { exfalso. apply (Herr e); [apply (oerrs_range 0 mo path e HIn) | reflexivity]. }
  change (resolved_rel mo (ores_of 0 mo path) rsp mo') in H.
  destruct (ores_of 0 mo path) as [k e| | | | | |] eqn:Eo; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    cbn [resolved_rel] in H; try contradiction;
    try (destruct H as [-> ->]; exfalso; eapply Herr; [| reflexivity]; unfold ELOOP, ENOENT, ENOTDIR; lia).
  - destruct (Hok _ _ H) as (E1 & E2 & E3). split; [exact E1|]. split; [exact E2|]. eexists; split; [exact E3|].
    intros ino' off E. injection E as <- <-. split; [reflexivity|]. exists k. reflexivity.
  - destruct (Hok _ _ H) as (E1 & E2 & E3). split; [exact E1|]. split; [exact E2|]. eexists; split; [exact E3|].
    intros ino' off E. discriminate E.
  - destruct (Hok _ _ H) as (E1 & E2 & E3). split; [exact E1|]. split; [exact E2|]. eexists; split; [exact E3|].
    intros ino' off E. discriminate E.
  - destruct (Hok _ _ H) as (E1 & E2 & E3). split; [exact E1|]. split; [exact E2|]. eexists; split; [exact E3|].
    intros ino' off E. discriminate E.
Time Qed.

Lemma firstn_add' : forall {A} n m (l : list A), firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  intros A n. induction n as [|n IH]; intros m l; [reflexivity|].
  destruct l as [|x l]; cbn; [destruct m; reflexivity|]. f_equal. apply IH.
Qed.

 
Lemma content_step : forall (D : list Z) (c : list Z) (want : nat),
  c = firstn (length c) D ->
  c ++ firstn want (skipn (length c) D) = firstn (length (c ++ firstn want (skipn (length c) D))) D.
Proof.
  intros D c want Hc.
  assert (HL : (length c <= length D)%nat).
  { rewrite Hc, length_firstn. lia. }
  rewrite Hc at 1. rewrite <- firstn_add'.
  rewrite length_app, length_firstn, length_skipn.
  destruct (Nat.le_gt_cases (length c + want) (length D)) as [Hle|Hgt].
  - f_equal. lia.
  - rewrite (firstn_all2 (n := length c + want)) by lia.
    rewrite (firstn_all2 (n := length c + Nat.min want (length D - length c))) by lia. reflexivity.
Qed.

 
Lemma content_eof : forall (D : list Z) (c : list Z) (want : nat),
  c = firstn (length c) D -> (1 <= want)%nat -> firstn want (skipn (length c) D) = [] -> c = D.
Proof.
  intros D c want Hc Hw He.
  destruct (skipn (length c) D) as [|x r] eqn:Es.
  - rewrite Hc. apply firstn_all2. pose proof (length_skipn (length c) D) as L. rewrite Es in L. cbn in L. lia.
  - destruct want as [|w]; [lia|]. cbn in He. discriminate He.
Qed.
