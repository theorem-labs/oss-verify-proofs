(* SPDX-License-Identifier: MIT *)
(** * Lib.DecodeR2 (       edition or2, lps         ): the api driver's read-only open of argv[1] (node NOpenR)
    - [nstep_dec_openr_any]: decoded with no premise on the resolution (a device answer included), in
      Lib/Decode [nstep_dec_open]'s form, for the layers that need no safety (the bound and the lockstep);
    - [minv_preserved_openr]: the model invariant is kept by every step of the node (a resolution outside the
      model has no step: [resolved_rel] is [False] there);
    - [MX_after_openr]: the run invariant [OpenSafeR.MX] is kept by the open of an argv[1] name.
    A NEW file beside Lib/DecodeR so that DecodeR's readers keep their builds. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem ITree RelSpec RelSpecF OpenShort Nodes Decode DecodeR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import OpenSafeR.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Lemma nstep_dec_openr_any : forall path mo rsp mo' evs,
  minv mo ->
  nstep (NOpenR path) mo rsp mo' evs ->
  evs = [] /\
  exists a, dec_open rsp = Some a /\
  match a with
  | SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
  | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z
      /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
      /\ exists ent (unpin : bool), mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent)
                                          (if unpin then with_fd_unpinned (Z_to_bv 64 fd) mo else mo)
  end.
Proof.
  intros path mo rsp mo' evs Hminv [-> H]. split; [reflexivity|].
  assert (Herr : forall e, (1 <= e <= 4095)%Z -> rsp = efferr_r e -> mo' = mo ->
            exists a, dec_open rsp = Some a /\
            match a with SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
            | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
                /\ exists ent (unpin : bool), mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent)
                                                    (if unpin then with_fd_unpinned (Z_to_bv 64 fd) mo else mo) end).
  { intros e He -> ->. exists (SErr e). split; [apply (dec_plain_err _ []); exact He| auto]. }
  assert (Hok : forall ent unpin, open_ok_rel mo ent unpin rsp mo' ->
            exists a, dec_open rsp = Some a /\
            match a with SErr e => mo' = mo /\ (1 <= e <= 4095)%Z
            | SVal fd => Z_to_bv 64 fd = alloc_fd (m_fds mo) /\ (3 <= fd <= 4096)%Z /\ fd_lookup (m_fds mo) (Z_to_bv 64 fd) = None
                /\ exists ent (unpin : bool), mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd) ent)
                                                    (if unpin then with_fd_unpinned (Z_to_bv 64 fd) mo else mo) end).
  { intros ent unpin [(e & HIn & -> & ->) | (Hlk & -> & ->)].
    - apply (Herr e); [apply openat_errnos_range; exact HIn | reflexivity | reflexivity].
    - pose proof (alloc_fd_range mo Hminv Hlk) as Hr.
      exists (SVal (bv_unsigned (alloc_fd (m_fds mo)))). split.
      + unfold dec_open. rewrite <- (Z_to_bv_bv_unsigned (alloc_fd (m_fds mo))) at 1.
        apply (dec_plain_val _ []); [lia|]. apply andb_true_intro; split; apply Z.leb_le; lia.
      + rewrite Z_to_bv_bv_unsigned. split; [reflexivity|]. split; [lia|]. split; [exact Hlk|].
        exists ent, unpin. reflexivity. }
  destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
  2:{ destruct (orel0x_short path mo rsp mo' Hs H) as [-> (e & -> & He)].
      apply (Herr e); [exact (orel0x_short_range e He)| reflexivity| reflexivity]. }
  apply orel0x_plain in H; [|exact Hne|exact Hl].
  destruct H as [(e & HIn & -> & ->) | H].
  { apply (Herr e); [apply (oerrs_range 0 mo path e HIn) | reflexivity | reflexivity]. }
  change (resolved_rel mo (ores_of 0 mo path) rsp mo') in H.
  revert H. destruct (ores_of 0 mo path) as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    cbn [resolved_rel]; intros H; try contradiction.
  all: first
    [ exact (Hok _ _ H)
    | destruct H as [-> ->]; eapply Herr; [| reflexivity | reflexivity]; unfold ELOOP, ENOENT, ENOTDIR; lia ].
Qed.

Lemma minv_preserved_openr : forall path mo eff mo' evs,
  minv mo -> m_halted mo = None -> nstep (NOpenR path) mo eff mo' evs -> m_halted mo' = None /\ minv mo'.
Proof.
  intros path mo eff mo' evs Hmi Hh Hst.
  destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
  2:{ apply (minv_preserved_gen (NOpenR path) mo eff mo' evs Hmi Hh I); [| exact Hst].
      intros p E Hne' Hl'. injection E as <-. destruct Hs as [Hs|Hs]; [congruence| lia]. }
  destruct (ores_of 0 mo path) as [k e| | | | | |] eqn:Er.
  all: try (apply (minv_preserved_gen (NOpenR path) mo eff mo' evs Hmi Hh I); [| exact Hst];
            intros p E _ _; injection E as <-; rewrite Er; exact I).
  all: destruct Hst as [_ H]; apply orel0x_plain in H; [|exact Hne|exact Hl];
       destruct H as [(e & _ & _ & ->) | H]; [split; assumption|];
       change (resolved_rel mo (ores_of 0 mo path) eff mo') in H; rewrite Er in H; destruct H.
Qed.

Lemma MX_after_openr : forall path mo rsp mo' evs,
  minv mo -> MX mo -> argok path -> nstep (NOpenR path) mo rsp mo' evs -> MX mo'.
Proof.
  intros path mo rsp mo' evs Hmi HM Hok Hst.
  destruct (nstep_dec_openr path mo rsp mo' evs Hmi (fun Hne _ => ores_safe_argok mo path HM Hok Hne) Hst)
    as (_ & a & _ & Ha).
  destruct a as [e|fd]; [destruct Ha as [-> _]; exact HM|].
  destruct Ha as (_ & _ & _ & ent & Hent & ->).
  apply MX_with_fds; [| exact HM]. apply no_dev_fds_insert; [exact (proj2 HM)|].
  destruct (ores_of 0 mo path) as [k e| | | | | |]; cbn in Hent; try contradiction.
  destruct e as [ino| |d|b]; try contradiction; subst ent; exact I.
Qed.
