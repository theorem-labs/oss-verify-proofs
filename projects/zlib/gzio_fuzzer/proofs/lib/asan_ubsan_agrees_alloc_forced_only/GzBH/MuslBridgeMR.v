(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Lib.MState Lib.Mem Lib.ITree Lib.Nodes Lib.Decode Lib.RzCPS Lib.NodesA Lib.RelSpec Lib.RelSpecF Lib.ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import FO.FOCore FO.FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout B.RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioNodesFO GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzA.NodeObs GzB.GzContractsB GzB.WalkB GzA.RzCPSI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.TrapK GzBH.TrapKR GzBH.MuslBridgeMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma openN_eqv : forall tail ms mo p o,
  open_at bsegs p ms -> bv_unsigned (areg ms 11) + Z.of_nat (length p) < TASK_SIZE ->
  syscall_spec (sys_input (bsegs ++ tail) (set_rom (PropExec.seg_rom (bsegs ++ tail)) ms) (Z_to_bv 64 56)) mo o
  <-> syscall_spec (sys_input bsegs ms (Z_to_bv 64 56)) mo o.
Proof.
  intros tail ms mo p o Hat Hts.
  pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hsl & Hdd & Hrom & Hp).
  pose proof (conj Hsvc (conj Ha0 (conj Hfl (conj Hnz (conj Hsl (conj Hdd
                (conj (eq_refl (PropExec.seg_rom (bsegs ++ tail))) (bytes_at_app_tail bsegs tail _ _ _ Hp))))))))
    as Hat2.
  pose proof (open_charN_g (bsegs ++ tail) (set_rom (PropExec.seg_rom (bsegs ++ tail)) ms) mo p Hat2 Hts o) as E1.
  pose proof (open_charN_g bsegs ms mo p Hat Hts o) as E2.
  rewrite (open_reads_tail bsegs tail ms p (Z_to_bv 64 56) Hnz Hrom Hp) in E1.
  exact (iff_trans E1 (iff_sym E2)).
Qed.

Lemma fcntlN_eqv : forall tail ms mo fd o,
  at_node bsegs (NFcntl fd) ms ->
  syscall_spec (sys_input (bsegs ++ tail) (set_rom (PropExec.seg_rom (bsegs ++ tail)) ms) (Z_to_bv 64 25)) mo o
  <-> syscall_spec (sys_input bsegs ms (Z_to_bv 64 25)) mo o.
Proof.
  intros tail ms mo fd o Hat.
  pose proof Hat as (Hsvc & Hfd & Ha0 & Ha1).
  pose proof (fcntl_charN_g (bsegs ++ tail) (set_rom (PropExec.seg_rom (bsegs ++ tail)) ms) mo fd
                (conj Hsvc (conj Hfd (conj Ha0 Ha1))) o) as E1.
  pose proof (fcntl_charN_g bsegs ms mo fd Hat o) as E2.
  exact (iff_trans E1 (iff_sym E2)).
Qed.

Section TrapMR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** The facts every branch needs: the trap's model is the pinned one up to [obsF], the answers are lps's. *)
Local Ltac trap_setup Hc HH Hmc HPm HAR Hob :=
  pose proof (AST_off bsegs SEGTOP_A D_defs.asegs_below _ _ _ _ Hc) as HH; cbn [cfg_model] in HH;
  pose proof Hc as (Hmc & HPm & (HAR & _ & Hob) & _); cbn [cfg_ms cfg_model] in *.

(** openat at a read word, at a refusable node (an existing name or "." with a free descriptor), from a pinned AST
    state: the refused answers and the others, one continuation each. *)
Lemma trap_openMR : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NOpen p) msT -> nsafe (NOpen p) mo0 -> fs_refusable (NOpen p) mo0 = true ->
  cps2 bsegs (eq ct) (trap_br RT Σ (NOpen p) mo0 msT true) (trap_br RT Σ (NOpen p) mo0 msT false).
Proof.
  intros Σ PMc mo0 msT [ms mo] p Hc Hat Hsafe Hrf0.
  trap_setup Hc HH Hmc HPm HAR Hob.
  rewrite HPm in Hat.
  pose proof (open_at_of_node p _ mo0 Hat Hsafe) as Hat0.
  destruct (open_at_transfer bsegs _ ms p HH Hat0) as [Hat' Hvis].
  pose proof Hat' as (Hsvc & _).
  assert (Hsafe' : nsafe (NOpen p) mo) by exact Hsafe.
  assert (Hrf : fs_refusable (NOpen p) mo = true)
    by (rewrite <- (fs_refusable_obsF _ mo0 mo Hob); exact Hrf0).
  pose proof (open_charN ms mo p Hat' ltac:(eapply open_at_below; [exact Hat'| exact Hvis])) as Hch.
  set (i := sys_input bsegs ms (Z_to_bv 64 56)) in *.
  set (R := open_reads i (areg ms 11)) in *.
  (* every answer: a plain return with no event, at the model's fd table only *)
  assert (Hshape : forall e m' ev, syscall_spec i mo (Ok e m' ev) ->
            ev = [] /\ (exists r, e = with_copyins R (mkEffect r [] [])) /\ vm_same mo m'
            /\ (m' = mo \/ exists fds, m' = with_fds fds mo) /\ nstep (NOpen p) mo (strip e) m' []).
  { intros e m' ev Hs. apply Hch in Hs. destruct Hs as (core & m'' & Hn & Ho).
    apply Ok_inj in Ho as (-> & <- & ->).
    destruct (open_nstep_shape _ _ _ _ Hn) as ((r & ->) & Hvm & Hm').
    split; [reflexivity|]. split; [exists r; reflexivity|]. split; [exact Hvm|]. split; [exact Hm'|].
    rewrite strip_with_copyins, strip_mkEffect. exact Hn. }
  (* a node step at the trap's model is an answer, with the step's response once stripped *)
  assert (Hans : forall rsp m' evs, nstep (NOpen p) mo rsp m' evs ->
            syscall_spec i mo (Ok (with_copyins R rsp) m' []) /\ evs = [] /\ strip (with_copyins R rsp) = rsp).
  { intros rsp m' evs H2. pose proof H2 as H2'. cbn [nstep] in H2'. destruct H2' as [-> _].
    destruct (open_nstep_shape _ _ _ _ H2) as ((r & ->) & _).
    split; [apply Hch; exists (mkEffect r [] []), m'; split; [exact H2 | reflexivity]|].
    split; [reflexivity | rewrite strip_with_copyins; apply strip_mkEffect]. }
  (* a refused answer and an unrefused one *)
  destruct (refused_exists (NOpen p) mo Hrf) as (rsp1 & m1 & evs1 & Hn1 & Hr1).
  destruct (unrefused_exists (NOpen p) mo eq_refl Hsafe') as (rsp2 & m2 & evs2 & Hn2 & Hr2).
  destruct (Hans _ _ _ Hn1) as (Hs1 & _ & Hst1).
  destruct (Hans _ _ _ Hn2) as (Hs2 & _ & Hst2).
  set (cls := fun k : ans ms mo (Z_to_bv 64 56) => refused (NOpen p) mo (strip (fst (proj1_sig k)))).
  set (K := fun (k : ans ms mo (Z_to_bv 64 56)) (ms' : machine_state) => nretA msT (fst (proj1_sig k)) = ms').
  set (KM := fun (k : ans ms mo (Z_to_bv 64 56)) (mo' : Model) =>
               ARTM RT Σ mo' /\ obsF (snd (proj1_sig k)) mo').
  eapply cps2_post.
  { apply (ast_trapB_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             (ans ms mo (Z_to_bv 64 56)) cls (exist _ (with_copyins R rsp1, m1) Hs1)
             (exist _ (with_copyins R rsp2, m2) Hs2) K KM ms mo (Z_to_bv 64 56)
             (fun k => fst (proj1_sig k)) (fun k => snd (proj1_sig k))).
    - unfold cls. cbn [proj1_sig fst]. rewrite Hst1. exact Hr1.
    - unfold cls. cbn [proj1_sig fst]. rewrite Hst2. exact Hr2.
    - exact Hc.
    - exact Hsvc.
    - intros tail Htl o.
      exact (openN_eqv tail ms mo p o Hat' ltac:(eapply open_at_below; [exact Hat'| exact Hvis])).
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros [[e m'] Hs]. exact Hs.
    - intros r Hr. destruct r as [e m' ev|].
      + pose proof (Hshape _ _ _ Hr) as (-> & _). exists (exist _ (e, m') Hr). reflexivity.
      + exfalso. apply Hch in Hr. destruct Hr as (core & m' & _ & Ho). discriminate Ho.
    - intros [[e m'] Hs]. exact (proj1 (proj2 (proj2 (Hshape _ _ _ Hs)))).
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      apply io_eff_copyins, io_eff_mkEffect.
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
      rewrite !app_nil_r. exact (open_reads_avoid bsegs _ ms p Hat' Hvis).
    - intros k. unfold K. rewrite HPm. reflexivity.
    - intros [[e m'] Hs]. unfold KM. cbn [proj1_sig fst snd] in *.
      destruct (Hshape _ _ _ Hs) as (_ & _ & _ & [-> | (fds & ->)] & _).
      + split; [exact HAR| split; reflexivity].
      + split; [apply (af_with_fds RT AF); exact HAR| split; reflexivity].
    - intros k. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds (snd (proj1_sig k)) = fds /\ m_fs (snd (proj1_sig k)) = fs)).
    - intros k. apply no_spurious_sysno. vm_compute. intuition congruence. }
  (* each branch: the step at the trap's model, then at the pinned one *)
  all: intros c' (k & Hck & Hk); destruct k as [[e m'] Hs]; unfold cls in Hck; cbn [proj1_sig fst snd] in *.
  all: destruct (Hshape _ _ _ Hs) as (_ & _ & _ & _ & Hb).
  all: assert (Hst : nstepF (NOpen p) mo (strip e) m' []) by (split; [reflexivity | exact Hb]).
  all: destruct (nstepF_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1' & Ho1).
  all: unfold trap_br; exists e, mo1; split; [exact (conj (proj1 Hst1') (conj (proj2 Hst1') Hsafe))|].
  all: split; [rewrite (refused_obsF _ mo0 mo _ Hob); exact Hck|].
  all: destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  all: split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  all: split; [exact Hmc'|]; split; [exact HPm'|]; split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

(** The same openat at a node that is not refusable: one continuation for every answer (none refused). *)
Lemma trap_openMR0 : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NOpen p) msT -> nsafe (NOpen p) mo0 -> fs_refusable (NOpen p) mo0 = false ->
  cps bsegs (eq ct) (trap_br RT Σ (NOpen p) mo0 msT false).
Proof.
  intros Σ PMc mo0 msT [ms mo] p Hc Hat Hsafe Hrf0.
  trap_setup Hc HH Hmc HPm HAR Hob.
  rewrite HPm in Hat.
  pose proof (open_at_of_node p _ mo0 Hat Hsafe) as Hat0.
  destruct (open_at_transfer bsegs _ ms p HH Hat0) as [Hat' Hvis].
  pose proof Hat' as (Hsvc & _).
  assert (Hsafe' : nsafe (NOpen p) mo) by exact Hsafe.
  pose proof (open_charN ms mo p Hat' ltac:(eapply open_at_below; [exact Hat'| exact Hvis])) as Hch.
  set (i := sys_input bsegs ms (Z_to_bv 64 56)) in *.
  set (R := open_reads i (areg ms 11)) in *.
  assert (Hshape : forall e m' ev, syscall_spec i mo (Ok e m' ev) ->
            ev = [] /\ (exists r, e = with_copyins R (mkEffect r [] [])) /\ vm_same mo m'
            /\ (m' = mo \/ exists fds, m' = with_fds fds mo) /\ nstep (NOpen p) mo (strip e) m' []).
  { intros e m' ev Hs. apply Hch in Hs. destruct Hs as (core & m'' & Hn & Ho).
    apply Ok_inj in Ho as (-> & <- & ->).
    destruct (open_nstep_shape _ _ _ _ Hn) as ((r & ->) & Hvm & Hm').
    split; [reflexivity|]. split; [exists r; reflexivity|]. split; [exact Hvm|]. split; [exact Hm'|].
    rewrite strip_with_copyins, strip_mkEffect. exact Hn. }
  (* an answer: lps's unrefused step at the trap's model *)
  destruct (unrefused_exists (NOpen p) mo eq_refl Hsafe') as (rsp2 & m2 & evs2 & Hn2 & _).
  pose proof Hn2 as Hn2'. cbn [nstep] in Hn2'. destruct Hn2' as [-> _].
  destruct (open_nstep_shape _ _ _ _ Hn2) as ((r2 & ->) & _).
  assert (Hs2 : syscall_spec i mo (Ok (with_copyins R (mkEffect r2 [] [])) m2 [])).
  { apply Hch. exists (mkEffect r2 [] []), m2. split; [exact Hn2 | reflexivity]. }
  set (K := fun (k : ans ms mo (Z_to_bv 64 56)) (ms' : machine_state) => nretA msT (fst (proj1_sig k)) = ms').
  set (KM := fun (k : ans ms mo (Z_to_bv 64 56)) (mo' : Model) =>
               ARTM RT Σ mo' /\ obsF (snd (proj1_sig k)) mo').
  eapply cps_seq.
  { apply (ast_trapA_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             (ans ms mo (Z_to_bv 64 56)) (exist _ (with_copyins R (mkEffect r2 [] []), m2) Hs2) K KM ms mo
             (Z_to_bv 64 56) (fun k => fst (proj1_sig k)) (fun k => snd (proj1_sig k)) Hc Hsvc).
    - intros tail Htl o.
      exact (openN_eqv tail ms mo p o Hat' ltac:(eapply open_at_below; [exact Hat'| exact Hvis])).
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros [[e m'] Hs]. exact Hs.
    - intros r Hr. destruct r as [e m' ev|].
      + pose proof (Hshape _ _ _ Hr) as (-> & _). exists (exist _ (e, m') Hr). reflexivity.
      + exfalso. apply Hch in Hr. destruct Hr as (core & m' & _ & Ho). discriminate Ho.
    - intros [[e m'] Hs]. exact (proj1 (proj2 (proj2 (Hshape _ _ _ Hs)))).
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      apply io_eff_copyins, io_eff_mkEffect.
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
      rewrite !app_nil_r. exact (open_reads_avoid bsegs _ ms p Hat' Hvis).
    - intros k. unfold K. rewrite HPm. reflexivity.
    - intros [[e m'] Hs]. unfold KM. cbn [proj1_sig fst snd] in *.
      destruct (Hshape _ _ _ Hs) as (_ & _ & _ & [-> | (fds & ->)] & _).
      + split; [exact HAR| split; reflexivity].
      + split; [apply (af_with_fds RT AF); exact HAR| split; reflexivity].
    - intros k. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds (snd (proj1_sig k)) = fds /\ m_fs (snd (proj1_sig k)) = fs)).
    - intros k. apply no_spurious_sysno. vm_compute. intuition congruence. }
  intros T c' (k & Hk) Hk'. apply Hk'.
  destruct k as [[e m'] Hs]. cbn [proj1_sig fst snd] in *.
  destruct (Hshape _ _ _ Hs) as (_ & _ & _ & _ & Hb).
  assert (Hst : nstepF (NOpen p) mo (strip e) m' []) by (split; [reflexivity | exact Hb]).
  destruct (nstepF_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1 & Ho1).
  unfold trap_br. exists e, mo1. split; [exact (conj (proj1 Hst1) (conj (proj2 Hst1) Hsafe))|].
  split; [unfold refused; rewrite Hrf0; reflexivity|].
  destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  split; [exact Hmc'|]. split; [exact HPm'|]. split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

(** openat at a read word, from a pinned AST state, read by every refusal word. *)
Lemma trap_openMRW : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NOpen p) msT -> nsafe (NOpen p) mo0 ->
  cpsI bsegs (eq ct) (trap_wd RT Σ (NOpen p) mo0 msT).
Proof.
  intros Σ PMc mo0 msT ct p Hc Hat Hsafe. apply trap_wd_of.
  - exact (trap_openMR Σ PMc mo0 msT ct p Hc Hat Hsafe).
  - exact (trap_openMR0 Σ PMc mo0 msT ct p Hc Hat Hsafe).
Qed.

(* ------------------------------------------------------------------------- *)
(* fcntl(fd, F_SETFD, _)                                                     *)
(* ------------------------------------------------------------------------- *)


(** fcntl(fd, F_SETFD, _) from a pinned AST state: never refusable, one continuation. *)
Lemma trap_fcntlMF0 : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (fd : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct -> at_node bsegs (NFcntl fd) msT ->
  cps bsegs (eq ct) (trap_br RT Σ (NFcntl fd) mo0 msT false).
Proof.
  intros Σ PMc mo0 msT [ms mo] fd Hc Hat.
  trap_setup Hc HH Hmc HPm HAR Hob.
  rewrite HPm in Hat.
  assert (Hat' : at_node bsegs (NFcntl fd) ms).
  { destruct Hat as (Hsvc & Hfd & Ha0 & Ha1). rewrite restrict_svc in Hsvc. rewrite restrict_areg in Ha0, Ha1.
    exact (conj Hsvc (conj Hfd (conj Ha0 Ha1))). }
  pose proof Hat' as (Hsvc & _).
  pose proof (fcntl_charN ms mo fd Hat') as Hch.
  set (i := sys_input bsegs ms (Z_to_bv 64 25)) in *.
  assert (Hshape : forall e m' ev, syscall_spec i mo (Ok e m' ev) ->
            ev = [] /\ m' = mo /\ (exists r, e = mkEffect r [] []) /\ nstep (NFcntl fd) mo (strip e) m' []).
  { intros e m' ev Hs. apply Hch in Hs. destruct Hs as (core & m'' & Hn & Ho).
    apply Ok_inj in Ho as (-> & <- & ->). pose proof Hn as Hn'. cbn [nstep] in Hn'. destruct Hn' as (_ & -> & Hr).
    split; [reflexivity|]. split; [reflexivity|].
    assert (Er : exists r, core = mkEffect r [] [])
      by (rewrite Hr; destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); eexists; reflexivity).
    destruct Er as (r & ->). split; [exists r; reflexivity|]. rewrite strip_mkEffect. exact Hn. }
  (* the one answer *)
  assert (Hex : exists e0, syscall_spec i mo (Ok e0 mo [])).
  { destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [en|] eqn:Hlk.
    - exists (eff0 (Z_to_bv 64 0)). apply Hch. exists (eff0 (Z_to_bv 64 0)), mo.
      split; [cbn [nstep]; rewrite Hlk; split; [reflexivity | split; reflexivity] | reflexivity].
    - exists (efferr EBADF). apply Hch. exists (efferr EBADF), mo.
      split; [cbn [nstep]; rewrite Hlk; split; [reflexivity | split; reflexivity] | reflexivity]. }
  destruct Hex as (e0 & Hs0).
  set (K := fun (k : ans ms mo (Z_to_bv 64 25)) (ms' : machine_state) => nretA msT (fst (proj1_sig k)) = ms').
  set (KM := fun (k : ans ms mo (Z_to_bv 64 25)) (mo' : Model) =>
               ARTM RT Σ mo' /\ obsF (snd (proj1_sig k)) mo').
  eapply cps_seq.
  { apply (ast_trapA_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             (ans ms mo (Z_to_bv 64 25)) (exist _ (e0, mo) Hs0) K KM ms mo
             (Z_to_bv 64 25) (fun k => fst (proj1_sig k)) (fun k => snd (proj1_sig k)) Hc Hsvc).
    - intros tail Htl o. exact (fcntlN_eqv tail ms mo fd o Hat').
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros [[e m'] Hs]. exact Hs.
    - intros r Hr. destruct r as [e m' ev|].
      + pose proof (Hshape _ _ _ Hr) as (-> & _). exists (exist _ (e, m') Hr). reflexivity.
      + exfalso. apply Hch in Hr. destruct Hr as (core & m' & _ & Ho). discriminate Ho.
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & Em & _). rewrite Em.
      apply vm_same_refl.
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & _ & (r & ->) & _).
      apply io_eff_mkEffect.
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & _ & (r & ->) & _).
      unfold syscall_effect_accesses. cbn [eff_copyins eff_writes app write_accesses]. apply ranges_avoid_nil'.
    - intros k. unfold K. rewrite HPm. reflexivity.
    - intros [[e m'] Hs]. unfold KM. cbn [proj1_sig fst snd] in *.
      destruct (Hshape _ _ _ Hs) as (_ & Em & _). rewrite Em. split; [exact HAR| split; reflexivity].
    - intros k. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds (snd (proj1_sig k)) = fds /\ m_fs (snd (proj1_sig k)) = fs)).
    - intros k. apply no_spurious_sysno. vm_compute. intuition congruence. }
  intros T c' (k & Hk) Hk'. apply Hk'.
  destruct k as [[e m'] Hs]. cbn [proj1_sig fst snd] in *.
  destruct (Hshape _ _ _ Hs) as (_ & _ & _ & Hb).
  assert (Hst : nstepF (NFcntl fd) mo (strip e) m' []) by (split; [reflexivity | exact Hb]).
  destruct (nstepF_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1 & Ho1).
  unfold trap_br. exists e, mo1. split; [exact (conj (proj1 Hst1) (conj (proj2 Hst1) I))|].
  split; [reflexivity|].
  destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  split; [exact Hmc'|]. split; [exact HPm'|]. split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

(** fcntl(fd, F_SETFD, _) from a pinned AST state, read by every refusal word (it reads no bit). *)
Lemma trap_fcntlMW : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (fd : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct -> at_node bsegs (NFcntl fd) msT ->
  cpsI bsegs (eq ct) (trap_wd RT Σ (NFcntl fd) mo0 msT).
Proof.
  intros Σ PMc mo0 msT ct fd Hc Hat. apply trap_wd_of.
  - intros Hr. discriminate Hr.
  - intros _. exact (trap_fcntlMF0 Σ PMc mo0 msT ct fd Hc Hat).
Qed.

End TrapMR.
