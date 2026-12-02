(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MState Mem ITree Nodes Decode RzCPS NodesA RelSpec RelSpecF
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAH Require Import TrapA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import TrapK TrapKR MuslBridgeB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** Every answer lps gives at a trap, as an index ([ans] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzAH/MuslBridgeMF.v, which builds in the equivalence stage
    only). *)
Definition ansF (ms : machine_state) (mo : Model) (x8 : word) : Type :=
  { em : SyscallEffect * Model | syscall_spec (sys_input bsegs ms x8) mo (Ok (fst em) (snd em) []) }.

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

Section TrapAR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** openat at a read word, from a pinned AST state: every answer lps keeps is a [gnstepA] step of [NOpen p] from the
    pinned model [mo0], and the run goes on at [nretA] of the trap's (visible) machine state. *)
Lemma trap_openR : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NOpen p) msT -> nsafe (NOpen p) mo0 ->
  cps bsegs (eq ct) (fun c' => exists (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpen p) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True) (eq (nretA msT eff)) c').
Proof.
  intros Σ PMc mo0 msT [ms mo] p Hc Hat Hsafe.
  pose proof (AST_off bsegs SEGTOP_A D_defs.asegs_below _ _ _ _ Hc) as HH. cbn [cfg_model] in HH.
  pose proof Hc as (Hmc & HPm & (HAR & _ & Hob) & _). cbn [cfg_ms cfg_model] in *.
  rewrite HPm in Hat.
  pose proof (open_at_of_node p _ mo0 Hat Hsafe) as Hat0.
  destruct (open_at_transfer bsegs _ ms p HH Hat0) as [Hat' Hvis].
  pose proof Hat' as (Hsvc & _).
  assert (HatN : at_node bsegs (NOpen p) ms).
  { assert (Hlt : bv_unsigned (areg ms 11) + Z.of_nat (length p) < TASK_SIZE)
      by (eapply open_at_below; [exact Hat'| exact Hvis]).
    destruct Hat' as (A1 & A2 & A3 & A4 & _ & _ & A7 & A8).
    exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A7 (conj A8 Hlt)))))). }
  assert (Hsafe' : nsafe (NOpen p) mo) by exact Hsafe.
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
  (* an answer lps keeps exists *)
  assert (Hne : exists e m', syscall_spec i mo (Ok e m' []) /\ ~ spurious_refusal_cfg rz_cfg i mo e).
  { pose proof (receptive i mo) as Hr.
    destruct (syscall_spec_witness i mo) as [e m' ev|] eqn:E.
    - destruct (nonspurious_outcome_exists rz_cfg _ _ _ _ _ Hr) as (e2 & m2 & ev2 & Hs2 & Hns2).
      pose proof (Hshape _ _ _ Hs2) as (-> & _). exists e2, m2. split; assumption.
    - exfalso. apply Hch in Hr. destruct Hr as (core & m' & _ & Ho). discriminate Ho. }
  destruct Hne as (e0 & m0 & Hs0 & Hns0).
  set (K := fun (k : kept ms mo (Z_to_bv 64 56)) (ms' : machine_state) => nretA msT (fst (proj1_sig k)) = ms').
  set (KM := fun (k : kept ms mo (Z_to_bv 64 56)) (mo' : Model) =>
               ARTM RT Σ mo' /\ obsF (snd (proj1_sig k)) mo').
  eapply cps_seq.
  { apply (ast_trapI_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             (kept ms mo (Z_to_bv 64 56)) (exist _ (e0, m0) (conj Hs0 Hns0)) K KM ms mo (Z_to_bv 64 56)
             (fun k => fst (proj1_sig k)) (fun k => snd (proj1_sig k)) Hc Hsvc).
    - intros tail Htl o.
      exact (openN_eqv tail ms mo p o Hat' ltac:(eapply open_at_below; [exact Hat'| exact Hvis])).
    - intros tail Htl e He Hsp. apply He. refine (nsp_transfer_si _ _ _ _ _ _ _ _ _ _ Hsp);
        [intros r; unfold refusal_b; rewrite !in_sysno_sys_input_fo; try reflexivity | intros o Ho; exact (proj1 (openN_eqv tail ms mo p o Hat' ltac:(eapply open_at_below; [exact Hat'| exact Hvis])) Ho)].
    - intros tail Htl e He Hsp. apply He. refine (nsp_transfer_si _ _ _ _ _ _ _ _ _ _ Hsp);
        [intros r; unfold refusal_b; rewrite !in_sysno_sys_input_fo; try reflexivity | intros o Ho; exact (proj2 (openN_eqv tail ms mo p o Hat' ltac:(eapply open_at_below; [exact Hat'| exact Hvis])) Ho)].
    - intros [[e m'] [Hs Hns]]. exact Hs.
    - intros e m' ev Hs Hns. pose proof (Hshape _ _ _ Hs) as (-> & _).
      exists (exist _ (e, m') (conj Hs Hns)). split; [reflexivity| split; reflexivity].
    - intros e m' ev Hs. destruct (Hshape _ _ _ Hs) as (_ & _ & (_ & _ & _ & Hh & _) & _). rewrite Hh.
      exact (proj1 (proj2 (proj2 Hmc))).
    - intros Hs. apply Hch in Hs. destruct Hs as (core & m' & _ & Ho). discriminate Ho.
    - intros [[e m'] [Hs Hns]]. exact (proj1 (proj2 (proj2 (Hshape _ _ _ Hs)))).
    - intros [[e m'] [Hs Hns]]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      apply io_eff_copyins, io_eff_mkEffect.
    - intros [[e m'] [Hs Hns]]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
      rewrite !app_nil_r. exact (open_reads_avoid bsegs _ ms p Hat' Hvis).
    - intros k. unfold K. rewrite HPm. reflexivity.
    - intros [[e m'] [Hs Hns]]. unfold KM. cbn [proj1_sig fst snd] in *.
      destruct (Hshape _ _ _ Hs) as (_ & _ & _ & [Em | (fds & Em)] & _); rewrite Em.
      + split; [exact HAR| split; reflexivity].
      + split; [apply (af_with_fds RT AF); exact HAR| split; reflexivity].
    - intros k. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds (snd (proj1_sig k)) = fds /\ m_fs (snd (proj1_sig k)) = fs)).
    - intros [[e m'] [Hs Hns]]. exact Hns. }
  intros T c' (k & Hk) Hk'. apply Hk'.
  destruct k as [[e m'] [Hs Hns]]. cbn [proj1_sig fst snd] in *.
  destruct (Hshape _ _ _ Hs) as (_ & _ & _ & _ & Hb).
  (* the step at the trap's model (a kept answer is no spurious refusal), then at the pinned one *)
  assert (Hst : gnstepA (NOpen p) mo (strip e) m' []).
  { split; [reflexivity|]. split; [split; [exact Hb|] | exact Hsafe'].
    destruct (fs_node_family bsegs (NOpen p) ms (Z_to_bv 64 56) openat_errnos HatN Hsvc eq_refl) as [Hoff Href].
    unfold fs_spurious. cbn [fs_node_errnos]. intros (Hr & rsp2 & mo2 & evs2 & H2 & Hr2). apply Hns.
    split; [exact Hoff|]. split; [rewrite Href; exact Hr|].
    assert (Hs2 : syscall_spec i mo (Ok (with_copyins R rsp2) mo2 evs2)).
    { pose proof H2 as H2'. cbn [nstep] in H2'. destruct H2' as [Ev _]. subst evs2.
      apply Hch. exists rsp2, mo2. split; [exact H2 | reflexivity]. }
    exists (with_copyins R rsp2), mo2, evs2. split; [exact Hs2|]. rewrite Href. exact Hr2. }
  destruct (gA_nstep_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1 & Ho1).
  exists e, mo1. split; [exact Hst1|].
  destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  split; [exact Hmc'|]. split; [exact HPm'|]. split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

(** fcntl(fd, F_SETFD, _) from a pinned AST state: its one answer is a [gnstepA] step from the pinned model. *)
Lemma trap_fcntlF : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (fd : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct -> at_node bsegs (NFcntl fd) msT ->
  cps bsegs (eq ct) (fun c' => exists (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NFcntl fd) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True) (eq (nretA msT eff)) c').
Proof.
  intros Σ PMc mo0 msT [ms mo] fd Hc Hat.
  pose proof (AST_off bsegs SEGTOP_A D_defs.asegs_below _ _ _ _ Hc) as HH. cbn [cfg_model] in HH.
  pose proof Hc as (Hmc & HPm & (HAR & _ & Hob) & _). cbn [cfg_ms cfg_model] in *.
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
  assert (Hex : exists e0, syscall_spec i mo (Ok e0 mo [])).
  { destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [en|] eqn:Hlk.
    - exists (eff0 (Z_to_bv 64 0)). apply Hch. exists (eff0 (Z_to_bv 64 0)), mo.
      split; [cbn [nstep]; rewrite Hlk; split; [reflexivity | split; reflexivity] | reflexivity].
    - exists (efferr EBADF). apply Hch. exists (efferr EBADF), mo.
      split; [cbn [nstep]; rewrite Hlk; split; [reflexivity | split; reflexivity] | reflexivity]. }
  destruct Hex as (e0 & Hs0).
  set (K := fun (k : ansF ms mo (Z_to_bv 64 25)) (ms' : machine_state) => nretA msT (fst (proj1_sig k)) = ms').
  set (KM := fun (k : ansF ms mo (Z_to_bv 64 25)) (mo' : Model) =>
               ARTM RT Σ mo' /\ obsF (snd (proj1_sig k)) mo').
  eapply cps_seq.
  { apply (ast_trapA_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             (ansF ms mo (Z_to_bv 64 25)) (exist _ (e0, mo) Hs0) K KM ms mo
             (Z_to_bv 64 25) (fun k => fst (proj1_sig k)) (fun k => snd (proj1_sig k)) Hc Hsvc).
    - intros tail Htl o. exact (fcntlN_eqv tail ms mo fd o Hat').
    - intros tail Htl e He Hsp. apply He. refine (nsp_transfer_si _ _ _ _ _ _ _ _ _ _ Hsp);
        [intros r; unfold refusal_b; rewrite !in_sysno_sys_input_fo; try reflexivity | intros o Ho; exact (proj1 (fcntlN_eqv tail ms mo fd o Hat') Ho)].
    - intros tail Htl e He Hsp. apply He. refine (nsp_transfer_si _ _ _ _ _ _ _ _ _ _ Hsp);
        [intros r; unfold refusal_b; rewrite !in_sysno_sys_input_fo; try reflexivity | intros o Ho; exact (proj2 (fcntlN_eqv tail ms mo fd o Hat') Ho)].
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
    - (* fcntl has one answer, so none is a spurious refusal *)
      intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *.
      apply (unique_not_spurious _ _ _ _ m' []). intros o. fold i. rewrite Hch.
      apply Hch in Hs. destruct Hs as (core & m'' & Hn & Ho). apply Ok_inj in Ho as (Ee & Em & _). subst e m''.
      split.
      + intros (core' & m2 & Hn2 & ->). cbn [nstep] in Hn, Hn2.
        destruct Hn as (_ & Hm1 & Hc1). destruct Hn2 as (_ & Hm2 & Hc2). rewrite Hc2, Hm2, Hc1, Hm1. reflexivity.
      + intros ->. exists core, m'. split; [exact Hn | reflexivity]. }
  intros T c' (k & Hk) Hk'. apply Hk'.
  destruct k as [[e m'] Hs]. cbn [proj1_sig fst snd] in *.
  destruct (Hshape _ _ _ Hs) as (_ & _ & _ & Hb).
  (* fcntl injects no errno: nothing it answers is a spurious refusal *)
  assert (Hst : gnstepA (NFcntl fd) mo (strip e) m' []).
  { split; [reflexivity|]. split; [split; [exact Hb | exact (fun H => H)] | exact I]. }
  destruct (gA_nstep_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1 & Ho1).
  exists e, mo1. split; [exact Hst1|].
  destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  split; [exact Hmc'|]. split; [exact HPm'|]. split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

End TrapAR.
