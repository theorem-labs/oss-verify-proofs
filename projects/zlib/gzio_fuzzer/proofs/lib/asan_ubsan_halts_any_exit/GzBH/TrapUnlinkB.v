(* SPDX-License-Identifier: MIT *)
(** * GzBH.TrapUnlinkB — lps's unlinkat at the harness's remove traps, under the hidden-runtime abstraction

    [trap_unlinkF]: unlinkat(AT_FDCWD, p, 0) or (.., AT_REMOVEDIR) on a visible plain name, from a pinned AST state:
    every answer lps keeps at rz_cfg is a [gnstepA] step (GzBInst/GzObsB) of [NUnlinkat p rmdir] from the pinned model,
    and the run goes on at [nretA] of the trap's machine state.  As GzBH/MuslBridgeB's trap_openF for openat; lps's
    decline (an fd that names the file, or a key the rmdir would rename) is ruled out by [nsafe].  The unlinkat facts
    no configuration reads are GzAH/TrapK's; the equivalence row's two-branch trap is
    [trap_unlinkMF] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzAH/TrapUnlinkMF.v. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MState Mem ITree Nodes RzCPS NodesA RelSpec RelSpecF ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAH Require Import TrapA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import TrapK MuslBridgeB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** A gnstepA step of unlinkat rules out lps's decline at its model. *)
Lemma gnstep_unlink_no_unmod : forall p rmdir mo rsp mo' evs, gnstepA (NUnlinkat p rmdir) mo rsp mo' evs ->
  ~ unlink_res rmdir p mo Unmodeled.
Proof.
  intros p rmdir mo rsp mo' evs (_ & (Hn & _) & _). cbn [nstep] in Hn. exact (unlink_ok_no_unmod _ _ _ _ _ _ Hn).
Qed.

(** unlinkat(p, 0)'s answers at forced_only: 0 (the file removed), EISDIR (an implied directory), ENOENT. *)
Lemma unlink_answers0 : forall p mo rsp mo1, gnstepA (NUnlinkat p false) mo rsp mo1 [] ->
  rsp = mkEffect (Z_to_bv 64 0) [] [] \/ rsp = mkEffect (errno_ret EISDIR) [] [] \/ rsp = mkEffect (errno_ret ENOENT) [] [].
Proof.
  intros p mo rsp mo1 (_ & H & _). apply nstep_fo_unlinkat in H. unfold unlink_res_fo in H. cbv zeta in H.
  destruct (fs_under (m_fs mo) p); [| destruct (fs_lookup (m_fs mo) p); [destruct (fd_names_path (m_fds mo) p)|]];
    cbv beta iota in H; first [discriminate H | apply Ok_inj in H as (-> & _ & _)];
    first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].
Qed.

(** unlinkat(p, AT_REMOVEDIR)'s answers: 0 (the empty directory removed), or an errno. *)
Lemma unlink_answers1 : forall p mo rsp mo1, gnstepA (NUnlinkat p true) mo rsp mo1 [] ->
  rsp = mkEffect (Z_to_bv 64 0) [] [] \/ exists e, 1 <= e <= 4095 /\ rsp = mkEffect (errno_ret e) [] [].
Proof.
  intros p mo rsp mo1 (_ & H & _). apply nstep_fo_unlinkat in H. unfold unlink_res_fo in H. cbv zeta in H.
  destruct (fs_under (m_fs mo) p);
    [ idtac (* In the linux-process-semantics model, unlink_res_fo is Unmodeled at an implied directory *)
    | destruct (fs_lookup (m_fs mo) p) ];
    cbv beta iota in H;
    repeat match goal with H : _ \/ _ |- _ => destruct H end;
    first [discriminate H | apply Ok_inj in H as (-> & _ & _)];
    first [left; reflexivity | right; eexists; split; [| reflexivity]; vm_compute; split; discriminate].
Qed.

Section TrapU.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** The runtime's model facts do not read the file system ([GzB/I_rtaGz.rta_with_fs] at RTA). *)
Hypothesis ARTW : forall Σ mo fs, ARTM RT Σ mo -> ARTM RT Σ (with_fs fs mo).

(** unlinkat on a visible plain name, from a pinned AST state: every answer lps keeps is a [gnstepA] step of
    [NUnlinkat p rmdir] from the pinned model [mo0], and the run goes on at [nretA] of the trap's (visible) machine
    state, at a model that agrees with the step's on [obsF]. *)
Lemma trap_unlinkF : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (rmdir : bool),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NUnlinkat p rmdir) msT -> upath_ok p -> nsafe (NUnlinkat p rmdir) mo0 ->
  ~ unlink_res rmdir p mo0 Unmodeled ->
  cps bsegs (eq ct) (fun c' => exists (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NUnlinkat p rmdir) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True) (eq (nretA msT eff)) c').
Proof.
  intros Σ PMc mo0 msT [ms mo] p rmdir Hc Hat Hpath Hsafe0 Hdecl0.
  pose proof (AST_off bsegs SEGTOP_A D_defs.asegs_below _ _ _ _ Hc) as HH. cbn [cfg_model] in HH.
  pose proof Hc as (Hmc & HPm & (HAR & _ & Hob) & _). cbn [cfg_ms cfg_model] in *.
  rewrite HPm in Hat.
  destruct (at_unlinkF_transfer _ ms p rmdir HH Hat) as [Hat' Hvis].
  pose proof Hat' as (Hsvc & _).
  (* the decline reads only the fd table and the file system *)
  pose proof (unlink_unmod_obs rmdir p mo0 mo Hob Hdecl0) as Hdecl.
  pose proof (nsafe_obsF (NUnlinkat p rmdir) mo0 mo eq_refl Hob Hsafe0) as Hsafe.
  pose proof (unlinkF_char ms mo p rmdir Hat' Hpath) as Hch.
  set (i := sys_input bsegs ms (Z_to_bv 64 35)) in *.
  set (R := open_reads i (areg ms 11)) in *.
  assert (Hshape : forall e m' ev, syscall_spec i mo (Ok e m' ev) ->
            ev = [] /\ (exists r, e = with_copyins R (mkEffect r [] [])) /\ vm_same mo m'
            /\ (m' = mo \/ exists fs, m' = with_fs fs mo)
            /\ unlink_res rmdir p mo (Ok (strip e) m' ev)).
  { intros e m' ev Hs'. apply Hch in Hs'. destruct Hs' as (core & Hb & ->).
    destruct (unlink_res_ok_shape _ _ _ _ _ _ Hb) as (-> & (r & ->) & Hvm & Hm').
    split; [reflexivity|]. split; [exists r; rewrite app_nil_r; reflexivity|]. split; [exact Hvm|].
    split; [exact Hm'|]. exact Hb. }
  assert (Hne : exists e m', syscall_spec i mo (Ok e m' []) /\ ~ spurious_refusal_cfg rz_cfg i mo e).
  { pose proof (receptive i mo) as Hr.
    destruct (syscall_spec_witness i mo) as [e m' ev|] eqn:E.
    - destruct (nonspurious_outcome_exists rz_cfg _ _ _ _ _ Hr) as (e2 & m2 & ev2 & Hs2 & Hns2).
      pose proof (Hshape _ _ _ Hs2) as (-> & _). exists e2, m2. split; assumption.
    - exfalso. apply Hch in Hr. exact (Hdecl Hr). }
  destruct Hne as (e0 & m0 & Hs0 & Hns0).
  set (K := fun (k : kept ms mo (Z_to_bv 64 35)) (ms' : machine_state) => nretA msT (fst (proj1_sig k)) = ms').
  set (KM := fun (k : kept ms mo (Z_to_bv 64 35)) (mo' : Model) =>
               ARTM RT Σ mo' /\ obsF (snd (proj1_sig k)) mo').
  eapply cps_seq.
  { apply (ast_trapI_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             (kept ms mo (Z_to_bv 64 35)) (exist _ (e0, m0) (conj Hs0 Hns0)) K KM ms mo (Z_to_bv 64 35)
             (fun k => fst (proj1_sig k)) (fun k => snd (proj1_sig k)) Hc Hsvc).
    - intros tail Htl o. exact (unlinkF_eqv tail ms mo p rmdir o Hat' Hpath).
    - intros tail Htl e He Hsp. apply He. refine (nsp_transfer_si _ _ _ _ _ _ _ _ _ _ Hsp);
        [intros r; unfold refusal_b; rewrite !in_sysno_sys_input_fo; try reflexivity | intros o Ho; exact (proj1 (unlinkF_eqv tail ms mo p rmdir o Hat' Hpath) Ho)].
    - intros tail Htl e He Hsp. apply He. refine (nsp_transfer_si _ _ _ _ _ _ _ _ _ _ Hsp);
        [intros r; unfold refusal_b; rewrite !in_sysno_sys_input_fo; try reflexivity | intros o Ho; exact (proj2 (unlinkF_eqv tail ms mo p rmdir o Hat' Hpath) Ho)].
    - intros [[e m'] [Hs' Hns]]. exact Hs'.
    - intros e m' ev Hs' Hns. pose proof (Hshape _ _ _ Hs') as (-> & _).
      exists (exist _ (e, m') (conj Hs' Hns)). split; [reflexivity| split; reflexivity].
    - intros e m' ev Hs'. destruct (Hshape _ _ _ Hs') as (_ & _ & (_ & _ & _ & Hh & _) & _). rewrite Hh.
      exact (proj1 (proj2 (proj2 Hmc))).
    - intros Hs'. apply Hch in Hs'. exact (Hdecl Hs').
    - intros [[e m'] [Hs' Hns]]. exact (proj1 (proj2 (proj2 (Hshape _ _ _ Hs')))).
    - intros [[e m'] [Hs' Hns]]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs') as (_ & (r & ->) & _).
      apply io_eff_copyins, io_eff_mkEffect.
    - intros [[e m'] [Hs' Hns]]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs') as (_ & (r & ->) & _).
      unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
      rewrite !app_nil_r. exact (unlinkF_reads_avoid _ ms p rmdir Hat' Hvis).
    - intros k. unfold K. rewrite HPm. reflexivity.
    - intros [[e m'] [Hs' Hns]]. unfold KM. cbn [proj1_sig fst snd] in *.
      destruct (Hshape _ _ _ Hs') as (_ & _ & _ & [-> | (fs & ->)] & _).
      + split; [exact HAR| split; reflexivity].
      + split; [apply ARTW; exact HAR| split; reflexivity].
    - intros k. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds (snd (proj1_sig k)) = fds /\ m_fs (snd (proj1_sig k)) = fs)).
    - intros [[e m'] [Hs' Hns]]. exact Hns. }
  intros T c' (k & Hk) Hk'. apply Hk'.
  destruct k as [[e m'] [Hs' Hns]]. cbn [proj1_sig fst snd] in *.
  destruct (Hshape _ _ _ Hs') as (_ & _ & _ & _ & Hb).
  (* the step at the trap's model, then at the pinned one *)
  assert (Hst : gnstepA (NUnlinkat p rmdir) mo (strip e) m' []).
  { split; [reflexivity|]. split; [split; [exact Hb|] | exact Hsafe].
    destruct (fs_node_family bsegs (NUnlinkat p rmdir) ms (Z_to_bv 64 35) unlinkat_errnos Hat' Hsvc eq_refl)
      as [Hoff Href].
    unfold fs_spurious. cbn [fs_node_errnos]. intros (Hr & rsp2 & mo2 & evs2 & H2 & Hr2). apply Hns.
    split; [exact Hoff|]. split; [rewrite Href; exact Hr|].
    cbn [nstep] in H2.
    assert (Hs2 : syscall_spec i mo (Ok (with_copyins R rsp2) mo2 evs2)).
    { apply Hch. exists rsp2. split; [exact H2|].
      destruct (unlink_res_ok_shape _ _ _ _ _ _ H2) as (_ & (r2 & ->) & _).
      change (eff_copyins (mkEffect r2 [] [])) with (@nil (word * nat)). rewrite app_nil_r. reflexivity. }
    exists (with_copyins R rsp2), mo2, evs2. split; [exact Hs2|]. rewrite Href. exact Hr2. }
  destruct (gA_nstep_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1 & Ho1).
  exists e, mo1. split; [exact Hst1|].
  destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  split; [exact Hmc'|]. split; [exact HPm'|]. split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

End TrapU.
