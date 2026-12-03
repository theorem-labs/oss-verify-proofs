(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Lib.MState Lib.Mem Lib.ITree Lib.Nodes Lib.RzCPS Lib.NodesA Lib.RelSpec Lib.RelSpecF Lib.ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import FO.FOCore FO.FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout B.RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.D_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioNodesFO GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzA.NodeObs GzB.GzContractsB GzB.WalkB GzA.RzCPSI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.TrapK GzBH.MuslBridgeMF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** unlinkat's answers at the equivalence row's configuration: 0, or an errno (lps's own, or an injected refusal). *)
Lemma unlink_answersW : forall p rmdir mo rsp mo1, nstep (NUnlinkat p rmdir) mo rsp mo1 [] ->
  rsp = mkEffect (Z_to_bv 64 0) [] [] \/ exists e, 1 <= e <= 4095 /\ rsp = mkEffect (errno_ret e) [] [].
Proof.
  intros p rmdir mo rsp mo1 H. apply nstep_mf_iff in H as [H | (_ & (e & He & -> & _ & _))].
  - apply nstep_fo_unlinkat in H. unfold unlink_res_fo in H. cbv zeta in H. destruct rmdir.
    + destruct (fs_under (m_fs mo) p); [| destruct (fs_lookup (m_fs mo) p)];
        cbv beta iota in H;
        repeat match goal with H : _ \/ _ |- _ => destruct H end;
        first [discriminate H | apply Ok_inj in H as (-> & _ & _)];
        first [left; reflexivity | right; eexists; split; [| reflexivity]; vm_compute; split; discriminate].
    + destruct (fs_under (m_fs mo) p); [| destruct (fs_lookup (m_fs mo) p); [destruct (fd_names_path (m_fds mo) p)|]];
        cbv beta iota in H; first [discriminate H | apply Ok_inj in H as (-> & _ & _)];
        first [left; reflexivity | right; eexists; split; [| reflexivity]; vm_compute; split; discriminate].
  - right. exists e. split; [| reflexivity].
    destruct rmdir; cbn [fs_errs] in He;
      [ vm_compute in He; repeat (destruct He as [<-|He]; [vm_compute; split; discriminate|]); destruct He
      | exact (unlinkat_errnos_range e He) ].
Qed.

Section TrapUMF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** The runtime's model facts do not read the file system ([GzB/I_rtaGz.rta_with_fs] at RTA). *)
Hypothesis ARTW : forall Σ mo fs, ARTM RT Σ mo -> ARTM RT Σ (with_fs fs mo).

(** unlinkat on a visible plain name, at a refusable node, from a pinned AST state: the refused answers and the
    others, one continuation each. *)
Lemma trap_unlinkMF : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (rmdir : bool),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NUnlinkat p rmdir) msT -> upath_ok p -> nsafe (NUnlinkat p rmdir) mo0 ->
  fs_refusable (NUnlinkat p rmdir) mo0 = true ->
  cps2 bsegs (eq ct) (trap_br RT Σ (NUnlinkat p rmdir) mo0 msT true) (trap_br RT Σ (NUnlinkat p rmdir) mo0 msT false).
Proof.
  intros Σ PMc mo0 msT [ms mo] p rmdir Hc Hat Hpath Hsafe0 Hrf0.
  pose proof (AST_off bsegs SEGTOP_A D_defs.asegs_below _ _ _ _ Hc) as HH. cbn [cfg_model] in HH.
  pose proof Hc as (Hmc & HPm & (HAR & _ & Hob) & _). cbn [cfg_ms cfg_model] in *.
  rewrite HPm in Hat.
  destruct (at_unlinkF_transfer _ ms p rmdir HH Hat) as [Hat' Hvis].
  pose proof Hat' as (Hsvc & _).
  pose proof (nsafe_obsF (NUnlinkat p rmdir) mo0 mo eq_refl Hob Hsafe0) as Hsafe.
  assert (Hrf : fs_refusable (NUnlinkat p rmdir) mo = true)
    by (rewrite <- (fs_refusable_obsF _ mo0 mo Hob); exact Hrf0).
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
  (* a node step at the trap's model is an answer, with the step's response once stripped *)
  assert (Hans : forall rsp m' evs, nstep (NUnlinkat p rmdir) mo rsp m' evs ->
            syscall_spec i mo (Ok (with_copyins R rsp) m' []) /\ evs = [] /\ strip (with_copyins R rsp) = rsp).
  { intros rsp m' evs H2. cbn [nstep] in H2.
    destruct (unlink_res_ok_shape _ _ _ _ _ _ H2) as (Hev & (r & Er) & _). subst evs.
    split; [| split; [reflexivity | rewrite strip_with_copyins, Er; apply strip_mkEffect]].
    apply Hch. exists rsp. split; [exact H2|]. rewrite Er.
    change (eff_copyins (mkEffect r [] [])) with (@nil (word * nat)). rewrite app_nil_r. reflexivity. }
  destruct (refused_exists (NUnlinkat p rmdir) mo Hrf) as (rsp1 & m1 & evs1 & Hn1 & Hr1).
  destruct (unrefused_exists (NUnlinkat p rmdir) mo eq_refl Hsafe) as (rsp2 & m2 & evs2 & Hn2 & Hr2).
  pose proof Hn2 as Hn2'. cbn [nstep] in Hn2'.
  pose proof (unlink_ok_no_unmod _ _ _ _ _ _ Hn2') as Hdecl.
  destruct (Hans _ _ _ Hn1) as (Hs1 & _ & Hst1).
  destruct (Hans _ _ _ Hn2) as (Hs2 & _ & Hst2).
  set (cls := fun k : ans ms mo (Z_to_bv 64 35) => refused (NUnlinkat p rmdir) mo (strip (fst (proj1_sig k)))).
  set (K := fun (k : ans ms mo (Z_to_bv 64 35)) (ms' : machine_state) => nretA msT (fst (proj1_sig k)) = ms').
  set (KM := fun (k : ans ms mo (Z_to_bv 64 35)) (mo' : Model) =>
               ARTM RT Σ mo' /\ obsF (snd (proj1_sig k)) mo').
  eapply cps2_post.
  { apply (ast_trapB_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             (ans ms mo (Z_to_bv 64 35)) cls (exist _ (with_copyins R rsp1, m1) Hs1)
             (exist _ (with_copyins R rsp2, m2) Hs2) K KM ms mo (Z_to_bv 64 35)
             (fun k => fst (proj1_sig k)) (fun k => snd (proj1_sig k))).
    - unfold cls. cbn [proj1_sig fst]. rewrite Hst1. exact Hr1.
    - unfold cls. cbn [proj1_sig fst]. rewrite Hst2. exact Hr2.
    - exact Hc.
    - exact Hsvc.
    - intros tail Htl o. exact (unlinkF_eqv tail ms mo p rmdir o Hat' Hpath).
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros [[e m'] Hs']. exact Hs'.
    - intros r Hr. destruct r as [e m' ev|].
      + pose proof (Hshape _ _ _ Hr) as (-> & _). exists (exist _ (e, m') Hr). reflexivity.
      + exfalso. apply Hch in Hr. exact (Hdecl Hr).
    - intros [[e m'] Hs']. exact (proj1 (proj2 (proj2 (Hshape _ _ _ Hs')))).
    - intros [[e m'] Hs']. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs') as (_ & (r & ->) & _).
      apply io_eff_copyins, io_eff_mkEffect.
    - intros [[e m'] Hs']. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs') as (_ & (r & ->) & _).
      unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
      rewrite !app_nil_r. exact (unlinkF_reads_avoid _ ms p rmdir Hat' Hvis).
    - intros k. unfold K. rewrite HPm. reflexivity.
    - intros [[e m'] Hs']. unfold KM. cbn [proj1_sig fst snd] in *.
      destruct (Hshape _ _ _ Hs') as (_ & _ & _ & [-> | (fs & ->)] & _).
      + split; [exact HAR| split; reflexivity].
      + split; [apply ARTW; exact HAR| split; reflexivity].
    - intros k. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds (snd (proj1_sig k)) = fds /\ m_fs (snd (proj1_sig k)) = fs)).
    - intros k. apply no_spurious_sysno. vm_compute. intuition congruence. }
  all: intros c' (k & Hck & Hk); destruct k as [[e m'] Hs']; unfold cls in Hck; cbn [proj1_sig fst snd] in *.
  all: destruct (Hshape _ _ _ Hs') as (_ & _ & _ & _ & Hb).
  all: assert (Hst : nstepF (NUnlinkat p rmdir) mo (strip e) m' []) by (split; [reflexivity | exact Hb]).
  all: destruct (nstepF_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1' & Ho1).
  all: unfold trap_br; exists e, mo1; split; [exact (conj (proj1 Hst1') (conj (proj2 Hst1') Hsafe0))|].
  all: split; [rewrite (refused_obsF _ mo0 mo _ Hob); exact Hck|].
  all: destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  all: split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  all: split; [exact Hmc'|]; split; [exact HPm'|]; split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

(** The same unlinkat at a node that is not refusable: one continuation for every answer (none refused). *)
Lemma trap_unlinkMF0 : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (rmdir : bool),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NUnlinkat p rmdir) msT -> upath_ok p -> nsafe (NUnlinkat p rmdir) mo0 ->
  fs_refusable (NUnlinkat p rmdir) mo0 = false ->
  cps bsegs (eq ct) (trap_br RT Σ (NUnlinkat p rmdir) mo0 msT false).
Proof.
  intros Σ PMc mo0 msT [ms mo] p rmdir Hc Hat Hpath Hsafe0 Hrf0.
  pose proof (AST_off bsegs SEGTOP_A D_defs.asegs_below _ _ _ _ Hc) as HH. cbn [cfg_model] in HH.
  pose proof Hc as (Hmc & HPm & (HAR & _ & Hob) & _). cbn [cfg_ms cfg_model] in *.
  rewrite HPm in Hat.
  destruct (at_unlinkF_transfer _ ms p rmdir HH Hat) as [Hat' Hvis].
  pose proof Hat' as (Hsvc & _).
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
  destruct (unrefused_exists (NUnlinkat p rmdir) mo eq_refl Hsafe) as (rsp2 & m2 & evs2 & Hn2 & _).
  cbn [nstep] in Hn2. pose proof (unlink_ok_no_unmod _ _ _ _ _ _ Hn2) as Hdecl.
  destruct (unlink_res_ok_shape _ _ _ _ _ _ Hn2) as (Hev & (r2 & Er2) & _). subst evs2.
  assert (Hs2 : syscall_spec i mo (Ok (with_copyins R rsp2) m2 [])).
  { apply Hch. exists rsp2. split; [exact Hn2|]. rewrite Er2.
    change (eff_copyins (mkEffect r2 [] [])) with (@nil (word * nat)). rewrite app_nil_r. reflexivity. }
  set (K := fun (k : ans ms mo (Z_to_bv 64 35)) (ms' : machine_state) => nretA msT (fst (proj1_sig k)) = ms').
  set (KM := fun (k : ans ms mo (Z_to_bv 64 35)) (mo' : Model) =>
               ARTM RT Σ mo' /\ obsF (snd (proj1_sig k)) mo').
  eapply cps_seq.
  { apply (ast_trapA_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             (ans ms mo (Z_to_bv 64 35)) (exist _ (with_copyins R rsp2, m2) Hs2) K KM ms mo (Z_to_bv 64 35)
             (fun k => fst (proj1_sig k)) (fun k => snd (proj1_sig k)) Hc Hsvc).
    - intros tail Htl o. exact (unlinkF_eqv tail ms mo p rmdir o Hat' Hpath).
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros [[e m'] Hs']. exact Hs'.
    - intros r Hr. destruct r as [e m' ev|].
      + pose proof (Hshape _ _ _ Hr) as (-> & _). exists (exist _ (e, m') Hr). reflexivity.
      + exfalso. apply Hch in Hr. exact (Hdecl Hr).
    - intros [[e m'] Hs']. exact (proj1 (proj2 (proj2 (Hshape _ _ _ Hs')))).
    - intros [[e m'] Hs']. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs') as (_ & (r & ->) & _).
      apply io_eff_copyins, io_eff_mkEffect.
    - intros [[e m'] Hs']. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs') as (_ & (r & ->) & _).
      unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
      rewrite !app_nil_r. exact (unlinkF_reads_avoid _ ms p rmdir Hat' Hvis).
    - intros k. unfold K. rewrite HPm. reflexivity.
    - intros [[e m'] Hs']. unfold KM. cbn [proj1_sig fst snd] in *.
      destruct (Hshape _ _ _ Hs') as (_ & _ & _ & [-> | (fs & ->)] & _).
      + split; [exact HAR| split; reflexivity].
      + split; [apply ARTW; exact HAR| split; reflexivity].
    - intros k. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds (snd (proj1_sig k)) = fds /\ m_fs (snd (proj1_sig k)) = fs)).
    - intros k. apply no_spurious_sysno. vm_compute. intuition congruence. }
  intros T c' (k & Hk) Hk'. apply Hk'.
  destruct k as [[e m'] Hs']. cbn [proj1_sig fst snd] in *.
  destruct (Hshape _ _ _ Hs') as (_ & _ & _ & _ & Hb).
  assert (Hst : nstepF (NUnlinkat p rmdir) mo (strip e) m' []) by (split; [reflexivity | exact Hb]).
  destruct (nstepF_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1 & Ho1).
  unfold trap_br. exists e, mo1. split; [exact (conj (proj1 Hst1) (conj (proj2 Hst1) Hsafe0))|].
  split; [unfold refused; rewrite Hrf0; reflexivity|].
  destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  split; [exact Hmc'|]. split; [exact HPm'|]. split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

(** unlinkat on a visible plain name, from a pinned AST state, read by every refusal word. *)
Lemma trap_unlinkMW : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (rmdir : bool),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NUnlinkat p rmdir) msT -> upath_ok p -> nsafe (NUnlinkat p rmdir) mo0 ->
  cpsI bsegs (eq ct) (trap_wd RT Σ (NUnlinkat p rmdir) mo0 msT).
Proof.
  intros Σ PMc mo0 msT ct p rmdir Hc Hat Hpath Hsafe. apply trap_wd_of.
  - exact (trap_unlinkMF Σ PMc mo0 msT ct p rmdir Hc Hat Hpath Hsafe).
  - exact (trap_unlinkMF0 Σ PMc mo0 msT ct p rmdir Hc Hat Hpath Hsafe).
Qed.

End TrapUMF.
