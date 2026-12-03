(* SPDX-License-Identifier: MIT *)
(** * GzBH.TrapCloseB — lps's close at the harness's close trap, under the hidden-runtime abstraction

    [trap_closeG]: lps's close has one answer at its trap, 0 with the fd removed when the fd table holds the fd, EBADF
    otherwise; under AST it is a gnstepA step (GzBInst/GzObsB) of the node from the pinned model: [NClose fd], or
    [NCloseNeg] for the -1 that the harness closes after a failed mkstemp ([close_nodeA], [close_keyA]).  As
    trap_openF of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAH/MuslBridgeA.v for openat; the answer is unique, so it is not a spurious refusal. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Syscall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem ITree Nodes RzCPS NodesA RelSpec ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAH Require Import TrapA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


(** The node the harness's close(fd) reaches, and the fd-table key lps closes. *)
Definition close_nodeA (fd : Z) : node := if fd =? -1 then NCloseNeg else NClose fd.
Definition close_keyA (fd : Z) : word := if fd =? -1 then Z_to_bv 64 (2^32 - 1) else Z_to_bv 64 fd.

Lemma close_nodeA_fdfs : forall fd, NodeObs.fdfs_node (close_nodeA fd) = true.
Proof. intros fd. unfold close_nodeA. destruct (fd =? -1); reflexivity. Qed.

Lemma close_nodeA_nofs : forall fd, GzioNodesFO.fs_node_errnos (close_nodeA fd) = None.
Proof. intros fd. unfold close_nodeA. destruct (fd =? -1); reflexivity. Qed.

(** lps's nsafe holds at every close node (gnstepA's third conjunct). *)
Lemma close_nodeA_nsafe : forall fd mo, nsafe (close_nodeA fd) mo.
Proof. intros fd mo. unfold close_nodeA. destruct (fd =? -1); exact I. Qed.

Lemma close_nodeA_step : forall fd, (fd = -1 \/ 3 <= fd < 2^32) -> forall mo eff mo',
  nstep (close_nodeA fd) mo eff mo' [] <->
  match fd_lookup (m_fds mo) (close_keyA fd) with
  | None => eff = efferr EBADF /\ mo' = mo
  | Some _ => eff = eff0 (Z_to_bv 64 0) /\ mo' = with_fds (fd_remove (m_fds mo) (close_keyA fd)) mo
  end.
Proof.
  intros fd Hfd mo eff mo'. unfold close_nodeA, close_keyA. destruct Hfd as [-> | Hfd].
  - cbn [Z.eqb]. cbn [nstep]. split; [intros (_ & H); exact H | intros H; split; [reflexivity | exact H]].
  - replace (fd =? -1) with false by (symmetry; apply Z.eqb_neq; lia). cbn [nstep].
    split; [intros (_ & _ & H); exact H | intros H; split; [reflexivity | split; [lia | exact H]]].
Qed.

Section CloseA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** lps's close at the trap, as a gnstepA step of [n] from the pinned model: the one answer, 0 with the fd removed
    when the table holds [k], EBADF otherwise. *)
Lemma trap_closeG : forall (n : node) (k : word) (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model)
    (msT : machine_state) (ct : config),
  NodeObs.fdfs_node n = true -> GzioNodesFO.fs_node_errnos n = None -> (forall mo, nsafe n mo) ->
  (forall mo eff mo', nstep n mo eff mo' [] <->
     match fd_lookup (m_fds mo) k with
     | None => eff = efferr EBADF /\ mo' = mo
     | Some _ => eff = eff0 (Z_to_bv 64 0) /\ mo' = with_fds (fd_remove (m_fds mo) k) mo
     end) ->
  ASTA RT Σ (pin PMc mo0) (eq msT) ct -> ms_svc_pending msT = Some (Z_to_bv 64 57) -> Syscall.fd32 (areg msT 10) = k ->
  cps bsegs (eq ct) (fun c' => exists (eff : SyscallEffect) (mo1 : Model),
      gnstepA n mo0 eff mo1 [] /\ obsF mo1 (cfg_model c') /\ (eff = eff0 (Z_to_bv 64 0) \/ eff = efferr EBADF)
      /\ ASTA RT Σ (fun _ => True) (eq (nretA msT eff)) c').
Proof.
  intros n k Σ PMc mo0 msT [ms mo] Hfn Hfe Hsf HN Hc Hsvc Hk.
  pose proof Hc as (Hmc & HPm & (HAR & _ & Hob) & _). cbn [cfg_ms cfg_model] in *.
  rewrite HPm, restrict_svc in Hsvc. rewrite HPm, restrict_areg in Hk.
  set (i := sys_input bsegs ms (Z_to_bv 64 57)).
  assert (Hk' : Syscall.fd32 (in_arg i 0) = k) by (unfold i; rewrite in_a0_si; exact Hk).
  set (eff := match fd_lookup (m_fds mo) k with Some _ => eff0 (Z_to_bv 64 0) | None => efferr EBADF end).
  set (mdl := match fd_lookup (m_fds mo) k with Some _ => with_fds (fd_remove (m_fds mo) k) mo | None => mo end).
  assert (Hchar : forall o, syscall_spec i mo o <-> o = Ok eff mdl []).
  { intros o. rewrite syscall_spec_57 by reflexivity. rewrite Hk'. unfold eff, mdl.
    destruct (fd_lookup (m_fds mo) k) as [e|] eqn:Hl;
      [exact (close_outcome _ _ _ _ _ Hl) | exact (close_ebadf_outcome _ _ _ _ Hl)]. }
  assert (Hst : gnstepA n mo eff mdl []).
  { split; [exact Hfn|]. split; [split | exact (Hsf mo)].
    - apply HN. unfold eff, mdl. destruct (fd_lookup (m_fds mo) k); split; reflexivity.
    - intros Hs. unfold GzioNodesFO.fs_spurious in Hs. rewrite Hfe in Hs. exact Hs. }
  set (K := fun (_ : unit) (ms' : machine_state) => nretA msT eff = ms').
  set (KM := fun (_ : unit) (mo' : Model) => ARTM RT Σ mo' /\ obsF mdl mo').
  eapply cps_seq.
  { apply (ast_trapI_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             unit tt K KM ms mo (Z_to_bv 64 57) (fun _ => eff) (fun _ => mdl) Hc Hsvc).
    - intros tail Htl o.
      match goal with |- syscall_spec ?i' _ _ <-> _ =>
        assert (Hk2 : Syscall.fd32 (in_arg i' 0) = k) by (rewrite in_a0_si; exact Hk) end.
      refine (iff_trans _ (iff_sym (Hchar o))).
      rewrite syscall_spec_57 by reflexivity. rewrite Hk2. unfold eff, mdl.
      destruct (fd_lookup (m_fds mo) k) as [e|] eqn:Hl;
        [exact (close_outcome _ _ _ _ _ Hl) | exact (close_ebadf_outcome _ _ _ _ Hl)].
    - intros tail Htl e _. apply not_refusal_no_arm; vm_compute; intuition congruence.
    - intros tail Htl e _. apply not_refusal_no_arm; vm_compute; intuition congruence.
    - intros u. apply Hchar. reflexivity.
    - intros e m' ev Hs _. apply Hchar in Hs. injection Hs as -> -> ->. exists tt. split; [reflexivity | split; reflexivity].
    - intros e m' ev Hs. apply Hchar in Hs. injection Hs as _ -> _. unfold mdl.
      destruct (fd_lookup (m_fds mo) k); exact (proj1 (proj2 (proj2 Hmc))).
    - intros Hs. apply Hchar in Hs. discriminate.
    - intros u. unfold mdl. destruct (fd_lookup (m_fds mo) k); [apply vm_same_with_fds | apply vm_same_refl].
    - intros u. unfold eff. destruct (fd_lookup (m_fds mo) k); apply io_eff_mkEffect.
    - intros u. unfold eff. destruct (fd_lookup (m_fds mo) k); apply ranges_avoid_nil'.
    - intros u. unfold K. rewrite HPm. reflexivity.
    - intros u. unfold KM. split; [| split; reflexivity]. unfold mdl.
      destruct (fd_lookup (m_fds mo) k); [apply (af_with_fds RT AF); exact HAR | exact HAR].
    - intros u. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds mdl = fds /\ m_fs mdl = fs)).
    - intros u. exact (unique_not_spurious _ _ _ _ _ _ Hchar). }
  intros T c' ([] & Hk2) Hk3. apply Hk3.
  destruct (gA_nstep_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1 & Ho1).
  exists eff, mo1. split; [exact Hst1|].
  destruct Hk2 as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  split; [unfold eff; destruct (fd_lookup (m_fds mo) k); [left | right]; reflexivity|].
  split; [exact Hmc'|]. split; [exact HPm'|]. split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

End CloseA.
