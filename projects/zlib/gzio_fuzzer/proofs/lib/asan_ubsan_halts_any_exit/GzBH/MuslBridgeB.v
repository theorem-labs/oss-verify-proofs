(* SPDX-License-Identifier: MIT *)
(** * GzBH.MuslBridgeB — the harness's musl calls at the ASan instance: the traps

    The harness's mkstemp, close and remove reach the kernel through openat, close and unlinkat traps.  On the ASan image
    a trap is a step of the hidden-runtime abstraction AST (Lib/RzCPS), and the model's node is a [gnstepA] step
    (GzBInst/GzObsB).  [trap_openF] joins the two for openat with a write-create word on a plain name: every answer lps
    keeps at rz_cfg is a [gnstepA] step of [NOpenF] from any model the trap's agrees with on [obsF], and the run goes on
    from [nretA] of the trap's machine state.  GzAH/ImplMANode's [implMA_sys_bind_u] then takes the model's [msys].
    The openat facts no configuration reads are GzAH/TrapK's; the equivalence row's two-branch trap is
    [trap_openMF] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzAH/MuslBridgeMF.v. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import TrapK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TrapA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** The runtime's model facts do not read the file system ([GzB/I_rtaGz.rta_with_fs] at RTA). *)
Hypothesis ARTW : forall Σ mo fs, ARTM RT Σ mo -> ARTM RT Σ (with_fs fs mo).

Lemma nsp_transfer_si : forall (cfg : SpuriousCfg) s1 m1 s2 m2 x8 mo e,
  (forall r, refusal_b (sys_input s1 m1 x8) mo r = refusal_b (sys_input s2 m2 x8) mo r) ->
  (forall o, syscall_spec (sys_input s1 m1 x8) mo o -> syscall_spec (sys_input s2 m2 x8) mo o) ->
  spurious_refusal_cfg cfg (sys_input s1 m1 x8) mo e -> spurious_refusal_cfg cfg (sys_input s2 m2 x8) mo e.
Proof.
  intros cfg s1 m1 s2 m2 x8 mo e Hr Hs Hsp. hnf in Hsp |- *.
  destruct Hsp as (H1 & H2 & eff' & m' & evs' & H3 & H4).
  split; [first [exact H1 | (unfold injected_family_off in *; rewrite !in_sysno_sys_input_fo in *; exact H1)]|].
  split; [rewrite <- Hr; exact H2|].
  exists eff', m', evs'. split; [exact (Hs _ H3) | rewrite <- Hr; exact H4].
Qed.

(** The answers lps keeps at a trap, as an index. *)
Definition kept (ms : machine_state) (mo : Model) (x8 : word) : Type :=
  { em : SyscallEffect * Model | syscall_spec (sys_input bsegs ms x8) mo (Ok (fst em) (snd em) [])
                                 /\ ~ spurious_refusal_cfg rz_cfg (sys_input bsegs ms x8) mo (fst em) }.

(** openat with a write-create word on a visible plain name, from a pinned AST state: every answer lps keeps is a
    [gnstepA] step of [NOpenF p fl] from the pinned model [mo0], and the run goes on at [nretA] of the trap's (visible)
    machine state, at a model that agrees with the step's on [obsF]. *)
Lemma trap_openF : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (fl : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NOpenF p fl) msT -> nsafe (NOpenF p fl) mo0 ->
  cps bsegs (eq ct) (fun c' => exists (eff : SyscallEffect) (mo1 : Model),
      gnstepA (NOpenF p fl) mo0 (strip eff) mo1 [] /\ obsF mo1 (cfg_model c')
      /\ ASTA RT Σ (fun _ => True) (eq (nretA msT eff)) c').
Proof.
  intros Σ PMc mo0 msT [ms mo] p fl Hc Hat Hsafe.
  pose proof (AST_off bsegs SEGTOP_A D_defs.asegs_below _ _ _ _ Hc) as HH. cbn [cfg_model] in HH.
  pose proof Hc as (Hmc & HPm & (HAR & _ & Hob) & _). cbn [cfg_ms cfg_model] in *.
  rewrite HPm in Hat.
  destruct (at_openF_transfer _ ms p fl HH Hat) as [Hat' Hvis].
  pose proof Hat' as (Hsvc & _).
  assert (Hsafe' : nsafe (NOpenF p fl) mo) by exact Hsafe.
  pose proof (openF_char ms mo p fl Hat' Hsafe') as Hch.
  set (i := sys_input bsegs ms (Z_to_bv 64 56)) in *.
  set (R := open_reads i (areg ms 11)) in *.
  (* every answer: a plain return with no event, at the model's fd table and file system only *)
  assert (Hshape : forall e m' ev, syscall_spec i mo (Ok e m' ev) ->
            ev = [] /\ (exists r, e = with_copyins R (mkEffect r [] [])) /\ vm_same mo m'
            /\ (m' = mo \/ exists fds fs, m' = with_fds fds (with_fs fs mo))
            /\ wcreate_res (Z.ldiff fl open_ignored_flags) p mo (Ok (strip e) m' ev)).
  { intros e m' ev Hs. apply Hch in Hs. destruct Hs as (core & Hb & ->).
    destruct (wcreate_res_ok_shape _ _ _ _ _ _ Hb) as (-> & (r & ->) & Hvm & Hm').
    split; [reflexivity|]. split; [exists r; rewrite app_nil_r; reflexivity|]. split; [exact Hvm|].
    split; [exact Hm'|]. exact Hb. }
  (* an answer exists *)
  assert (Hne : exists e m', syscall_spec i mo (Ok e m' []) /\ ~ spurious_refusal_cfg rz_cfg i mo e).
  { pose proof (receptive i mo) as Hr.
    destruct (syscall_spec_witness i mo) as [e m' ev|] eqn:E.
    - destruct (nonspurious_outcome_exists rz_cfg _ _ _ _ _ Hr) as (e2 & m2 & ev2 & Hs2 & Hns2).
      pose proof (Hshape _ _ _ Hs2) as (-> & _). exists e2, m2. split; assumption.
    - exfalso. apply Hch in Hr. destruct (wcreate_res_shape _ _ _ _ Hr) as (? & ? & ? & Ex & _). discriminate Ex. }
  destruct Hne as (e0 & m0 & Hs0 & Hns0).
  set (K := fun (k : kept ms mo (Z_to_bv 64 56)) (ms' : machine_state) => nretA msT (fst (proj1_sig k)) = ms').
  set (KM := fun (k : kept ms mo (Z_to_bv 64 56)) (mo' : Model) =>
               ARTM RT Σ mo' /\ obsF (snd (proj1_sig k)) mo').
  eapply cps_seq.
  { apply (ast_trapI_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             (kept ms mo (Z_to_bv 64 56)) (exist _ (e0, m0) (conj Hs0 Hns0)) K KM ms mo (Z_to_bv 64 56)
             (fun k => fst (proj1_sig k)) (fun k => snd (proj1_sig k)) Hc Hsvc).
    - intros tail Htl o. exact (openF_eqv tail ms mo p fl o Hat' Hsafe').
    - intros tail Htl e He Hsp. apply He. refine (nsp_transfer_si _ _ _ _ _ _ _ _ _ _ Hsp);
        [intros r; unfold refusal_b; rewrite !in_sysno_sys_input_fo; try reflexivity | intros o Ho; exact (proj1 (openF_eqv tail ms mo p fl o Hat' Hsafe') Ho)].
    - intros tail Htl e He Hsp. apply He. refine (nsp_transfer_si _ _ _ _ _ _ _ _ _ _ Hsp);
        [intros r; unfold refusal_b; rewrite !in_sysno_sys_input_fo; try reflexivity | intros o Ho; exact (proj2 (openF_eqv tail ms mo p fl o Hat' Hsafe') Ho)].
    - intros [[e m'] [Hs Hns]]. exact Hs.
    - intros e m' ev Hs Hns. pose proof (Hshape _ _ _ Hs) as (-> & _).
      exists (exist _ (e, m') (conj Hs Hns)). split; [reflexivity| split; reflexivity].
    - intros e m' ev Hs. destruct (Hshape _ _ _ Hs) as (_ & _ & (_ & _ & _ & Hh & _) & _). rewrite Hh.
      exact (proj1 (proj2 (proj2 Hmc))).
    - intros Hs. apply Hch in Hs. destruct (wcreate_res_shape _ _ _ _ Hs) as (? & ? & ? & Ex & _). discriminate Ex.
    - intros [[e m'] [Hs Hns]]. exact (proj1 (proj2 (proj2 (Hshape _ _ _ Hs)))).
    - intros [[e m'] [Hs Hns]]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      apply io_eff_copyins, io_eff_mkEffect.
    - intros [[e m'] [Hs Hns]]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
      rewrite !app_nil_r. exact (openF_reads_avoid _ ms p fl Hat' Hvis).
    - intros k. unfold K. rewrite HPm. reflexivity.
    - intros [[e m'] [Hs Hns]]. unfold KM. cbn [proj1_sig fst snd] in *.
      destruct (Hshape _ _ _ Hs) as (_ & _ & _ & [-> | (fds & fs & ->)] & _).
      + split; [exact HAR| split; reflexivity].
      + split; [apply (af_with_fds RT AF); apply ARTW; exact HAR| split; reflexivity].
    - intros k. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds (snd (proj1_sig k)) = fds /\ m_fs (snd (proj1_sig k)) = fs)).
    - intros [[e m'] [Hs Hns]]. exact Hns. }
  intros T c' (k & Hk) Hk'. apply Hk'.
  destruct k as [[e m'] [Hs Hns]]. cbn [proj1_sig fst snd] in *.
  destruct (Hshape _ _ _ Hs) as (_ & _ & _ & _ & Hb).
  (* the step at the trap's model, then at the pinned one *)
  assert (Hst : gnstepA (NOpenF p fl) mo (strip e) m' []).
  { split; [reflexivity|]. split; [split; [exact Hb|] | exact Hsafe'].
    destruct (fs_node_family bsegs (NOpenF p fl) ms (Z_to_bv 64 56) openat_errnos Hat' Hsvc eq_refl) as [Hoff Href].
    unfold fs_spurious. cbn [fs_node_errnos]. intros (Hr & rsp2 & mo2 & evs2 & H2 & Hr2). apply Hns.
    split; [exact Hoff|]. split; [rewrite Href; exact Hr|].
    cbn [nstep] in H2.
    assert (Hs2 : syscall_spec i mo (Ok (with_copyins R rsp2) mo2 evs2)).
    { apply Hch. exists rsp2. split; [exact H2|]. destruct (wcreate_res_shape _ _ _ _ H2) as (? & ? & ? & Ex & Hci).
      apply Ok_inj in Ex as (<- & _ & _). rewrite Hci, app_nil_r. reflexivity. }
    exists (with_copyins R rsp2), mo2, evs2. split; [exact Hs2|]. rewrite Href. exact Hr2. }
  destruct (gA_nstep_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1 & Ho1).
  exists e, mo1. split; [exact Hst1|].
  destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  split; [exact Hmc'|]. split; [exact HPm'|]. split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

End TrapA.
