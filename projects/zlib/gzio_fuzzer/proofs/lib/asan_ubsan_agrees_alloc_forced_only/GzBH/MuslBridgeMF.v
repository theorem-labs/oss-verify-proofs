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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.TrapK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** The refusal bit reads only the fd table and the file system. *)
Lemma refused_obsF : forall n mo1 mo2 rsp, GzA.NodeObs.obsF mo1 mo2 -> refused n mo1 rsp = refused n mo2 rsp.
Proof. intros n mo1 mo2 rsp [Ef Es]. unfold refused, fs_refusable, fd_freeb. rewrite Ef, Es. reflexivity. Qed.

Lemma fs_refusable_obsF : forall n mo1 mo2, GzA.NodeObs.obsF mo1 mo2 -> fs_refusable n mo1 = fs_refusable n mo2.
Proof. intros n mo1 mo2 [Ef Es]. unfold fs_refusable, fd_freeb. rewrite Ef, Es. reflexivity. Qed.

(** [cps2] is monotone in its two targets. *)
Lemma cps2_post : forall segs P (Q1 Q2 Q1' Q2' : config -> Prop), cps2 segs P Q1 Q2 ->
  (forall c, Q1 c -> Q1' c) -> (forall c, Q2 c -> Q2' c) -> cps2 segs P Q1' Q2'.
Proof.
  intros segs P Q1 Q2 Q1' Q2' H H1 H2 T1 T2 c HP Hk1 Hk2.
  apply (H T1 T2 c HP); intros c' Hq; [apply Hk1, H1 | apply Hk2, H2]; exact Hq.
Qed.

(** A refusable trap read by a refusal word ([GzA/WPathA]: its head is the bit, an exhausted word reads [false]):
    the [cps2]'s two targets, indexed by every word. *)
Lemma cpsI_of_cps2_word : forall segs P (Q1 Q2 : config -> Prop), cps2 segs P Q1 Q2 ->
  cpsI segs P (fun (w : list bool) => if hd false w then Q1 else Q2).
Proof.
  intros segs P Q1 Q2 H T c HP Hk.
  assert (Hb : rz segs c (t_alt2 (T [true]) (T [false]))).
  { apply (H _ _ c HP); intros c' Hq; [exact (Hk [true] c' Hq) | exact (Hk [false] c' Hq)]. }
  apply (rz_conseq' segs c _ _ Hb). intros tr. split.
  - intros [Ht | Hf]; [exists [true] | exists [false]]; assumption.
  - intros [w Hw]. destruct (hd false w) eqn:Ew.
    + assert (Hw' : rz segs c (t_alt2 (T w) (T [false]))).
      { apply (H _ _ c HP); intros c' Hq; [apply Hk; rewrite Ew; exact Hq | exact (Hk [false] c' Hq)]. }
      apply (proj2 (rz_det segs c _ _ Hb Hw' tr)). left. exact Hw.
    + assert (Hw' : rz segs c (t_alt2 (T [true]) (T w))).
      { apply (H _ _ c HP); intros c' Hq; [exact (Hk [true] c' Hq) | apply Hk; rewrite Ew; exact Hq]. }
      apply (proj2 (rz_det segs c _ _ Hb Hw' tr)). right. exact Hw.
Qed.

(** A trap that reads no bit: its one target, indexed by every word. *)
Lemma cpsI_of_cps_word : forall segs P (Q : config -> Prop), cps segs P Q -> cpsI segs P (fun (_ : list bool) => Q).
Proof.
  intros segs P Q H T c HP Hk.
  assert (H0 : rz segs c (T [])) by exact (H (T []) c HP (Hk [])).
  apply (rz_conseq' segs c _ _ H0). intros tr. split.
  - intros Ht. exists []. exact Ht.
  - intros [w Hw]. exact (proj2 (rz_det segs c _ _ H0 (H (T w) c HP (Hk w)) tr) Hw).
Qed.

Section TrapMF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
(** The runtime's model facts do not read the file system ([GzB/I_rtaGz.rta_with_fs] at RTA). *)
Hypothesis ARTW : forall Σ mo fs, ARTM RT Σ mo -> ARTM RT Σ (with_fs fs mo).

(** Every answer lps gives at a trap, as an index. *)
Definition ans (ms : machine_state) (mo : Model) (x8 : word) : Type :=
  { em : SyscallEffect * Model | syscall_spec (sys_input bsegs ms x8) mo (Ok (fst em) (snd em) []) }.

(** The two branches' targets at a trap of node [n] from the pinned model [mo0] ([b]: the refusal bit).  The step is
    the may-fail instance's [GzBInst/GzObsAW.gnstepAW] ([NodeObs.fdfs_node], lps's [nstep] and [nsafe]). *)
Definition trap_br (Σ : rts RT) (n : node) (mo0 : Model) (msT : machine_state) (b : bool) (c' : config) : Prop :=
  exists (eff : SyscallEffect) (mo1 : Model),
    gnstepAW n mo0 (strip eff) mo1 []
    /\ refused n mo0 (strip eff) = b /\ obsF mo1 (cfg_model c') /\ ASTA RT Σ (fun _ => True) (eq (nretA msT eff)) c'.

(** openat with a write-create word on a visible plain name, at a refusable node, from a pinned AST state: the
    refused answers and the others, one continuation each. *)
Lemma trap_openMF : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (fl : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NOpenF p fl) msT -> nsafe (NOpenF p fl) mo0 -> fs_refusable (NOpenF p fl) mo0 = true ->
  cps2 bsegs (eq ct) (trap_br Σ (NOpenF p fl) mo0 msT true) (trap_br Σ (NOpenF p fl) mo0 msT false).
Proof.
  intros Σ PMc mo0 msT [ms mo] p fl Hc Hat Hsafe Hrf0.
  pose proof (AST_off bsegs SEGTOP_A D_defs.asegs_below _ _ _ _ Hc) as HH. cbn [cfg_model] in HH.
  pose proof Hc as (Hmc & HPm & (HAR & _ & Hob) & _). cbn [cfg_ms cfg_model] in *.
  rewrite HPm in Hat.
  destruct (at_openF_transfer _ ms p fl HH Hat) as [Hat' Hvis].
  pose proof Hat' as (Hsvc & _).
  assert (Hsafe' : nsafe (NOpenF p fl) mo) by exact Hsafe.
  assert (Hrf : fs_refusable (NOpenF p fl) mo = true)
    by (rewrite <- (fs_refusable_obsF _ mo0 mo Hob); exact Hrf0).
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
  (* a node step at the trap's model is an answer, with the step's response once stripped *)
  assert (Hans : forall rsp m' evs, nstep (NOpenF p fl) mo rsp m' evs ->
            syscall_spec i mo (Ok (with_copyins R rsp) m' []) /\ evs = [] /\ strip (with_copyins R rsp) = rsp).
  { intros rsp m' evs H2. cbn [nstep] in H2.
    destruct (wcreate_res_ok_shape _ _ _ _ _ _ H2) as (Hev & (r & Er) & _). subst evs.
    split; [| split; [reflexivity | rewrite strip_with_copyins, Er; apply strip_mkEffect]].
    apply Hch. exists rsp. split; [exact H2|]. destruct (wcreate_res_shape _ _ _ _ H2) as (? & ? & ? & Ex & Hci).
    apply Ok_inj in Ex as (<- & _ & _). rewrite Hci, app_nil_r. reflexivity. }
  (* a refused answer and an unrefused one *)
  destruct (refused_exists (NOpenF p fl) mo Hrf) as (rsp1 & m1 & evs1 & Hn1 & Hr1).
  destruct (unrefused_exists (NOpenF p fl) mo eq_refl Hsafe') as (rsp2 & m2 & evs2 & Hn2 & Hr2).
  destruct (Hans _ _ _ Hn1) as (Hs1 & _ & Hst1).
  destruct (Hans _ _ _ Hn2) as (Hs2 & _ & Hst2).
  set (cls := fun k : ans ms mo (Z_to_bv 64 56) => refused (NOpenF p fl) mo (strip (fst (proj1_sig k)))).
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
    - intros tail Htl o. exact (openF_eqv tail ms mo p fl o Hat' Hsafe').
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros [[e m'] Hs]. exact Hs.
    - intros r Hr. destruct r as [e m' ev|].
      + pose proof (Hshape _ _ _ Hr) as (-> & _). exists (exist _ (e, m') Hr). reflexivity.
      + exfalso. apply Hch in Hr. destruct (wcreate_res_shape _ _ _ _ Hr) as (? & ? & ? & Ex & _). discriminate Ex.
    - intros [[e m'] Hs]. exact (proj1 (proj2 (proj2 (Hshape _ _ _ Hs)))).
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      apply io_eff_copyins, io_eff_mkEffect.
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
      rewrite !app_nil_r. exact (openF_reads_avoid _ ms p fl Hat' Hvis).
    - intros k. unfold K. rewrite HPm. reflexivity.
    - intros [[e m'] Hs]. unfold KM. cbn [proj1_sig fst snd] in *.
      destruct (Hshape _ _ _ Hs) as (_ & _ & _ & [-> | (fds & fs & ->)] & _).
      + split; [exact HAR| split; reflexivity].
      + split; [apply (af_with_fds RT AF); apply ARTW; exact HAR| split; reflexivity].
    - intros k. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds (snd (proj1_sig k)) = fds /\ m_fs (snd (proj1_sig k)) = fs)).
    - intros k. apply no_spurious_sysno. vm_compute. intuition congruence. }
  (* each branch: the step at the trap's model, then at the pinned one *)
  all: intros c' (k & Hck & Hk); destruct k as [[e m'] Hs]; unfold cls in Hck; cbn [proj1_sig fst snd] in *.
  all: destruct (Hshape _ _ _ Hs) as (_ & _ & _ & _ & Hb).
  all: assert (Hst : nstepF (NOpenF p fl) mo (strip e) m' []) by (split; [reflexivity | exact Hb]).
  all: destruct (nstepF_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1' & Ho1).
  all: unfold trap_br; exists e, mo1; split; [exact (conj (proj1 Hst1') (conj (proj2 Hst1') Hsafe))|].
  all: split; [rewrite (refused_obsF _ mo0 mo _ Hob); exact Hck|].
  all: destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  all: split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  all: split; [exact Hmc'|]; split; [exact HPm'|]; split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

(** The same openat at a node that is not refusable: one continuation for every answer (none refused). *)
Lemma trap_openMF0 : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (fl : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NOpenF p fl) msT -> nsafe (NOpenF p fl) mo0 -> fs_refusable (NOpenF p fl) mo0 = false ->
  cps bsegs (eq ct) (trap_br Σ (NOpenF p fl) mo0 msT false).
Proof.
  intros Σ PMc mo0 msT [ms mo] p fl Hc Hat Hsafe Hrf0.
  pose proof (AST_off bsegs SEGTOP_A D_defs.asegs_below _ _ _ _ Hc) as HH. cbn [cfg_model] in HH.
  pose proof Hc as (Hmc & HPm & (HAR & _ & Hob) & _). cbn [cfg_ms cfg_model] in *.
  rewrite HPm in Hat.
  destruct (at_openF_transfer _ ms p fl HH Hat) as [Hat' Hvis].
  pose proof Hat' as (Hsvc & _).
  assert (Hsafe' : nsafe (NOpenF p fl) mo) by exact Hsafe.
  pose proof (openF_char ms mo p fl Hat' Hsafe') as Hch.
  set (i := sys_input bsegs ms (Z_to_bv 64 56)) in *.
  set (R := open_reads i (areg ms 11)) in *.
  assert (Hshape : forall e m' ev, syscall_spec i mo (Ok e m' ev) ->
            ev = [] /\ (exists r, e = with_copyins R (mkEffect r [] [])) /\ vm_same mo m'
            /\ (m' = mo \/ exists fds fs, m' = with_fds fds (with_fs fs mo))
            /\ wcreate_res (Z.ldiff fl open_ignored_flags) p mo (Ok (strip e) m' ev)).
  { intros e m' ev Hs. apply Hch in Hs. destruct Hs as (core & Hb & ->).
    destruct (wcreate_res_ok_shape _ _ _ _ _ _ Hb) as (-> & (r & ->) & Hvm & Hm').
    split; [reflexivity|]. split; [exists r; rewrite app_nil_r; reflexivity|]. split; [exact Hvm|].
    split; [exact Hm'|]. exact Hb. }
  (* an answer: lps's unrefused step at the trap's model *)
  destruct (unrefused_exists (NOpenF p fl) mo eq_refl Hsafe') as (rsp2 & m2 & evs2 & Hn2 & _).
  cbn [nstep] in Hn2. destruct (wcreate_res_ok_shape _ _ _ _ _ _ Hn2) as (Hev & _). subst evs2.
  assert (Hs2 : syscall_spec i mo (Ok (with_copyins R rsp2) m2 [])).
  { apply Hch. exists rsp2. split; [exact Hn2|]. destruct (wcreate_res_shape _ _ _ _ Hn2) as (? & ? & ? & Ex & Hci).
    apply Ok_inj in Ex as (<- & _ & _). rewrite Hci, app_nil_r. reflexivity. }
  set (K := fun (k : ans ms mo (Z_to_bv 64 56)) (ms' : machine_state) => nretA msT (fst (proj1_sig k)) = ms').
  set (KM := fun (k : ans ms mo (Z_to_bv 64 56)) (mo' : Model) =>
               ARTM RT Σ mo' /\ obsF (snd (proj1_sig k)) mo').
  eapply cps_seq.
  { apply (ast_trapA_eqv bsegs SEGTOP_A (rt_allow RT Σ) (eq msT) (fun mo => ARTM RT Σ mo /\ pin PMc mo0 mo)
             (ans ms mo (Z_to_bv 64 56)) (exist _ (with_copyins R rsp2, m2) Hs2) K KM ms mo (Z_to_bv 64 56)
             (fun k => fst (proj1_sig k)) (fun k => snd (proj1_sig k)) Hc Hsvc).
    - intros tail Htl o. exact (openF_eqv tail ms mo p fl o Hat' Hsafe').
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros tail Htl e _. apply no_spurious_sysno. vm_compute. intuition congruence.
    - intros [[e m'] Hs]. exact Hs.
    - intros r Hr. destruct r as [e m' ev|].
      + pose proof (Hshape _ _ _ Hr) as (-> & _). exists (exist _ (e, m') Hr). reflexivity.
      + exfalso. apply Hch in Hr. destruct (wcreate_res_shape _ _ _ _ Hr) as (? & ? & ? & Ex & _). discriminate Ex.
    - intros [[e m'] Hs]. exact (proj1 (proj2 (proj2 (Hshape _ _ _ Hs)))).
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      apply io_eff_copyins, io_eff_mkEffect.
    - intros [[e m'] Hs]. cbn [proj1_sig fst snd] in *. destruct (Hshape _ _ _ Hs) as (_ & (r & ->) & _).
      unfold syscall_effect_accesses. cbn [eff_copyins eff_writes with_copyins app write_accesses].
      rewrite !app_nil_r. exact (openF_reads_avoid _ ms p fl Hat' Hvis).
    - intros k. unfold K. rewrite HPm. reflexivity.
    - intros [[e m'] Hs]. unfold KM. cbn [proj1_sig fst snd] in *.
      destruct (Hshape _ _ _ Hs) as (_ & _ & _ & [-> | (fds & fs & ->)] & _).
      + split; [exact HAR| split; reflexivity].
      + split; [apply (af_with_fds RT AF); apply ARTW; exact HAR| split; reflexivity].
    - intros k. unfold KM. apply mat_stable_and; [exact (af_mat_stable RT AF Σ)|].
      exact (mat_stable_obs (fun fds fs _ _ _ => m_fds (snd (proj1_sig k)) = fds /\ m_fs (snd (proj1_sig k)) = fs)).
    - intros k. apply no_spurious_sysno. vm_compute. intuition congruence. }
  intros T c' (k & Hk) Hk'. apply Hk'.
  destruct k as [[e m'] Hs]. cbn [proj1_sig fst snd] in *.
  destruct (Hshape _ _ _ Hs) as (_ & _ & _ & _ & Hb).
  assert (Hst : nstepF (NOpenF p fl) mo (strip e) m' []) by (split; [reflexivity | exact Hb]).
  destruct (nstepF_obs _ mo mo0 _ _ _ (obsF_sym' _ _ Hob) Hst) as (mo1 & Hst1 & Ho1).
  unfold trap_br. exists e, mo1. split; [exact (conj (proj1 Hst1) (conj (proj2 Hst1) Hsafe))|].
  split; [unfold refused; rewrite Hrf0; reflexivity|].
  destruct Hk as (Hmc' & HPm' & (HAR' & Hob') & HZ').
  split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho1) Hob')|].
  split; [exact Hmc'|]. split; [exact HPm'|]. split; [split; [exact HAR'| exact I]| exact HZ'].
Qed.

(** The openat's step read by a refusal word, at any node: one bit at a refusable one ([refused] = the word's head,
    the tail left over), none elsewhere (the whole word left over), as [GzA/WPathA.wpathA]'s [Vis] case. *)
Definition trap_wd (Σ : rts RT) (n : node) (mo0 : Model) (msT : machine_state) (w : list bool) (c' : config) : Prop :=
  exists (eff : SyscallEffect) (mo1 : Model) (w' : list bool),
    gnstepAW n mo0 (strip eff) mo1 []
    /\ (if fs_refusable n mo0 then refused n mo0 (strip eff) = hd false w /\ w' = tl w else w' = w)
    /\ obsF mo1 (cfg_model c') /\ ASTA RT Σ (fun _ => True) (eq (nretA msT eff)) c'.

(** A trap's two branches, then its one target when it is not refusable, read by every word. *)
Lemma trap_wd_of : forall (Σ : rts RT) n mo0 msT P,
  (fs_refusable n mo0 = true -> cps2 bsegs P (trap_br Σ n mo0 msT true) (trap_br Σ n mo0 msT false)) ->
  (fs_refusable n mo0 = false -> cps bsegs P (trap_br Σ n mo0 msT false)) ->
  cpsI bsegs P (trap_wd Σ n mo0 msT).
Proof.
  intros Σ n mo0 msT P H2 H1. destruct (fs_refusable n mo0) eqn:Hrf.
  - eapply cpsI_conseq; [exact (cpsI_of_cps2_word _ _ _ _ (H2 eq_refl)) | intros c E; exact E |].
    intros w c'. unfold trap_wd. rewrite Hrf.
    destruct (hd false w) eqn:Ew; intros (eff & mo1 & Hst & Hr & Ho & HA);
      exists eff, mo1, (tl w); (split; [exact Hst|]); (split; [split; [exact Hr | reflexivity]|]);
      (split; [exact Ho | exact HA]).
  - eapply cpsI_conseq; [exact (cpsI_of_cps_word _ _ _ (H1 eq_refl)) | intros c E; exact E |].
    intros w c' (eff & mo1 & Hst & _ & Ho & HA). unfold trap_wd. rewrite Hrf.
    exists eff, mo1, w. split; [exact Hst|]. split; [reflexivity|]. split; [exact Ho | exact HA].
Qed.

(** openat with a write-create word on a visible plain name, from a pinned AST state, read by every refusal word. *)
Lemma trap_openMW : forall (Σ : rts RT) (PMc : Model -> Prop) (mo0 : Model) (msT : machine_state) (ct : config)
    (p : list byte) (fl : Z),
  ASTA RT Σ (pin PMc mo0) (eq msT) ct ->
  at_node bsegs (NOpenF p fl) msT -> nsafe (NOpenF p fl) mo0 ->
  cpsI bsegs (eq ct) (trap_wd Σ (NOpenF p fl) mo0 msT).
Proof.
  intros Σ PMc mo0 msT ct p fl Hc Hat Hsafe. apply trap_wd_of.
  - exact (trap_openMF Σ PMc mo0 msT ct p fl Hc Hat Hsafe).
  - exact (trap_openMF0 Σ PMc mo0 msT ct p fl Hc Hat Hsafe).
Qed.

End TrapMF.
