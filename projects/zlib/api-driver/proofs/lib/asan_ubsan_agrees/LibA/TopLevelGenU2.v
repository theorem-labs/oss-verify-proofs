(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Frame Exec ITree Nodes RegsEquiv FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require SpinAlgU2 ShapeAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require SrzLift.                     
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition tfam : Type := ProcInput -> ExecEntry -> list event -> Prop.

Definition side_ok (segs : list Segment) (pc : N) (ph : PhdrInfo) (lim : Z) (T : tfam) : Prop :=
  forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
    trace_equiv (bh_traces (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp)) (T inp en)
    /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp).

(* [comment removed for export] *)
(*           sl1: the run reads the run's segment list (the image's segments and the vDSO pair, #2049          /
   lps         ), so the four observations are stated over [run_segments]. *)
Lemma run_init_config : forall segs pc ph lim en inp,
  run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp =
  let vsegs := run_segments segs inp (en_sp en) (en_mmap_base en) in
  let c0 := init_config vsegs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp in
  {| bh_traces := obs_trace_cfg vsegs alloc_forced_cfg c0;
     bh_errors := reaches_error_cfg vsegs alloc_forced_cfg c0;
     bh_all_errors := all_traces_error_cfg vsegs alloc_forced_cfg c0;
     bh_unmodeled := reaches_unmodeled_cfg vsegs alloc_forced_cfg c0 |}.
Proof. intros segs pc ph lim [sp brk mb rnd] inp. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem side_ok_equiv :
  forall (segsS : list Segment) (pcS : N) (phS : PhdrInfo)
         (segsT : list Segment) (pcT : N) (phT : PhdrInfo) (TS TT : tfam),
    side_ok segsS pcS phS source_alloc_limit TS ->
    side_ok segsT pcT phT target_alloc_limit TT ->
    (forall enS enT inp,
        valid_entry (mkImage segsS pcS phS) enS inp ->
        valid_entry (mkImage segsT pcT phT) enT inp ->
        valid_input_either inp ->
        trace_equiv (TS inp enS) (TT inp enT)) ->
    strong_universal_error_free_T_scfg alloc_forced_cfg (mkImage segsS pcS phS) (mkImage segsT pcT phT).
Proof.
  intros segsS pcS phS segsT pcT phT TS TT HS HT HEQ enS enT inp HvS HvT Hvi0.
  pose proof (valid_input_either_of_valid_input _ Hvi0) as Hvi.
  destruct (HS enS inp HvS Hvi) as [HtrS HerrS].
  destruct (HT enT inp HvT Hvi) as [HtrT HerrT].
  split; [exact HerrS|]. split; [exact HerrT|].
  eapply trace_equiv_trans; [exact HtrS|].
  eapply trace_equiv_trans; [exact (HEQ enS enT inp HvS HvT Hvi)|].
  apply trace_equiv_sym. exact HtrT.
Qed.

(* [comment removed for export] *)
Definition tfam_no_kill (T : tfam) : Prop :=
  forall inp en tr, T inp en tr -> forall sig fs, ~ In (KillEv sig fs) tr.

Lemma tfam_no_kill_tree : forall {R : Type} segs lim (t : prog_tree R),
  tfam_no_kill (fun inp en => tree_traces (t inp en) (mo0 segs lim en inp)).
Proof. intros R segs lim t inp en tr H. exact (tree_traces_no_kill _ _ _ H). Qed.

(* [comment removed for export] *)
Theorem side_ok_equiv_budgets_abort :
  forall (segsS : list Segment) (pcS : N) (phS : PhdrInfo)
         (segsT : list Segment) (pcT : N) (phT : PhdrInfo) (TS TT : tfam),
    side_ok segsS pcS phS source_alloc_limit TS ->
    side_ok segsT pcT phT target_alloc_limit TT ->
    tfam_no_kill TS ->
    (forall enS enT inp,
        valid_entry (mkImage segsS pcS phS) enS inp ->
        valid_entry (mkImage segsT pcT phT) enT inp ->
        valid_input_either inp ->
        trace_equiv (TS inp enS) (TT inp enT)) ->
    strong_universal_error_free_T_scfg_budgets_abort alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
      (mkImage segsS pcS phS) (mkImage segsT pcT phT).
Proof.
  intros segsS pcS phS segsT pcT phT TS TT HS HT HNK HEQ.
  cbv delta [ShippedBudgets.lim_source ShippedBudgets.lim_target].
  apply strong_universal_error_free_T_scfg_budgets_abort_of_scfg.
  intros enS enT inp HvS HvT Hvi0.
  pose proof (valid_input_either_of_valid_input_abort _ Hvi0) as Hvi.
  destruct (HS enS inp HvS Hvi) as [HtrS HerrS].
  destruct (HT enT inp HvT Hvi) as [HtrT HerrT].
  pose proof (HEQ enS enT inp HvS HvT Hvi) as Hst.
  split; [| split].
  - split; [exact HerrS|]. intros (tr & sig & fs & Hb & Hin).
    apply (proj1 (HtrS tr)) in Hb. exact (HNK _ _ _ Hb sig fs Hin).
  - split; [exact HerrT|]. intros (tr & sig & fs & Hb & Hin).
    apply (proj1 (HtrT tr)) in Hb. apply (proj2 (Hst tr)) in Hb. exact (HNK _ _ _ Hb sig fs Hin).
  - eapply trace_equiv_trans; [exact HtrS|].
    eapply trace_equiv_trans; [exact Hst|].
    apply trace_equiv_sym. exact HtrT.
Qed.

(* [comment removed for export] *)
Corollary side_ok_equiv_base :
  forall (segsS : list Segment) (pcS : N) (phS : PhdrInfo)
         (segsT : list Segment) (pcT : N) (phT : PhdrInfo) (TS TT : tfam),
    side_ok segsS pcS phS source_alloc_limit TS ->
    side_ok segsT pcT phT target_alloc_limit TT ->
    (forall enS enT inp,
        valid_entry (mkImage segsS pcS phS) enS inp ->
        valid_entry (mkImage segsT pcT phT) enT inp ->
        valid_input_either inp ->
        trace_equiv (TS inp enS) (TT inp enT)) ->
    strong_universal_T_scfg alloc_forced_cfg (mkImage segsS pcS phS) (mkImage segsT pcT phT).
Proof.
  intros segsS pcS phS segsT pcT phT TS TT HS HT HEQ enS enT inp HvS HvT Hvi.
  apply strong_equiv_error_free_scfg_implies. eapply side_ok_equiv; eauto.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma side_ok_of_tree_ok : forall {R : Type} segs pc ph lim (t : prog_tree R) (Q : R -> machine_state -> Prop),
  tree_ok segs pc ph lim t Q ->
  side_ok segs pc ph lim (fun inp en => tree_traces (t inp en) (mo0 segs lim en inp)).
Proof.
  intros R segs pc ph lim t Q HT en inp Hv Hi.
  destruct (HT en inp Hv Hi) as (Himpl & Hleaves & Hsafe).
  (*           sl1: TopLevel.run_of_tree (      ) takes the channel-reader and valid_image facts *)
  destruct (run_of_tree segs pc ph lim (t inp en) Q en inp Hv (valid_input_either_va_size _ Hi)
              (valid_input_either_reader _ Hi) (valid_input_either_image _ Hi) Himpl Hleaves Hsafe) as (Htr & Herr & _).
  split; [exact Htr| exact Herr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*           sl1: NEW. The side from a derivation over the RUN's segment list and the run's initial configuration. *)
Lemma side_ok_of_srealizes_run : forall segs pc ph lim (T : tfam),
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
      SpinAlgU2.srealizes (run_segments segs inp (en_sp en) (en_mmap_base en))
        (init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_brk en) (en_mmap_base en)
                     (en_draw en) lim inp) (T inp en)) ->
  side_ok segs pc ph lim T.
Proof.
  intros segs pc ph lim T H en inp Hv Hi. specialize (H en inp Hv Hi).
  rewrite run_init_config. cbv zeta. cbn [bh_traces bh_errors]. split.
  - intros tr. apply SpinAlgU2.srealizes_obs_iff. exact H.
  - eapply SpinAlgU2.srealizes_no_error. exact H.
Qed.

(*           sl1: STATEMENT CHANGED. The derivation over the image's own segments is carried to the run's list by
   SrzLift.srealizes_run_of_image, which needs: the image carries no vDSO text, and, at every SYSTEM CALL node of the
   derivation (relative to an invariant P the derivation keeps), the node keeps its shape when the ROM becomes the
   run's (the run's ROM also holds the vDSO text, which a call reading user memory there would see). *)
Lemma side_ok_of_srealizes : forall segs pc ph lim (T : tfam),
  (forall a, vdso_entry_fn segs a = None) ->
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
     exists P : config -> Prop,
       P (init_config segs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp)
       /\ (forall c I evs nx, P c -> ShapeAlgU2.node_ok segs c I evs nx -> forall i, P (nx i))
       /\ (forall c I evs nx, P c -> ShapeAlgU2.node_ok segs c I evs nx -> ms_svc_pending (cfg_ms c) <> None ->
             ShapeAlgU2.node_ok segs (SrzLift.setrom (seg_rom (run_segments segs inp (en_sp en) (en_mmap_base en))) c) I evs
               (fun i => SrzLift.setrom (seg_rom (run_segments segs inp (en_sp en) (en_mmap_base en))) (nx i)))
       /\ SpinAlgU2.srealizes segs (init_config segs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp)
            (T inp en)) ->
  side_ok segs pc ph lim T.
Proof.
  intros segs pc ph lim T NVE H. apply side_ok_of_srealizes_run.
  intros en inp Hv Hi. destruct (H en inp Hv Hi) as (P & P0 & HP & HROM & Hs).
  exact (SrzLift.srealizes_run_of_image segs pc ph lim en inp (T inp en) P NVE HP HROM P0 Hs).
Qed.

(* [comment removed for export] *)
(*           sl1: STATEMENT CHANGED (no user outside this text): over the run's list, as side_ok_of_srealizes_run. *)
Lemma side_ok_of_srealizes_eq : forall segs pc ph lim (T T' : tfam),
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
      SpinAlgU2.srealizes (run_segments segs inp (en_sp en) (en_mmap_base en))
        (init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_brk en) (en_mmap_base en)
                     (en_draw en) lim inp) (T' inp en)
      /\ ShapeAlgU2.t_eq (T' inp en) (T inp en)) ->
  side_ok segs pc ph lim T.
Proof.
  intros segs pc ph lim T T' H. apply side_ok_of_srealizes_run.
  intros en inp Hv Hi. destruct (H en inp Hv Hi) as [Hs Heq].
  eapply SpinAlgU2.srz_conseq; [exact Hs| exact Heq].
Qed.
