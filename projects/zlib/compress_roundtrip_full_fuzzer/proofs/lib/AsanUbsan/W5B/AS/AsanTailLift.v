(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_ubsan_agrees/W5B/AS/AsanTailLift.v, SHA-256
   3c27b95a2ef1e6981ba277b5588f7031fd4607757973bfb6e81d6ebea37062a3; it loads the files of this library and names them
   by path *)
(* Modified by Theorem Labs, 2027-01: it loads Core/PropExec.v in the place of Core/AS/PropExec.v, which had the same
   proofs and is gone. *)
(*          (          , Route W step 3c,          ): W5B/AS/AsanTailLift, the round trip's W5B ASan start-up engine
   over a RUN's segment list [SEGS ++ VT].  The form of        's D17b/AS/AsanTailLift (        , the api tree), on
   this tree's base.  The list-append fetch / decode lemmas, the ROM-replacement step lemma and the vDSO pair lemmas
   are TopLevel's own texts (TopLevel.v l.109-262, l.270-296, l.415-438), copied here under tl_ / msrom / _tl names:
   the engine files must not load TopLevel (its Lib/PropExec would make the short name PropExec ambiguous there).

   [Run.run_scfg] reads every step against [run_segments segs inp sp mbase] = [segs ++ vdso_segments ...], and the
   run's initial state carries that list's ROM.  The start-up checker ([AsanPlan.AP.check]) and every fact it
   tracks (cs_ok, know_ok, the hull) stay over the image's own list [SEGS]; only the derivation the soundness proof
   builds is over [SEGS ++ VT], with the run's ROM in each configuration.  Three facts carry it:

   (1) [srz_msteps_restricted_T_tl]: AsanAcctShape.srz_msteps_restricted_T with the derivation over [SEGS ++ VT].
       This tree's AS/AsanAcct Nodes section has no tail, so the induction is done here: the restricted run stays
       over [SEGS], each accounted step is the same over [SEGS ++ VT] ([mi_account_step_tl]);
   (2) [msteps_msrom]: a run of instruction steps never reads the ROM, so it carries to any other ROM;
   (3) [is_ecall_at_sound_tl] / [is_ecall_at_sound_tl2]: an ecall the checker found over [SEGS] is fetched the same
       over [SEGS ++ VT] (find_segment answers in [SEGS] first). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem DecodeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec ubsan_halts.GzW.S1.CatSim
  Asan.AS.ShapeAlg Asan.AS.AsanAcct Asan.AS.SpinAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanCore
  AsanUbsan.W5B.AS.AsanPlan.
Unset Lia Cache.
Import ListNotations.
Open Scope bv_scope.

(* ------------------------------------------------------------------------- *)
(* (0) A step over segs ++ tail (tail never executable): TopLevel's lemmas    *)
(* ------------------------------------------------------------------------- *)

Lemma tl_fs_app_some : forall segs tail a n s,
  find_segment segs a n = Some s -> find_segment (segs ++ tail) a n = Some s.
Proof.
  induction segs as [|s0 r IH]; intros tail a n s; [intro H; discriminate H|].
  cbn [find_segment app].
  match goal with |- context [if ?c then _ else _] => destruct c end; [auto| apply IH].
Qed.

Lemma tl_fs_app_none : forall segs tail a n,
  find_segment segs a n = None -> find_segment (segs ++ tail) a n = find_segment tail a n.
Proof.
  induction segs as [|s0 r IH]; intros tail a n; [intros _; reflexivity|].
  cbn [find_segment app].
  match goal with |- context [if ?c then _ else _] => destruct c end; [intro H; discriminate H| apply IH].
Qed.

Lemma tl_fs_in : forall l a n s, find_segment l a n = Some s -> In s l.
Proof.
  induction l as [|s0 r IH]; intros a n s; [intro H; discriminate H|].
  cbn [find_segment].
  match goal with |- context [if ?c then _ else _] => destruct c end.
  - intro H. injection H as <-. left. reflexivity.
  - intro H. right. exact (IH _ _ _ H).
Qed.

Lemma tl_mr_app : forall segs tail a n x,
  memory_read segs a n = Some x -> memory_read (segs ++ tail) a n = Some x.
Proof.
  intros segs tail a n x. unfold memory_read.
  destruct (find_segment segs (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E; [|intro H; discriminate H].
  rewrite (tl_fs_app_some segs tail _ _ _ E). auto.
Qed.

Lemma tl_ov_read_app : forall segs tail n m a bs,
  ov_read_bytes segs m a n = Some bs -> ov_read_bytes (segs ++ tail) m a n = Some bs.
Proof.
  intros segs tail n. induction n as [|n IH]; intros m a bs; cbn [ov_read_bytes]; [auto|].
  destruct (m a) as [b|].
  - destruct (ov_read_bytes segs m (a + 1) n) as [rest|] eqn:E1; [|intro H; discriminate H].
    rewrite (IH _ _ _ E1). auto.
  - destruct (memory_read segs a 1) as [[|b l]|] eqn:Emr; [intro H; discriminate H| |intro H; discriminate H].
    rewrite (tl_mr_app segs tail _ _ _ Emr).
    destruct (ov_read_bytes segs m (a + 1) n) as [rest|] eqn:E1; [|intro H; discriminate H].
    rewrite (IH _ _ _ E1). auto.
Qed.

Lemma tl_wview_app : forall segs tail m a b,
  wview segs m a = Some b -> wview (segs ++ tail) m a = Some b.
Proof.
  intros segs tail m a b. unfold wview. destruct (m a); [auto|].
  destruct (find_segment segs (bv_unsigned a) 1) as [s|] eqn:E; [|intro H; discriminate H].
  rewrite (tl_fs_app_some segs tail _ _ _ E). auto.
Qed.

Lemma tl_store_ok_app : forall segs tail m n a,
  store_ok segs m a n = true -> store_ok (segs ++ tail) m a n = true.
Proof.
  intros segs tail m n. induction n as [|n IH]; intros a; cbn [store_ok]; [auto|].
  destruct (wview segs m a) as [b|] eqn:E; [|intro H; discriminate H].
  rewrite (tl_wview_app segs tail m a b E). apply IH.
Qed.

Lemma tl_interp_app : forall segs tail t m r,
  interp_eff_accesses segs t m = MachineOk r -> interp_eff_accesses (segs ++ tail) t m = MachineOk r.
Proof.
  intros segs tail t. induction t as [c|c|c|c|c|c|n a k IH|n a v k IH]; intros m r; cbn [interp_eff_accesses];
    try (intro H; discriminate H); try (intro H; exact H).
  - destruct (ov_read_bytes segs m a (width_bytes n)) as [bs|] eqn:E.
    + rewrite (tl_ov_read_app segs tail _ _ _ _ E).
      lazymatch goal with |- context [interp_eff_accesses segs ?t0 ?m0] =>
        destruct (interp_eff_accesses segs t0 m0) as [rep| |] eqn:E2 end;
        [|intro H; discriminate H|intro H; discriminate H].
      rewrite (IH _ _ _ E2). auto.
    + destruct (range_meets_vvar segs a (width_bytes n)); intro H; discriminate H.
  - destruct (store_ok segs m a (width_bytes n)) eqn:E; [|intro H; discriminate H].
    rewrite (tl_store_ok_app segs tail _ _ _ E).
    lazymatch goal with |- context [interp_eff_accesses segs ?t0 ?m0] =>
      destruct (interp_eff_accesses segs t0 m0) as [rep| |] eqn:E2 end;
      [|intro H; discriminate H|intro H; discriminate H].
    rewrite (IH _ _ E2). auto.
Qed.

Lemma tl_decode_app : forall segs tail st w r,
  decode_exec_accesses segs st w = MachineOk r -> decode_exec_accesses (segs ++ tail) st w = MachineOk r.
Proof.
  intros segs tail st w r. unfold decode_exec_accesses.
  destruct (is_ecall w); [auto|].
  destruct (decode_any w) as [[i isz]|]; [|auto].
  lazymatch goal with |- context [interp_eff_accesses segs ?t0 ?m0] =>
    destruct (interp_eff_accesses segs t0 m0) as [rep| |] eqn:E end;
    [|intro H; discriminate H|intro H; discriminate H].
  rewrite (tl_interp_app segs tail _ _ _ E). auto.
Qed.

Lemma tl_fetch_failure_not_ok : forall segs m a st, fetch_failure segs m a <> MachineOk st.
Proof.
  intros segs m a st. unfold fetch_failure. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; discriminate.
Qed.

Section TLNonExecTail.
  Variables (segs tail : list Segment).
  Hypothesis NX : Forall (fun s => seg_executable s = false) tail.

  Lemma tl_code_read_app : forall a n, code_read (segs ++ tail) a n = code_read segs a n.
  Proof.
    intros a n. unfold code_read.
    destruct (find_segment segs (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E.
    - rewrite (tl_fs_app_some segs tail _ _ _ E). reflexivity.
    - rewrite (tl_fs_app_none segs tail _ _ E).
      destruct (find_segment tail (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E2; [|reflexivity].
      apply tl_fs_in in E2. rewrite Forall_forall in NX. rewrite (NX s E2). reflexivity.
  Qed.

  Lemma tl_code_read_ov_app : forall m a n, code_read_ov (segs ++ tail) m a n = code_read_ov segs m a n.
  Proof.
    intros m a n. unfold code_read_ov.
    destruct (find_segment segs (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E.
    - rewrite (tl_fs_app_some segs tail _ _ _ E). reflexivity.
    - rewrite (tl_fs_app_none segs tail _ _ E).
      destruct (find_segment tail (bv_unsigned a) (Z.of_N n)) as [s|] eqn:E2; [|reflexivity].
      apply tl_fs_in in E2. rewrite Forall_forall in NX. rewrite (NX s E2). reflexivity.
  Qed.

  Lemma tl_fetch_word_app : forall a, fetch_word (segs ++ tail) a = fetch_word segs a.
  Proof using segs tail NX. intros a. unfold fetch_word. rewrite tl_code_read_app. reflexivity. Qed.

  Lemma tl_fetch_word_ov_app : forall m a, fetch_word_ov (segs ++ tail) m a = fetch_word_ov segs m a.
  Proof using segs tail NX. intros m a. unfold fetch_word_ov. rewrite tl_code_read_ov_app. reflexivity. Qed.

  Lemma tl_fetch_half_any_app : forall m a, fetch_half_any (segs ++ tail) m a = fetch_half_any segs m a.
  Proof. intros m a. unfold fetch_half_any, fetch_half, fetch_half_ov. rewrite tl_code_read_app, tl_code_read_ov_app. reflexivity. Qed.

  Lemma tl_fetch_tail_any_app : forall m a, fetch_tail_any (segs ++ tail) m a = fetch_tail_any segs m a.
  Proof using segs tail NX. intros m a. unfold fetch_tail_any. rewrite !tl_fetch_half_any_app. reflexivity. Qed.

  Lemma tl_step_app : forall st st',
    RiscvSemantics.step segs st = MachineOk st' -> RiscvSemantics.step (segs ++ tail) st = MachineOk st'.
  Proof.
    intros st st'. unfold RiscvSemantics.step, step_accesses.
    rewrite tl_fetch_word_app, tl_fetch_word_ov_app, tl_fetch_tail_any_app.
    destruct (fetch_word segs (ms_pc st)) as [w|].
    { destruct (decode_exec_accesses segs st w) as [rep| |] eqn:E; cbn [drop_access_report]; intro H; try discriminate H.
      rewrite (tl_decode_app segs tail _ _ _ E). exact H. }
    destruct (fetch_word_ov segs (ms_mem st) (ms_pc st)) as [w|].
    { destruct (decode_exec_accesses segs st w) as [rep| |] eqn:E; cbn [drop_access_report]; intro H; try discriminate H.
      rewrite (tl_decode_app segs tail _ _ _ E). exact H. }
    destruct (fetch_tail_any segs (ms_mem st) (ms_pc st)) as [w|].
    { destruct (decode_exec_accesses segs st w) as [rep| |] eqn:E; cbn [drop_access_report]; intro H; try discriminate H.
      rewrite (tl_decode_app segs tail _ _ _ E). exact H. }
    destruct (fetch_failure segs (ms_mem st) (ms_pc st)) eqn:FF; cbn [drop_access_report]; intro H; try discriminate H.
    exfalso. exact (tl_fetch_failure_not_ok _ _ _ _ FF).
  Qed.
End TLNonExecTail.

Lemma step_accesses_tl : forall segs tail st rep,
  Forall (fun s => seg_executable s = false) tail ->
  step_accesses segs st = MachineOk rep -> step_accesses (segs ++ tail) st = MachineOk rep.
Proof.
  intros segs tail st rep NX. unfold step_accesses.
  rewrite (tl_fetch_word_app segs tail NX), (tl_fetch_word_ov_app segs tail NX),
    (tl_fetch_tail_any_app segs tail NX).
  destruct (fetch_word segs (ms_pc st)) as [w|].
  { destruct (decode_exec_accesses segs st w) as [r| |] eqn:E; intro Hm; try discriminate Hm.
    rewrite (tl_decode_app segs tail _ _ _ E). exact Hm. }
  destruct (fetch_word_ov segs (ms_mem st) (ms_pc st)) as [w|].
  { destruct (decode_exec_accesses segs st w) as [r| |] eqn:E; intro Hm; try discriminate Hm.
    rewrite (tl_decode_app segs tail _ _ _ E). exact Hm. }
  destruct (fetch_tail_any segs (ms_mem st) (ms_pc st)) as [w|].
  { destruct (decode_exec_accesses segs st w) as [r| |] eqn:E; intro Hm; try discriminate Hm.
    rewrite (tl_decode_app segs tail _ _ _ E). exact Hm. }
  destruct (fetch_failure segs (ms_mem st) (ms_pc st)) eqn:FF; intro Hm; try discriminate Hm.
  exfalso. exact (tl_fetch_failure_not_ok _ _ _ _ FF).
Qed.

Lemma mi_account_step_tl : forall segs tail ms model r,
  Forall (fun s => seg_executable s = false) tail ->
  mi_account_step segs ms model = MachineOk r -> mi_account_step (segs ++ tail) ms model = MachineOk r.
Proof.
  intros segs tail ms model r NX. unfold mi_account_step.
  destruct (step_accesses segs ms) as [rep| |] eqn:E; [|intro Hm; discriminate Hm|intro Hm; discriminate Hm].
  rewrite (step_accesses_tl segs tail ms rep NX E). auto.
Qed.

(* ------------------------------------------------------------------------- *)
(* (1) The restricted instruction run, derivation over segs ++ tail          *)
(* ------------------------------------------------------------------------- *)

Section Tail.
Variable segs : list Segment.
Variable H : word -> bool.
Hypothesis HH : H_off_segments segs H.
Hypothesis Hwx : wx_segs_nowrap segs.
Variable tail : list Segment.
Hypothesis Htail : Forall (fun s => seg_executable s = false) tail.

(* the one instruction node of AsanAcct.node_instr_restricted, over segs ++ tail *)
Lemma node_instr_tl : forall ms model ms1 model1,
  m_halted model = None -> ms_svc_pending ms = None ->
  mi_account_step segs ms model = MachineOk (ms1, model1) ->
  AsanAcct.node_ok (segs ++ tail) (mkCfg ms model) unit (fun _ => []) (fun _ => mkCfg ms1 model1).
Proof.
  intros ms model ms1 model1 Hh Hsvc Hacc.
  pose proof (mi_account_step_tl segs tail ms model _ Htail Hacc) as Hacc'.
  split.
  - intros []. apply sstep_cfg_instr; [exact Hh | exact Hsvc | exact Hacc'].
  - intros e st Hss. exists tt.
    exact (AsanAcct.sstep_instr_det (segs ++ tail) ms model _ _ e st Hsvc Hacc' (sstep_cfg_sub _ _ _ _ _ Hss)).
Qed.

(* AsanAcct.rz_msteps_restricted, with the derivation over segs ++ tail *)
Theorem srz_msteps_restricted_tl : forall T A msr0 msr',
  msteps segs msr0 msr' ->
  forall ms model,
  msr0 = restrict H ms ->
  lazy_cover H (m_vm_lazy model) A -> A_wf A -> MInv A model ->
  m_halted model = None ->
  (forall model', MInv A model' -> same_but_materialized model model' ->
                  srealizes (segs ++ tail) (mkCfg (unrestrict H (ms_mem ms) msr') model') T) ->
  srealizes (segs ++ tail) (mkCfg ms model) T.
Proof.
  intros T A msr0 msr' Hms.
  induction Hms as [msr | msr msr1 msr2 Hsvc Hstep Hrest IH];
    intros ms model -> Hcov Hwf Hinv Hh Hk.
  - specialize (Hk model Hinv (same_but_materialized_refl model)).
    rewrite unrestrict_restrict in Hk. exact Hk.
  - rewrite restrict_svc_pending in Hsvc.
    destruct (node_instr_restricted segs H HH Hwx A ms msr1 model Hcov Hwf Hinv Hh Hsvc Hstep)
      as (model1 & Hinv1 & Hsame1 & Hcl1 & Hacc1 & _).
    apply (srz_silent1 (segs ++ tail) _ _ T (node_instr_tl ms model _ _ Hh Hsvc Hacc1)).
    pose proof (same_but_materialized_frame model model1 Hsame1) as Hfr.
    apply (IH (unrestrict H (ms_mem ms) msr1) model1).
    + symmetry. apply restrict_unrestrict_clean. exact Hcl1.
    + replace (m_vm_lazy model1) with (m_vm_lazy model) by (symmetry; apply Hfr). exact Hcov.
    + exact Hwf.
    + exact Hinv1.
    + replace (m_halted model1) with (m_halted model) by (symmetry; apply Hfr). exact Hh.
    + intros model' Hinv' Hsame'.
      rewrite unrestrict_mem, unrestrict_munrestrict.
      apply Hk; [exact Hinv' | exact (same_but_materialized_trans _ _ _ Hsame1 Hsame')].
Qed.

(* AsanAcctShape.srz_msteps_restricted_T, with the derivation over segs ++ tail *)
Theorem srz_msteps_restricted_T_tl : forall A ms msr' model T,
  lazy_cover H (m_vm_lazy model) A -> A_wf A -> MInv A model ->
  m_halted model = None ->
  msteps segs (restrict H ms) msr' ->
  (forall model',
      MInv A model' -> same_but_materialized model model' ->
      hclean H msr' ->
      srealizes (segs ++ tail) (mkCfg (unrestrict H (ms_mem ms) msr') model') T) ->
  srealizes (segs ++ tail) (mkCfg ms model) T.
Proof using segs H HH Hwx tail Htail.
  intros A ms msr' model T Hcov Hwf Hinv Hh Hms Hk.
  pose proof (msteps_hclean segs H HH Hwx _ _ Hms (restrict_hclean H ms)) as Hcl.
  apply (srz_msteps_restricted_tl T A (restrict H ms) msr' Hms ms model eq_refl Hcov Hwf Hinv Hh).
  intros model' Hinv' Hsame'. exact (Hk model' Hinv' Hsame' Hcl).
Qed.
End Tail.

(* ------------------------------------------------------------------------- *)
(* (2) Instruction runs do not read the ROM                                   *)
(* ------------------------------------------------------------------------- *)

(* A machine state with its ROM replaced (the same record update as TopLevel's set_rom, named apart). *)
Definition msrom (r : word -> option byte) (ms : machine_state) : machine_state :=
  {| ms_regs := ms_regs ms; ms_fregs := ms_fregs ms; ms_pc_val := ms_pc_val ms;
     ms_svc_pending := ms_svc_pending ms; ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms;
     ms_mem := ms_mem ms; ms_rom := r |}.

Lemma dec_msrom : forall sg r st w st',
  drop_access_report (decode_exec_accesses sg st w) = MachineOk st' ->
  drop_access_report (decode_exec_accesses sg (msrom r st) w) = MachineOk (msrom r st').
Proof.
  intros sg r st w st'. unfold decode_exec_accesses.
  cbn [msrom ms_regs ms_fregs ms_pc_val ms_fcsr ms_resv ms_mem ms_rom ms_svc_pending].
  destruct (is_ecall w).
  - cbn [drop_access_report access_value]. intro H. injection H as <-. reflexivity.
  - destruct (decode_any w) as [[i isz]|]; [|destruct (is_defined_illegal w); cbn [drop_access_report]; intro H; discriminate H].
    lazymatch goal with |- context [interp_eff_accesses sg ?t0 ?m0] =>
      destruct (interp_eff_accesses sg t0 m0) as [rep| |] end;
      [| cbn [drop_access_report]; intro H; discriminate H | cbn [drop_access_report]; intro H; discriminate H].
    destruct (access_value _ rep) as [c m']. cbn [drop_access_report access_value].
    intro H. injection H as <-. reflexivity.
Qed.

Lemma step_msrom : forall sg r st st',
  RiscvSemantics.step sg st = MachineOk st' -> RiscvSemantics.step sg (msrom r st) = MachineOk (msrom r st').
Proof.
  intros sg r st st'. unfold RiscvSemantics.step, step_accesses.
  change (ms_pc (msrom r st)) with (ms_pc st). change (ms_mem (msrom r st)) with (ms_mem st).
  destruct (fetch_word sg (ms_pc st)) as [w|]; [apply dec_msrom|].
  destruct (fetch_word_ov sg (ms_mem st) (ms_pc st)) as [w|]; [apply dec_msrom|].
  destruct (fetch_tail_any sg (ms_mem st) (ms_pc st)) as [w|]; [apply dec_msrom|].
  destruct (fetch_failure sg (ms_mem st) (ms_pc st)) eqn:FF; cbn [drop_access_report]; intro H; try discriminate H.
  exfalso. exact (tl_fetch_failure_not_ok _ _ _ _ FF).
Qed.

Lemma msteps_msrom : forall sg r ms ms', msteps sg ms ms' -> msteps sg (msrom r ms) (msrom r ms').
Proof.
  intros sg r ms ms' Hm. induction Hm as [ms0 | ms0 ms1 ms2 Hs Hst Hrest IH].
  - apply mst_refl.
  - eapply mst_step; [exact Hs | apply step_msrom; exact Hst | exact IH].
Qed.

(* ------------------------------------------------------------------------- *)
(* (2b) The run's list and initial configuration                              *)
(* ------------------------------------------------------------------------- *)

(* the vDSO pair is never executable, and no reservation of the binary (TopLevel's vdso_nonexec /
   run_segments_reserved) *)
Local Transparent vdso_segments.

Lemma vdso_nx_tl : forall kb (sp mbase : word),
  Forall (fun s => seg_executable s = false) (vdso_segments kb sp mbase).
Proof.
  intros kb sp mbase. unfold vdso_segments. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; repeat constructor.
Qed.

Lemma run_segments_reserved_tl : forall segs inp (sp mbase : word),
  segments_reserved (run_segments segs inp sp mbase) = segments_reserved segs.
Proof.
  (* [Run.segments_reserved]'s filter is stdpp's (over [Is_true]), so the stdpp lemma is named *)
  intros segs inp sp mbase. unfold segments_reserved, run_segments.
  rewrite list_basics.list.filter_app.
  match goal with |- context [?F (vdso_segments ?kb ?s ?m)] =>
    replace (F (vdso_segments kb s m)) with (@nil Segment)
      by (unfold vdso_segments; cbv zeta; match goal with |- context [if ?c then _ else _] => destruct c end;
          reflexivity)
  end.
  rewrite app_nil_r. reflexivity.
Qed.

Global Opaque vdso_segments.

(* the run's initial configuration is the binary's with the run's ROM (at a launch's explicit sp / brk / mmap base /
   draw) *)
Lemma init_config_run_tl : forall segs pc ph (sp brk mbase : word) draw lim inp,
  init_config (run_segments segs inp sp mbase) pc ph sp brk mbase draw lim inp
  = mkCfg (msrom (seg_rom (run_segments segs inp sp mbase)) (cfg_ms (init_config segs pc ph sp brk mbase draw lim inp)))
          (cfg_model (init_config segs pc ph sp brk mbase draw lim inp)).
Proof.
  intros segs pc ph sp brk mbase draw lim inp. unfold init_config.
  rewrite (run_segments_reserved_tl segs inp sp mbase). reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* (3) The ecall the checker found, fetched over segs ++ tail                  *)
(* ------------------------------------------------------------------------- *)

Lemma fetch_word_app_some : forall segs tail a w,
  fetch_word segs a = Some w -> fetch_word (segs ++ tail) a = Some w.
Proof.
  intros segs tail a w. unfold fetch_word, code_read.
  destruct (negb (Z.eqb (bv_unsigned a mod 2) 0)%Z); [intro Hq; discriminate Hq|].
  destruct (find_segment segs (bv_unsigned a) (Z.of_N 4)) as [s|] eqn:E; [|intro Hq; discriminate Hq].
  rewrite (tl_fs_app_some segs tail _ _ _ E). exact (fun Hq => Hq).
Qed.

Import AX2 AP.
Open Scope Z_scope.

(* the shape of AsanNodesLibE.is_ecall_at_sound, fetch over SEGS ++ VT *)
Lemma is_ecall_at_sound_tl : forall SEGS VT cs,
  is_ecall_at SEGS cs = true ->
  0 <= pc cs /\ pc cs + 4 < two64 /\
  exists w, fetch_word (SEGS ++ VT) (Z_to_bv 64 (pc cs)) = Some w /\ is_ecall w = true.
Proof.
  intros SEGS VT cs Hq. unfold is_ecall_at in Hq.
  apply andb_prop in Hq as [Hq Hf]. apply andb_prop in Hq as [H0 H4].
  apply Z.leb_le in H0. apply Z.ltb_lt in H4.
  destruct (fetch_word SEGS (Z_to_bv 64 (pc cs))) as [w|] eqn:Hw; [|discriminate].
  repeat split; try assumption. exists w. split; [apply fetch_word_app_some; exact Hw | exact Hf].
Qed.

(* the shape of AsanNodesMmLib.is_ecall_at_sound, fetch over SEGS ++ VT *)
Lemma is_ecall_at_sound_tl2 : forall SEGS VT cs, is_ecall_at SEGS cs = true ->
  exists w, fetch_word (SEGS ++ VT) (Z_to_bv 64 (pc cs)) = Some w /\ is_ecall w = true /\ 0 <= pc cs /\ pc cs + 4 < 2 ^ 64.
Proof.
  intros SEGS VT cs Hq. destruct (is_ecall_at_sound_tl SEGS VT cs Hq) as (H0 & H4 & w & Hf & He).
  exists w. unfold two64 in H4. auto.
Qed.
