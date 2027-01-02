(* SPDX-License-Identifier: MIT *)
(*         (          ): the ASan start-up engine over a RUN's segment list [SEGS ++ VT].

   [Run.run_scfg] reads every step against [run_segments segs inp sp mbase] = [segs ++ vdso_segments ...], and the
   run's initial state carries that list's ROM.  The start-up checker ([AsanPlan.AP.check]) and every fact it
   tracks (cs_ok, know_ok, the hull) stay over the image's own list [SEGS]; only the derivation the soundness proof
   builds is over [SEGS ++ VT], with the run's ROM in each configuration.  Three facts carry it:

   (1) [srz_msteps_restricted_T_tl]: AsanAcctShape.srz_msteps_restricted_T with the derivation over [SEGS ++ VT]
       (AsanAcct's Nodes section already takes a never-executable tail: the restricted run stays over [SEGS]);
   (2) [msteps_msrom]: a run of instruction steps never reads the ROM, so it carries to any other ROM;
   (3) [is_ecall_at_sound_tl] / [is_ecall_at_sound_tl2]: an ecall the checker found over [SEGS] is fetched the same
       over [SEGS ++ VT] (find_segment answers in [SEGS] first). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import PropExec CatSim ShapeAlgU2 AsanAcct SpinAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
Unset Lia Cache.
Import ListNotations.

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

Theorem srz_msteps_restricted_T_tl : forall A ms msr' model T,
  lazy_cover H (m_vm_lazy model) A -> A_wf A -> MInv A model ->
  m_halted model = None ->
  msteps segs (restrict H ms) msr' ->
  (forall model',
      MInv A model' -> same_but_materialized model model' ->
      hclean H msr' ->
      srealizes (segs ++ tail) (mkCfg (unrestrict H (ms_mem ms) msr') model') T) ->
  srealizes (segs ++ tail) (mkCfg ms model) T.
Proof.
  intros A ms msr' model T.
  exact (rz_msteps_restricted' segs H HH Hwx tail Htail (fun c => srealizes (segs ++ tail) c T)
           (fun c c' Hn Hr => srz_silent1 (segs ++ tail) c c' T Hn Hr) A ms msr' model).
Qed.
End Tail.

(* ------------------------------------------------------------------------- *)
(* (2) Instruction runs do not read the ROM                                   *)
(* ------------------------------------------------------------------------- *)

(* A machine state with its ROM replaced (the same record update as TopLevel.set_rom, named apart). *)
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
  - cbn [drop_access_report access_value]. intro Hq. injection Hq as <-. reflexivity.
  - destruct (decode_any w) as [[i isz]|]; [|destruct (is_defined_illegal w); cbn [drop_access_report]; intro Hq; discriminate Hq].
    lazymatch goal with |- context [interp_eff_accesses sg ?t0 ?m0] =>
      destruct (interp_eff_accesses sg t0 m0) as [rep| |] end;
      [| cbn [drop_access_report]; intro Hq; discriminate Hq | cbn [drop_access_report]; intro Hq; discriminate Hq].
    destruct (access_value _ rep) as [c m']. cbn [drop_access_report access_value].
    intro Hq. injection Hq as <-. reflexivity.
Qed.

Lemma step_msrom : forall sg r st st',
  RiscvSemantics.step sg st = MachineOk st' -> RiscvSemantics.step sg (msrom r st) = MachineOk (msrom r st').
Proof.
  intros sg r st st'. unfold RiscvSemantics.step, step_accesses.
  change (ms_pc (msrom r st)) with (ms_pc st). change (ms_mem (msrom r st)) with (ms_mem st).
  destruct (fetch_word sg (ms_pc st)) as [w|]; [apply dec_msrom|].
  destruct (fetch_word_ov sg (ms_mem st) (ms_pc st)) as [w|]; [apply dec_msrom|].
  destruct (fetch_tail_any sg (ms_mem st) (ms_pc st)) as [w|]; [apply dec_msrom|].
  destruct (fetch_failure sg (ms_mem st) (ms_pc st)) eqn:FF; cbn [drop_access_report]; intro Hq; try discriminate Hq.
  exfalso. exact (ac_fetch_failure_not_ok _ _ _ _ FF).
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

(* the vDSO pair is never executable (TopLevel.vdso_nonexec, named apart) *)
Local Transparent vdso_segments.
Lemma vdso_nx_tl : forall kb (sp mbase : word),
  Forall (fun s => seg_executable s = false) (vdso_segments kb sp mbase).
Proof.
  intros kb sp mbase. unfold vdso_segments. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; repeat constructor.
Qed.

(* the pair is no reservation of the binary (TopLevel.run_segments_reserved, named apart) *)
Lemma run_segments_reserved_tl : forall segs inp (sp mbase : word),
  segments_reserved (run_segments segs inp sp mbase) = segments_reserved segs.
Proof.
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

(* the run's initial configuration is the binary's with the run's ROM (SrzLift.init_config_run, at a launch's
   explicit sp / brk / mmap base / draw) *)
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
  rewrite (ac_fs_app_some segs tail _ _ _ E). exact (fun Hq => Hq).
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
