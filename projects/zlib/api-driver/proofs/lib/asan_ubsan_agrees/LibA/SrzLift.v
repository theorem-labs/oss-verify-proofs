(* SPDX-License-Identifier: MIT *)
(*           (          ): carrying SpinAlgU2.srealizes from a binary's own segments to the run's segments.

   [Run.run_scfg] reads every step against [run_segments segs inp sp mbase] = [segs ++ vdso_segments ...], and the
   initial state's ROM is that list's ([Run.init_config] over the run's list).  Two facts carry a derivation over:

   (1) THE SEGMENT LIST, the state unchanged ([srealizes_app]).  The vDSO pair is neither executable nor writable,
       so a machine step that succeeds over [segs] succeeds the same way over [segs ++ vt] (AsanAcct's
       mi_account_step_app_nx), and the writable view a system call is handed is the same function
       ([sys_input_app]).  A node's completeness clause excludes every failing step over [segs], so nothing new
       appears over [segs ++ vt].  This needs only that [segs] itself carries no vDSO text ([NVE]).

   (2) THE ROM ([srealizes_rom]).  A machine step never reads [ms_rom] (both directions: [acct_rom]), so an
       instruction node keeps its shape under any ROM ([node_ok_rom_instr]).  A SYSTEM CALL node reads user memory
       through [ms_read_byte], which falls back to the ROM; over the run's list the ROM also holds the vDSO text, so
       a call whose source buffer met that text would answer differently.  Whether it does is a fact about the
       node, not about the lift: [srealizes_rom] takes it per syscall node as the hypothesis HROM, relative to any
       invariant P the derivation keeps.  [node_ok_rom_sys] discharges HROM at a node whose specification answers
       the same under the two read views (BL), e.g. a call that reads no user memory.

   [srealizes_lift] chains (2) then (1); [init_config_run] states the run's initial configuration as the binary's
   with the run's ROM. *)

From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import ShapeAlgU2 SpinAlgU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AsanAcct.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition setrom (r : word -> option byte) (c : config) : config :=
  mkCfg (set_rom r (cfg_ms c)) (cfg_model c).

(* [NVE] below, from a computable fact: an image whose segments carry no vDSO text (for a concrete list,
   [vdso_text_seg segs = None] closes by computation). *)
Lemma vdso_entry_fn_none : forall segs, vdso_text_seg segs = None -> forall a, vdso_entry_fn segs a = None.
Proof. intros segs H a. unfold vdso_entry_fn, vdso_image. rewrite H. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* (1) The segment list                                                       *)
(* ------------------------------------------------------------------------- *)

Section Seg.
  Variables segs vt : list Segment.
  Hypothesis NX : Forall (fun s => seg_executable s = false) vt.
  Hypothesis NW : Forall (fun s => seg_writable s = false) vt.
  Hypothesis NVE : forall a, vdso_entry_fn segs a = None.

  Lemma wview_app_eq : forall m a, wview (segs ++ vt) m a = wview segs m a.
  Proof.
    intros m a. unfold wview. destruct (m a) as [b|]; [reflexivity|].
    destruct (find_segment segs (bv_unsigned a) 1) as [s|] eqn:E.
    - rewrite (fs_app_some segs vt _ _ _ E). reflexivity.
    - rewrite (fs_app_none segs vt _ _ E).
      destruct (find_segment vt (bv_unsigned a) 1) as [s|] eqn:E2; [|reflexivity].
      apply fs_in in E2. rewrite Forall_forall in NW. rewrite (NW s E2). reflexivity.
  Qed.

  Lemma sys_input_app : forall ms x8, sys_input (segs ++ vt) ms x8 = sys_input segs ms x8.
  Proof.
    intros ms x8. unfold sys_input, ms_writable_byte. f_equal.
    apply functional_extensionality. intros a. apply wview_app_eq.
  Qed.

  (* a configuration with no failing step over [segs] *)
  Definition no_err (cfg : SpuriousCfg) (c : config) : Prop :=
    forall e, ~ sstep_cfg segs cfg c e SError.

  Lemma acct_ok_of_no_err : forall cfg ms mo,
    no_err cfg (mkCfg ms mo) -> m_halted mo = None -> ms_svc_pending ms = None ->
    exists r, mi_account_step segs ms mo = MachineOk r.
  Proof.
    intros cfg ms mo NE Hh Hp.
    destruct (mi_account_step segs ms mo) as [r| |] eqn:E; [exists r; reflexivity| |].
    - exfalso. apply (NE []). eapply sstep_cfg_instr_fault; eassumption.
    - exfalso. apply (NE []). eapply sstep_cfg_instr_unmodeled; [eassumption|eassumption|eassumption|apply NVE].
  Qed.

  Lemma sstep_app_fwd : forall cfg c e c',
    sstep_cfg segs cfg c e (SNext c') -> sstep_cfg (segs ++ vt) cfg c e (SNext c').
  Proof.
    intros cfg c e c' H. inversion H; subst.
    - eapply sstep_cfg_instr; [eassumption|eassumption|]. apply AsanAcct.mi_account_step_app_nx; assumption.
    - match goal with Hv : vdso_entry_fn segs _ = Some _ |- _ => rewrite NVE in Hv; discriminate Hv end.
    - eapply sstep_cfg_syscall; try eassumption; rewrite sys_input_app; eassumption.
    - eapply sstep_cfg_exit; try eassumption; rewrite sys_input_app; eassumption.
    - eapply sstep_cfg_killed; try eassumption; rewrite sys_input_app; eassumption.
  Qed.

  Lemma sstep_app_back : forall cfg c e st,
    no_err cfg c -> sstep_cfg (segs ++ vt) cfg c e st -> sstep_cfg segs cfg c e st.
  Proof.
    intros cfg c e st NE H. inversion H; subst.
    - (* instr *)
      destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (AsanAcct.mi_account_step_app_nx segs vt ms model r NX Er) as Er'.
      eapply sstep_cfg_instr; [eassumption|eassumption|]. rewrite Er. congruence.
    - (* instr fault *)
      destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (AsanAcct.mi_account_step_app_nx segs vt ms model r NX Er) as Er'. congruence.
    - (* instr unmodeled *)
      destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (AsanAcct.mi_account_step_app_nx segs vt ms model r NX Er) as Er'. congruence.
    - destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (AsanAcct.mi_account_step_app_nx segs vt ms model r NX Er) as Er'. congruence.
    - destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (AsanAcct.mi_account_step_app_nx segs vt ms model r NX Er) as Er'. congruence.
    - destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (AsanAcct.mi_account_step_app_nx segs vt ms model r NX Er) as Er'. congruence.
    - rewrite sys_input_app in *. eapply sstep_cfg_syscall; eassumption.
    - rewrite sys_input_app in *. eapply sstep_cfg_syscall_materialization_fault; eassumption.
    - rewrite sys_input_app in *. eapply sstep_cfg_exit; eassumption.
    - rewrite sys_input_app in *. eapply sstep_cfg_killed; eassumption.
    - rewrite sys_input_app in *. eapply sstep_cfg_syscall_unmodeled; eassumption.
  Qed.

  Lemma node_ok_no_err : forall S c I evs nx, node_ok S c I evs nx -> forall e, ~ sstep_cfg S alloc_forced_cfg c e SError.
  Proof. intros S c I evs nx [_ HC] e H. destruct (HC e SError H) as (i & _ & Hi). discriminate Hi. Qed.

  Lemma node_ok_app : forall c I evs nx, node_ok segs c I evs nx -> node_ok (segs ++ vt) c I evs nx.
  Proof.
    intros c I evs nx Hn. pose proof (node_ok_no_err segs c I evs nx Hn) as NE. destruct Hn as [HS HC]. split.
    - intros i. apply sstep_app_fwd. apply HS.
    - intros e st H. apply HC. apply sstep_app_back; [exact NE| exact H].
  Qed.

  Theorem srealizes_app : forall c T, srealizes segs c T -> srealizes (segs ++ vt) c T.
  Proof.
    intros c T H. induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq].
    - exact (srz_node (segs ++ vt) c I evs nx T i0 (node_ok_app c I evs nx Hnode) IH).
    - exact (srz_halt (segs ++ vt) c Hh).
    - exact (srz_conseq (segs ++ vt) c T T' IH Heq).
  Qed.
End Seg.

(* ------------------------------------------------------------------------- *)
(* (2) The ROM                                                                *)
(* ------------------------------------------------------------------------- *)

Definition mr_rom (r : word -> option byte) (x : machine_result (access_report machine_state))
    : machine_result (access_report machine_state) :=
  match x with
  | MachineOk rep => MachineOk (@mkAccessReport machine_state (set_rom r (@access_value _ rep)) (@accessed_ranges _ rep))
  | MachineFault => MachineFault
  | MachineUnmodeled => MachineUnmodeled
  end.

Lemma dec_rom : forall S r st w,
  decode_exec_accesses S (set_rom r st) w = mr_rom r (decode_exec_accesses S st w).
Proof.
  intros S r st w. unfold decode_exec_accesses.
  cbn [set_rom ms_regs ms_fregs ms_pc_val ms_fcsr ms_resv ms_mem ms_rom ms_svc_pending].
  destruct (is_ecall w); [reflexivity|].
  destruct (decode_any w) as [[i isz]|]; [|destruct (is_defined_illegal w); reflexivity].
  lazymatch goal with |- context [interp_eff_accesses S ?t0 ?m0] =>
    destruct (interp_eff_accesses S t0 m0) as [rep| |] end; [|reflexivity|reflexivity].
  destruct (access_value _ rep) as [c m']. reflexivity.
Qed.

Lemma step_accesses_rom : forall S r st,
  step_accesses S (set_rom r st) = mr_rom r (step_accesses S st).
Proof.
  intros S r st. unfold step_accesses.
  change (ms_pc (set_rom r st)) with (ms_pc st). change (ms_mem (set_rom r st)) with (ms_mem st).
  destruct (fetch_word S (ms_pc st)) as [w|]; [apply dec_rom|].
  destruct (fetch_word_ov S (ms_mem st) (ms_pc st)) as [w|]; [apply dec_rom|].
  destruct (fetch_tail_any S (ms_mem st) (ms_pc st)) as [w|]; [apply dec_rom|].
  destruct (fetch_failure S (ms_mem st) (ms_pc st)) as [st'| |] eqn:FF; [|reflexivity|reflexivity].
  exfalso. exact (fetch_failure_not_ok _ _ _ _ FF).
Qed.

Lemma acct_rom : forall S r ms mo,
  mi_account_step S (set_rom r ms) mo =
  match mi_account_step S ms mo with
  | MachineOk (ms', mo') => MachineOk (set_rom r ms', mo')
  | MachineFault => MachineFault
  | MachineUnmodeled => MachineUnmodeled
  end.
Proof.
  intros S r ms mo. unfold mi_account_step. rewrite step_accesses_rom.
  destruct (step_accesses S ms) as [rep| |]; cbn [mr_rom]; [|reflexivity|reflexivity].
  cbn [accessed_ranges access_value].
  destruct (materialize_model_accesses mo (@accessed_ranges _ rep)); reflexivity.
Qed.

Lemma acct_rom_ok : forall S r ms mo ms' mo',
  mi_account_step S ms mo = MachineOk (ms', mo') -> mi_account_step S (set_rom r ms) mo = MachineOk (set_rom r ms', mo').
Proof. intros S r ms mo ms' mo' H. rewrite acct_rom, H. reflexivity. Qed.

Lemma apply_effect_rom : forall r ms eff,
  advance_past_svc (apply_effect (set_rom r ms) eff) = set_rom r (advance_past_svc (apply_effect ms eff)).
Proof. intros r ms eff. reflexivity. Qed.

Section Rom.
  Variable segs : list Segment.
  Variable r : word -> option byte.
  Hypothesis NVE : forall a, vdso_entry_fn segs a = None.

  Ltac unify_x8 :=
    repeat match goal with
    | Hp : ms_svc_pending ?m = Some ?z, Hx : ms_svc_pending ?m = Some ?y |- _ =>
        lazymatch y with z => fail | _ => rewrite Hp in Hx; injection Hx as Hx; subst y end
    end.

  Lemma node_ok_rom_instr : forall c I evs nx,
    ms_svc_pending (cfg_ms c) = None ->
    node_ok segs c I evs nx -> node_ok segs (setrom r c) I evs (fun i => setrom r (nx i)).
  Proof.
    intros [ms mo] I evs nx Hp Hn. cbn [cfg_ms] in Hp.
    pose proof (node_ok_no_err segs (mkCfg ms mo) I evs nx Hn) as NE.
    destruct Hn as [HS HC]. split.
    - intros i. specialize (HS i). remember (nx i) as ci eqn:Eci. remember (evs i) as ei eqn:Eei. clear Eci Eei.
      inversion HS; subst; try congruence;
        try (match goal with Hv : vdso_entry_fn segs _ = Some _ |- _ => rewrite NVE in Hv; discriminate Hv end).
      cbn [setrom cfg_ms cfg_model].
      eapply sstep_cfg_instr; [eassumption|exact Hp| apply acct_rom_ok; eassumption].
    - intros e st H. cbn [setrom cfg_ms cfg_model] in H.
      assert (Hp' : ms_svc_pending (set_rom r ms) = None) by exact Hp.
      assert (Hh : m_halted mo = None).
      { inversion H; subst; assumption. }
      destruct (acct_ok_of_no_err segs NVE alloc_forced_cfg ms mo NE Hh Hp) as [[ms1 mo1] Er].
      assert (Er' : mi_account_step segs (set_rom r ms) mo = MachineOk (set_rom r ms1, mo1)).
      { rewrite acct_rom, Er. reflexivity. }
      assert (Hst0 : sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) [] (SNext (mkCfg ms1 mo1))).
      { eapply sstep_cfg_instr; eassumption. }
      destruct (HC _ _ Hst0) as (i & Hei & Hci).
      inversion H; subst; try congruence.
      match goal with Hm : mi_account_step segs (set_rom r ms) mo = MachineOk _ |- _ =>
        rewrite Er' in Hm; injection Hm as Hm1 Hm2; subst end.
      exists i. split; [exact Hei|]. injection Hci as Hci. rewrite <- Hci. reflexivity.
  Qed.

  (* a syscall node whose specification answers the same under the two read views *)
  Definition sys_blind (ms : machine_state) (x8 : word) : Prop :=
    (forall mo o, syscall_spec (sys_input segs (set_rom r ms) x8) mo o <-> syscall_spec (sys_input segs ms x8) mo o)
    /\ (forall mo eff, spurious_refusal_cfg alloc_forced_cfg (sys_input segs (set_rom r ms) x8) mo eff
                        <-> spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff).

  Lemma node_ok_rom_sys : forall ms mo x8 I evs nx,
    ms_svc_pending ms = Some x8 -> sys_blind ms x8 ->
    node_ok segs (mkCfg ms mo) I evs nx -> node_ok segs (setrom r (mkCfg ms mo)) I evs (fun i => setrom r (nx i)).
  Proof.
    intros ms mo x8 I evs nx Hp [BS BR] Hn.
    assert (Hp' : ms_svc_pending (set_rom r ms) = Some x8) by exact Hp.
    pose proof (node_ok_no_err segs (mkCfg ms mo) I evs nx Hn) as NE.
    destruct Hn as [HS HC]. split.
    - intros i. specialize (HS i). remember (nx i) as ci eqn:Eci. remember (evs i) as ei eqn:Eei. clear Eci Eei.
      inversion HS; subst; try congruence; unify_x8.
      + match goal with |- context [setrom r (mkCfg (advance_past_svc (apply_effect ?m ?ef)) ?m2)] =>
          change (setrom r (mkCfg (advance_past_svc (apply_effect m ef)) m2))
            with (mkCfg (advance_past_svc (apply_effect (set_rom r m) ef)) m2) end.
        change (setrom r (mkCfg ms mo)) with (mkCfg (set_rom r ms) mo).
        eapply sstep_cfg_syscall; [eassumption|exact Hp'| apply BS; eassumption | rewrite BR; eassumption
                                  | eassumption | eassumption].
      + eapply sstep_cfg_exit; [eassumption|exact Hp'| apply BS; eassumption | eassumption | eassumption].
      + eapply sstep_cfg_killed; [eassumption|exact Hp'| apply BS; eassumption | eassumption].
    - intros e st H. cbn [setrom cfg_ms cfg_model] in H.
      inversion H; subst; try congruence; unify_x8.
      + match goal with |- exists i, ?ev = evs i /\ SNext (mkCfg (advance_past_svc (apply_effect _ ?ef)) ?m2) = _ =>
          assert (S0 : sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) ev
                         (SNext (mkCfg (advance_past_svc (apply_effect ms ef)) m2))) end.
        { eapply sstep_cfg_syscall; [eassumption|exact Hp| apply BS; eassumption | rewrite <- BR; eassumption
                                    | eassumption | eassumption]. }
        destruct (HC _ _ S0) as (i & Hei & Hci). exists i. split; [exact Hei|].
        injection Hci as Hci. rewrite <- Hci. cbn [setrom cfg_ms cfg_model]. rewrite apply_effect_rom. reflexivity.
      + exfalso. apply (NE []).
        eapply sstep_cfg_syscall_materialization_fault; [eassumption|exact Hp| apply BS; eassumption
                                                       | rewrite <- BR; eassumption | eassumption | eassumption].
      + match goal with |- exists i, ?ev = evs i /\ SNext (mkCfg _ ?m2) = _ =>
          assert (S0 : sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) ev (SNext (mkCfg ms m2))) end.
        { eapply sstep_cfg_exit; [eassumption|exact Hp| apply BS; eassumption | eassumption | eassumption]. }
        destruct (HC _ _ S0) as (i & Hei & Hci). exists i. split; [exact Hei|].
        injection Hci as Hci. rewrite <- Hci. reflexivity.
      + match goal with |- exists i, ?ev = evs i /\ SNext (mkCfg _ ?m2) = _ =>
          assert (S0 : sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) ev (SNext (mkCfg ms m2))) end.
        { eapply sstep_cfg_killed; [eassumption|exact Hp| apply BS; eassumption | eassumption]. }
        destruct (HC _ _ S0) as (i & Hei & Hci). exists i. split; [exact Hei|].
        injection Hci as Hci. rewrite <- Hci. reflexivity.
      + exfalso. apply (NE []).
        eapply sstep_cfg_syscall_unmodeled; [eassumption|exact Hp| apply BS; eassumption].
  Qed.
  (* The ROM lift of a derivation, relative to an invariant [P] the nodes keep; the syscall nodes are the
     hypothesis HROM. *)
  Theorem srealizes_rom : forall (P : config -> Prop),
    (forall c I evs nx, P c -> node_ok segs c I evs nx -> forall i, P (nx i)) ->
    (forall c I evs nx, P c -> node_ok segs c I evs nx -> ms_svc_pending (cfg_ms c) <> None ->
       node_ok segs (setrom r c) I evs (fun i => setrom r (nx i))) ->
    forall c T, srealizes segs c T -> P c -> srealizes segs (setrom r c) T.
  Proof.
    intros P HP HROM c T H. induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq]; intros Pc.
    - apply (srz_node segs (setrom r c) I evs (fun i => setrom r (nx i)) T i0).
      + destruct (ms_svc_pending (cfg_ms c)) as [x8|] eqn:Ep.
        * apply HROM; [exact Pc| exact Hnode| rewrite Ep; discriminate].
        * apply node_ok_rom_instr; [exact Ep| exact Hnode].
      + intros i. apply IH. exact (HP c I evs nx Pc Hnode i).
    - apply srz_halt. exact Hh.
    - eapply srz_conseq; [exact (IH Pc)| exact Heq].
  Qed.
End Rom.

(* ------------------------------------------------------------------------- *)
(* Both, and the run's initial configuration                                  *)
(* ------------------------------------------------------------------------- *)

Theorem srealizes_lift : forall segs vt (r : word -> option byte) (P : config -> Prop),
  Forall (fun s => seg_executable s = false) vt ->
  Forall (fun s => seg_writable s = false) vt ->
  (forall a, vdso_entry_fn segs a = None) ->
  (forall c I evs nx, P c -> node_ok segs c I evs nx -> forall i, P (nx i)) ->
  (forall c I evs nx, P c -> node_ok segs c I evs nx -> ms_svc_pending (cfg_ms c) <> None ->
     node_ok segs (setrom r c) I evs (fun i => setrom r (nx i))) ->
  forall c T, srealizes segs c T -> P c -> srealizes (segs ++ vt) (setrom r c) T.
Proof.
  intros segs vt r P NX NW NVE HP HROM c T H Pc.
  apply (srealizes_app segs vt NX NW NVE).
  exact (srealizes_rom segs r NVE P HP HROM c T H Pc).
Qed.

Local Transparent vdso_segments.
Lemma vdso_segments_nonwritable : forall kb (sp mbase : word),
  Forall (fun s => seg_writable s = false) (vdso_segments kb sp mbase).
Proof.
  intros kb sp mbase. unfold vdso_segments. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; repeat constructor.
Qed.
Global Opaque vdso_segments.

Lemma init_config_run : forall segs pc ph lim (en : ExecEntry) inp,
  init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_brk en) (en_mmap_base en)
              (en_draw en) lim inp
  = setrom (seg_rom (run_segments segs inp (en_sp en) (en_mmap_base en)))
           (init_config segs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp).
Proof.
  intros segs pc ph lim en inp. unfold init_config.
  rewrite (run_segments_reserved segs inp (en_sp en) (en_mmap_base en)). reflexivity.
Qed.

(* The run's srealizes from the binary's: the form LibA/TopLevelGenU2 uses. *)
Theorem srealizes_run_of_image : forall segs pc ph lim (en : ExecEntry) inp T (P : config -> Prop),
  (forall a, vdso_entry_fn segs a = None) ->
  (forall c I evs nx, P c -> node_ok segs c I evs nx -> forall i, P (nx i)) ->
  (forall c I evs nx, P c -> node_ok segs c I evs nx -> ms_svc_pending (cfg_ms c) <> None ->
     node_ok segs (setrom (seg_rom (run_segments segs inp (en_sp en) (en_mmap_base en))) c) I evs
             (fun i => setrom (seg_rom (run_segments segs inp (en_sp en) (en_mmap_base en))) (nx i))) ->
  P (init_config segs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp) ->
  srealizes segs (init_config segs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp) T ->
  srealizes (run_segments segs inp (en_sp en) (en_mmap_base en))
            (init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_brk en)
                         (en_mmap_base en) (en_draw en) lim inp) T.
Proof.
  intros segs pc ph lim en inp T P NVE HP HROM P0 H.
  rewrite init_config_run. unfold run_segments.
  apply (srealizes_lift segs _ _ P (vdso_nonexec _ _ _) (vdso_segments_nonwritable _ _ _) NVE HP HROM _ _ H P0).
Qed.
