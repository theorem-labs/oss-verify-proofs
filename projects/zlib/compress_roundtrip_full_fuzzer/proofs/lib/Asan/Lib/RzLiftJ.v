(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*            (          ,          ): Lib/RzLiftJ, carrying AS/ShapeAlg.realizes from a binary's own segment list
   to the run's (image ++ vDSO pair), with the run's ROM.  A PORT of          's LibA/SrzLift (        , MIT, written
   for SpinAlgU2.srealizes): the same two steps, (1) the segment list with the state unchanged ([realizes_app]; the
   vDSO pair is neither executable nor writable) and (2) the ROM ([realizes_rom]; a machine step never reads the ROM
   and keeps it, a system-call node carries its own certificate [ShapeAlg.rz_cert], ruling    ).  Changes against the
   donor: the list-append step lemmas come from TopLevel's NonExecTail section ([step_accesses_app_nx],
   [mi_account_step_app_nx] below); [sys_blind] is stated at the node's own model, so Lib/RomBlind's [blind] gives
   its first half and [spurious_of_blind] its second.             (   ): the donor's invariant P and its hypothesis
   HROM are gone; the lift needs only that the new ROM extends the config's ([RomBlind.mext]). *)

From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem DecodeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.TopLevel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore Core.FO.RzCfg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.RomBlind.

Import ListNotations.
Open Scope bv_scope.

(* the step over a list with a non-executable tail: TopLevel's fetch and decode lemmas, at the accounting step *)
Lemma step_accesses_app_nx : forall segs tail st rep,
  Forall (fun s => seg_executable s = false) tail ->
  step_accesses segs st = MachineOk rep -> step_accesses (segs ++ tail) st = MachineOk rep.
Proof.
  intros segs tail st rep NX. unfold step_accesses.
  rewrite (fetch_word_app segs tail NX), (fetch_word_ov_app segs tail NX), (fetch_tail_any_app segs tail NX).
  destruct (fetch_word segs (ms_pc st)) as [w|].
  { destruct (decode_exec_accesses segs st w) as [r| |] eqn:E; intro Hm; try discriminate Hm.
    rewrite (decode_app segs tail _ _ _ E). exact Hm. }
  destruct (fetch_word_ov segs (ms_mem st) (ms_pc st)) as [w|].
  { destruct (decode_exec_accesses segs st w) as [r| |] eqn:E; intro Hm; try discriminate Hm.
    rewrite (decode_app segs tail _ _ _ E). exact Hm. }
  destruct (fetch_tail_any segs (ms_mem st) (ms_pc st)) as [w|].
  { destruct (decode_exec_accesses segs st w) as [r| |] eqn:E; intro Hm; try discriminate Hm.
    rewrite (decode_app segs tail _ _ _ E). exact Hm. }
  destruct (fetch_failure segs (ms_mem st) (ms_pc st)) eqn:FF; intro Hm; try discriminate Hm.
  exfalso. exact (fetch_failure_not_ok _ _ _ _ FF).
Qed.

Lemma mi_account_step_app_nx : forall segs tail ms model r,
  Forall (fun s => seg_executable s = false) tail ->
  mi_account_step segs ms model = MachineOk r -> mi_account_step (segs ++ tail) ms model = MachineOk r.
Proof.
  intros segs tail ms model r NX. unfold mi_account_step.
  destruct (step_accesses segs ms) as [rep| |] eqn:E; [|intro Hm; discriminate Hm|intro Hm; discriminate Hm].
  rewrite (step_accesses_app_nx segs tail ms rep NX E). auto.
Qed.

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
  Proof using segs NVE.
    intros cfg ms mo NE Hh Hp.
    destruct (mi_account_step segs ms mo) as [r| |] eqn:E; [exists r; reflexivity| |].
    - exfalso. apply (NE []). eapply sstep_cfg_instr_fault; eassumption.
    - exfalso. apply (NE []). eapply sstep_cfg_instr_unmodeled; [eassumption|eassumption|eassumption|apply NVE].
  Qed.

  Lemma sstep_app_fwd : forall cfg c e c',
    sstep_cfg segs cfg c e (SNext c') -> sstep_cfg (segs ++ vt) cfg c e (SNext c').
  Proof.
    intros cfg c e c' H. inversion H; subst.
    - eapply sstep_cfg_instr; [eassumption|eassumption|]. apply mi_account_step_app_nx; assumption.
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
      pose proof (mi_account_step_app_nx segs vt ms model r NX Er) as Er'.
      eapply sstep_cfg_instr; [eassumption|eassumption|]. rewrite Er. congruence.
    - (* instr fault *)
      destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (mi_account_step_app_nx segs vt ms model r NX Er) as Er'. congruence.
    - (* instr unmodeled *)
      destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (mi_account_step_app_nx segs vt ms model r NX Er) as Er'. congruence.
    - destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (mi_account_step_app_nx segs vt ms model r NX Er) as Er'. congruence.
    - destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (mi_account_step_app_nx segs vt ms model r NX Er) as Er'. congruence.
    - destruct (acct_ok_of_no_err cfg ms model NE ltac:(assumption) ltac:(assumption)) as [r Er].
      pose proof (mi_account_step_app_nx segs vt ms model r NX Er) as Er'. congruence.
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

  (* the certificate: [sys_input] does not see the vDSO pair (not writable) *)
  Lemma rz_cert_app : forall c, rz_cert segs c -> rz_cert (segs ++ vt) c.
  Proof.
    intros c Hc x8 Hx Hne r Hr o. rewrite !sys_input_app. exact (Hc x8 Hx Hne r Hr o).
  Qed.

  Theorem realizes_app : forall c T, realizes segs c T -> realizes (segs ++ vt) c T.
  Proof using segs vt NX NW NVE.
    intros c T H. induction H as [c I evs nx T i0 Hnode Hcert Hcont IH | c Hh | c T T' H IH Heq].
    - exact (rz_node (segs ++ vt) c I evs nx T i0 (node_ok_app c I evs nx Hnode) (rz_cert_app c Hcert) IH).
    - exact (rz_halt (segs ++ vt) c Hh).
    - exact (rz_conseq (segs ++ vt) c T T' IH Heq).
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

Lemma set_rom_eta : forall ms, set_rom (ms_rom ms) ms = ms.
Proof. intros []. reflexivity. Qed.

(* a machine step keeps the ROM *)
Lemma acct_keep_rom : forall S ms mo ms' mo', mi_account_step S ms mo = MachineOk (ms', mo') -> ms_rom ms' = ms_rom ms.
Proof.
  intros S ms mo ms' mo' H.
  pose proof (acct_rom_ok S (ms_rom ms) ms mo ms' mo' H) as H2. rewrite set_rom_eta in H2. rewrite H in H2.
  exact (f_equal (fun x => match x with MachineOk (a, _) => ms_rom a | _ => ms_rom ms end) H2).
Qed.

Lemma effect_keep_rom : forall ms eff, ms_rom (advance_past_svc (apply_effect ms eff)) = ms_rom ms.
Proof. intros ms eff. rewrite <- (set_rom_eta ms) at 1. rewrite apply_effect_rom. reflexivity. Qed.

Lemma mext_trans : forall a b c, RomBlind.mext a b -> RomBlind.mext b c -> RomBlind.mext a c.
Proof. intros a b c H1 H2 x y H. exact (H2 x y (H1 x y H)). Qed.

Lemma spurious_of_blind : forall segs ms mo x8 r, RomBlind.blind segs ms mo x8 r ->
  forall eff, spurious_refusal_cfg alloc_forced_cfg (sys_input segs (set_rom r ms) x8) mo eff
              <-> spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff.
Proof.
  intros segs ms mo x8 r Hb eff. unfold spurious_refusal_cfg. split.
  - intros (A & B & e' & m' & ev' & C & D). split; [exact A|]. split; [exact B|].
    exists e', m', ev'. split; [apply Hb; exact C| exact D].
  - intros (A & B & e' & m' & ev' & C & D). split; [exact A|]. split; [exact B|].
    exists e', m', ev'. split; [apply Hb; exact C| exact D].
Qed.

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
  Definition sys_blind (ms : machine_state) (mo : Model) (x8 : word) : Prop :=
    (forall o, syscall_spec (sys_input segs (set_rom r ms) x8) mo o <-> syscall_spec (sys_input segs ms x8) mo o)
    /\ (forall eff, spurious_refusal_cfg alloc_forced_cfg (sys_input segs (set_rom r ms) x8) mo eff
                        <-> spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo eff).

  Lemma node_ok_rom_sys : forall ms mo x8 I evs nx,
    ms_svc_pending ms = Some x8 -> sys_blind ms mo x8 ->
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
  (* a node keeps the ROM (the vDSO entry arm is excluded by [NVE]) *)
  Lemma sstep_keep_rom : forall cfg c e c', sstep_cfg segs cfg c e (SNext c') -> ms_rom (cfg_ms c') = ms_rom (cfg_ms c).
  Proof.
    intros cfg c e c' H. inversion H; subst; cbn [cfg_ms];
      first [ reflexivity
            | (match goal with Hv : vdso_entry_fn segs _ = Some _ |- _ => rewrite NVE in Hv; discriminate Hv end)
            | (eapply acct_keep_rom; eassumption)
            | apply effect_keep_rom ].
  Qed.

  Lemma node_ok_rom_keep : forall c I evs nx, node_ok segs c I evs nx -> forall i, ms_rom (cfg_ms (nx i)) = ms_rom (cfg_ms c).
  Proof. intros c I evs nx [HS _] i. exact (sstep_keep_rom _ _ _ _ (HS i)). Qed.

  (* the certificate under the new ROM: both ROMs extend the config's, so both answer as the config's own *)
  Lemma rz_cert_rom : forall c, rz_cert segs c -> RomBlind.mext (ms_rom (cfg_ms c)) r -> rz_cert segs (setrom r c).
  Proof.
    intros [ms mo] Hc Hm x8 Hx Hne r2 Hr2 o.
    exact (iff_trans (Hc x8 Hx Hne r2 (mext_trans (ms_rom ms) r r2 Hm Hr2) o) (iff_sym (Hc x8 Hx Hne r Hm o))).
  Qed.

  (* The ROM lift of a derivation: every system-call node holds its certificate (   ), the ROM is kept along the
     derivation, so the only premise is that [r] extends the start config's ROM. *)
  Theorem realizes_rom : forall c T, realizes segs c T -> RomBlind.mext (ms_rom (cfg_ms c)) r ->
    realizes segs (setrom r c) T.
  Proof using segs r NVE.
    intros c T H. induction H as [c I evs nx T i0 Hnode Hcert Hcont IH | c Hh | c T T' H IH Heq]; intros Hm.
    - apply (rz_node segs (setrom r c) I evs (fun i => setrom r (nx i)) T i0).
      + destruct c as [ms mo]. destruct (ms_svc_pending ms) as [x8|] eqn:Ep.
        * apply (node_ok_rom_sys ms mo x8 I evs nx Ep); [| exact Hnode].
          assert (Hb : RomBlind.blind segs ms mo x8 r).
          { destruct (Z.eq_dec (bv_unsigned x8) 93%Z) as [E|N1]; [exact (RomBlind.blind_93 segs ms mo x8 r E)|].
            destruct (Z.eq_dec (bv_unsigned x8) 94%Z) as [E|N2]; [exact (RomBlind.blind_94 segs ms mo x8 r E)|].
            assert (Hne : ~
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.GzW.S1.ExitSim.is_exit_no x8)
              by (intros [E|E]; [exact (N1 E)| exact (N2 E)]).
            exact (Hcert x8 Ep Hne r Hm). }
          split; [exact Hb| exact (spurious_of_blind segs ms mo x8 r Hb)].
        * apply node_ok_rom_instr; [exact Ep| exact Hnode].
      + exact (rz_cert_rom c Hcert Hm).
      + intros i. apply IH. rewrite (node_ok_rom_keep c I evs nx Hnode i). exact Hm.
    - apply rz_halt. exact Hh.
    - eapply rz_conseq; [exact (IH Hm)| exact Heq].
  Qed.
End Rom.

(* ------------------------------------------------------------------------- *)
(* Both, and the run's initial configuration                                  *)
(* ------------------------------------------------------------------------- *)

Theorem realizes_lift : forall segs vt (r : word -> option byte),
  Forall (fun s => seg_executable s = false) vt ->
  Forall (fun s => seg_writable s = false) vt ->
  (forall a, vdso_entry_fn segs a = None) ->
  forall c T, realizes segs c T -> RomBlind.mext (ms_rom (cfg_ms c)) r -> realizes (segs ++ vt) (setrom r c) T.
Proof.
  intros segs vt r NX NW NVE c T H Hm.
  apply (realizes_app segs vt NX NW NVE).
  exact (realizes_rom segs r NVE c T H Hm).
Qed.

Lemma mext_seg_rom_app : forall segs tail, RomBlind.mext (seg_rom segs) (seg_rom (segs ++ tail)).
Proof.
  intros segs tail a b. unfold seg_rom. cbv beta.
  destruct (memory_read segs a 1) as [[|b0 l]|] eqn:E; [intro H; discriminate H| |intro H; discriminate H].
  rewrite (mr_app segs tail _ _ _ E). auto.
Qed.

(* the lift at a config whose ROM is the image's own, to the image ++ a tail list with that list's ROM *)
Theorem realizes_lift_img : forall segs vt c T,
  Forall (fun s => seg_executable s = false) vt ->
  Forall (fun s => seg_writable s = false) vt ->
  (forall a, vdso_entry_fn segs a = None) ->
  ms_rom (cfg_ms c) = seg_rom segs ->
  realizes segs c T -> realizes (segs ++ vt) (setrom (seg_rom (segs ++ vt)) c) T.
Proof.
  intros segs vt c T NX NW NVE Hr H.
  apply (realizes_lift segs vt _ NX NW NVE c T H). rewrite Hr. apply mext_seg_rom_app.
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

(* The run's realizes from the binary's: the form LibA/TopLevelGenU2 uses. *)
Theorem realizes_run_of_image : forall segs pc ph lim (en : ExecEntry) inp T,
  (forall a, vdso_entry_fn segs a = None) ->
  realizes segs (init_config segs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp) T ->
  realizes (run_segments segs inp (en_sp en) (en_mmap_base en))
            (init_config (run_segments segs inp (en_sp en) (en_mmap_base en)) pc ph (en_sp en) (en_brk en)
                         (en_mmap_base en) (en_draw en) lim inp) T.
Proof.
  intros segs pc ph lim en inp T NVE H.
  rewrite init_config_run. unfold run_segments.
  apply (realizes_lift segs _ _ (vdso_nonexec _ _ _) (vdso_segments_nonwritable _ _ _) NVE _ _ H).
  exact (mext_seg_rom_app segs _).
Qed.


(* The run's list at a config whose ROM is the image's (the main stage of a round-trip ASan top,    ): the
   config is the same up to the ROM, which becomes the run's. *)
Theorem realizes_run_img : forall segs inp (sp mbase : word) c T,
  (forall a, vdso_entry_fn segs a = None) ->
  ms_rom (cfg_ms c) = seg_rom segs ->
  realizes segs c T -> realizes (run_segments segs inp sp mbase) (setrom (seg_rom (run_segments segs inp sp mbase)) c) T.
Proof.
  intros segs inp sp mbase c T NVE Hr H. unfold run_segments.
  exact (realizes_lift_img segs _ c T (vdso_nonexec _ _ _) (vdso_segments_nonwritable _ _ _) NVE Hr H).
Qed.

(* the same read at the run's own config [c'] (its ROM is the run's): the image-ROM config is [setrom (seg_rom segs) c'] *)
Theorem realizes_run_at : forall segs inp (sp mbase : word) c' T,
  (forall a, vdso_entry_fn segs a = None) ->
  ms_rom (cfg_ms c') = seg_rom (run_segments segs inp sp mbase) ->
  realizes segs (setrom (seg_rom segs) c') T -> realizes (run_segments segs inp sp mbase) c' T.
Proof.
  intros segs inp sp mbase c' T NVE Hr H.
  pose proof (realizes_run_img segs inp sp mbase (setrom (seg_rom segs) c') T NVE (@eq_refl _ (seg_rom segs)) H) as H2.
  replace (setrom (seg_rom (run_segments segs inp sp mbase)) (setrom (seg_rom segs) c')) with c' in H2; [exact H2|].
  destruct c' as [[R F p s rv fc m ro] mo]. cbn [cfg_ms ms_rom] in Hr. subst ro. reflexivity.
Qed.


(* ------------------------------------------------------------------------- *)
(* The node-local blindness from Lib/RomBlind                                 *)
(* ------------------------------------------------------------------------- *)

Lemma sys_blind_of_blind : forall segs ms mo x8 r, RomBlind.blind segs ms mo x8 r -> sys_blind segs r ms mo x8.
Proof. intros segs ms mo x8 r Hb. split; [exact Hb| exact (spurious_of_blind segs ms mo x8 r Hb)]. Qed.
