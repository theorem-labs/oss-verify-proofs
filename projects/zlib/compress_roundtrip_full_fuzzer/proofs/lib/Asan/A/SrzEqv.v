(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.SpinAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Common.RegEqv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore Core.FO.FOStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.FO.RzCfg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section Eqv.
Variable segs : list Segment.

Definition ms_with_regs (ms : machine_state) (R : bvmap 5 word) : machine_state :=
  {| ms_regs := R; ms_fregs := ms_fregs ms; ms_pc_val := ms_pc_val ms; ms_svc_pending := ms_svc_pending ms;
     ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms; ms_mem := ms_mem ms; ms_rom := ms_rom ms |}.

(**         (7706 move): the step relation gained the vDSO arms.  The draw of a vDSO call at [ms] (the model's
    [vdso_post] reads it from the registers, the frame below sp and the call's result). *)
Definition vdso_left_at (ms : machine_state) (m : Model) (r : word) :=
  Vdso.vdr_draw (m_vdso m) (Vdso.vdr_calls (m_vdso m)) (vdso_read_regs ms)
    (vdso_read_frame (ms_read_byte ms) (ms_sp ms - Z_to_bv 64 (Z.of_N (vdso_frame segs))) (N.to_nat (vdso_frame segs)))
    r.

(** The register file a vDSO call with result [r] leaves at [ms]. *)
Definition vdso_regs_at (ms : machine_state) (m : Model) (r : word) : bvmap 5 word :=
  bvmap_set 10 r (ms_regs (vdso_write_regs ms Vdso.vdso_caller_saved (Vdso.vl_regs (vdso_left_at ms m r)))).

Definition succ_eqv (c2 x : config) : config :=
  match ms_svc_pending (cfg_ms c2) with
  | None => match mi_account_step segs (cfg_ms c2) (cfg_model c2) with
            | MachineOk (ms', mo') => mkCfg ms' mo'
            | MachineUnmodeled =>
                mkCfg (ms_with_regs (cfg_ms x) (vdso_regs_at (cfg_ms c2) (cfg_model c2) (reg_get (ms_regs (cfg_ms x)) 10)))
                      (cfg_model x)
            | _ => x
            end
  | Some _ => match ms_svc_pending (cfg_ms x) with
              | None => mkCfg (ms_with_regs (cfg_ms x) (ms_regs (set_reg (cfg_ms c2) 10 (reg_get (ms_regs (cfg_ms x)) 10))))
                              (cfg_model x)
              | Some _ => mkCfg (cfg_ms c2) (cfg_model x)
              end
  end.

Lemma reg_get_set_same : forall (R : bvmap 5 word) (k : reg) v, reg_get (bvmap_set k v R) k = v.
Proof. intros R k v. unfold reg_get. rewrite bvmap_get_set_same. reflexivity. Qed.

Lemma apply_effect_with_regs : forall ms1 ms2 eff, ms_eqv ms1 ms2 ->
  advance_past_svc (apply_effect ms2 eff)
  = ms_with_regs (advance_past_svc (apply_effect ms1 eff))
                 (ms_regs (set_reg ms2 10 (reg_get (ms_regs (advance_past_svc (apply_effect ms1 eff))) 10))).
Proof.
  intros [R1 F1 p1 s1 rv1 fc1 m1 ro1] [R2 F2 p2 s2 rv2 fc2 m2 ro2] eff (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom] in *. subst.
  unfold advance_past_svc, apply_effect, set_reg, ms_with_regs, ms_pc. cbn.
  replace (bv_eqb (10 : reg) 0) with false by reflexivity. cbn.
  rewrite reg_get_set_same. reflexivity.
Qed.

(**         (7706 move): the vDSO arm under [ms_eqv]. *)
Lemma vdso_write_regs_shape : forall rs vs ms,
  vdso_write_regs ms rs vs = ms_with_regs ms (ms_regs (vdso_write_regs ms rs vs)).
Proof.
  induction rs as [|r rs IH]; intros vs [R F p s rv fc m ro]; destruct vs as [|v vs]; cbn [vdso_write_regs];
    try reflexivity.
  unfold set_reg. destruct (bv_eqb (Z_to_bv 5 r) 0); (etransitivity; [apply IH | reflexivity]).
Qed.

Lemma vdso_write_regs_eqv : forall rs vs ms1 ms2, regs_eqv (ms_regs ms1) (ms_regs ms2) ->
  regs_eqv (ms_regs (vdso_write_regs ms1 rs vs)) (ms_regs (vdso_write_regs ms2 rs vs)).
Proof.
  induction rs as [|r rs IH]; intros vs ms1 ms2 H; destruct vs as [|v vs]; cbn [vdso_write_regs]; try exact H.
  apply IH. unfold set_reg. destruct (bv_eqb (Z_to_bv 5 r) 0); [exact H|]. cbn [ms_regs]. apply regs_eqv_set, H.
Qed.

Lemma vdso_post_parts : forall ms m eff,
  vdso_post segs ms m (vdso_frame segs) eff =
  {| ms_regs := vdso_regs_at ms m (eff_ret eff);
     ms_fregs := ms_fregs ms; ms_pc_val := ms_reg ms 1; ms_svc_pending := None;
     ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms;
     ms_mem := apply_writes
                 (apply_copies (vdso_write_frame segs (ms_mem ms) (ms_sp ms - Z_to_bv 64 (Z.of_N (vdso_frame segs)))
                                  (firstn (N.to_nat (vdso_frame segs)) (Vdso.vl_frame (vdso_left_at ms m (eff_ret eff)))))
                   (apply_zeros (apply_unmaps (vdso_write_frame segs (ms_mem ms) (ms_sp ms - Z_to_bv 64 (Z.of_N (vdso_frame segs)))
                                  (firstn (N.to_nat (vdso_frame segs)) (Vdso.vl_frame (vdso_left_at ms m (eff_ret eff)))))
                                  (eff_unmaps eff)) (eff_zeros eff))
                   (eff_copies eff))
                 (eff_writes eff);
     ms_rom := ms_rom ms |}.
Proof.
  intros ms m eff. unfold vdso_post, vdso_regs_at, vdso_left_at. cbv zeta.
  rewrite (vdso_write_regs_shape _ _ ms).
  unfold vdso_set_pc, apply_effect, vdso_with_mem, set_reg, ms_with_regs. cbn.
  replace (bv_eqb (10 : reg) 0) with false by reflexivity. reflexivity.
Qed.

Lemma vdso_post_a0 : forall ms m eff, reg_get (ms_regs (vdso_post segs ms m (vdso_frame segs) eff)) 10 = eff_ret eff.
Proof. intros ms m eff. rewrite vdso_post_parts. cbn [ms_regs]. unfold vdso_regs_at. apply reg_get_set_same. Qed.

Lemma vdso_left_at_eqv : forall ms1 ms2 m r, ms_eqv ms1 ms2 -> vdso_left_at ms1 m r = vdso_left_at ms2 m r.
Proof.
  intros ms1 ms2 m r H. unfold vdso_left_at.
  assert (ERR : vdso_read_regs ms1 = vdso_read_regs ms2).
  { unfold vdso_read_regs. apply map_ext. intros k. apply ms_reg_eqv. exact H. }
  assert (ESP : ms_sp ms1 = ms_sp ms2).
  { unfold ms_sp. apply (proj1 H). intros Hc. apply (f_equal (@bv_unsigned 5)) in Hc. vm_compute in Hc. discriminate Hc. }
  assert (ERB : ms_read_byte ms1 = ms_read_byte ms2).
  { destruct H as (_ & _ & _ & _ & _ & _ & Hm & Hrom). unfold ms_read_byte. rewrite Hm, Hrom. reflexivity. }
  rewrite ERR, ESP, ERB. reflexivity.
Qed.

Lemma vdso_post_with_regs : forall ms1 ms2 m eff, ms_eqv ms1 ms2 ->
  vdso_post segs ms2 m (vdso_frame segs) eff
  = ms_with_regs (vdso_post segs ms1 m (vdso_frame segs) eff)
                 (vdso_regs_at ms2 m (reg_get (ms_regs (vdso_post segs ms1 m (vdso_frame segs) eff)) 10)).
Proof.
  intros ms1 ms2 m eff H. rewrite vdso_post_a0. rewrite (vdso_post_parts ms1), (vdso_post_parts ms2).
  rewrite <- (vdso_left_at_eqv ms1 ms2 m _ H).
  assert (ESP : ms_sp ms1 = ms_sp ms2).
  { unfold ms_sp. apply (proj1 H). intros Hc. apply (f_equal (@bv_unsigned 5)) in Hc. vm_compute in Hc. discriminate Hc. }
  assert (ERA : ms_reg ms1 1 = ms_reg ms2 1) by (apply ms_reg_eqv; exact H).
  destruct H as (_ & Hf & _ & _ & Hrv & Hfc & Hm & Hrom).
  unfold ms_with_regs. cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom].
  rewrite Hf, Hrv, Hfc, Hm, Hrom, ESP, ERA. reflexivity.
Qed.

Lemma vdso_post_eqv : forall ms1 ms2 m eff, ms_eqv ms1 ms2 ->
  ms_eqv (vdso_post segs ms1 m (vdso_frame segs) eff) (vdso_post segs ms2 m (vdso_frame segs) eff).
Proof.
  intros ms1 ms2 m eff H. rewrite (vdso_post_with_regs ms1 ms2 m eff H). rewrite vdso_post_a0.
  rewrite (vdso_post_parts ms1). unfold ms_with_regs. cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom].
  unfold vdso_regs_at. rewrite <- (vdso_left_at_eqv ms1 ms2 m _ H).
  repeat split; try reflexivity.
  apply regs_eqv_set, vdso_write_regs_eqv, (proj1 H).
Qed.

Lemma vdso_call_unmodeled_eqv : forall ms1 ms2 m fn, ms_eqv ms1 ms2 ->
  vdso_call_unmodeled segs ms2 m fn -> vdso_call_unmodeled segs ms1 m fn.
Proof.
  intros ms1 ms2 m fn H [Hn | [(n & Hn & Hs) | (n & eff & m' & evs & Hn & Hs & Hr)]].
  - left. exact Hn.
  - right. left. exists n. split; [exact Hn|]. rewrite (sys_input_eqv segs ms1 ms2 _ H). exact Hs.
  - right. right. exists n, eff, m', evs. split; [exact Hn|]. split; [|exact Hr].
    rewrite (sys_input_eqv segs ms1 ms2 _ H). exact Hs.
Qed.

Lemma succ_eqv_fwd : forall c1 c2 e x, cfg_eqv c1 c2 -> sstep_cfg segs rz_cfg c1 e (SNext x) ->
  sstep_cfg segs rz_cfg c2 e (SNext (succ_eqv c2 x)) /\ cfg_eqv x (succ_eqv c2 x).
Proof.
  intros [ms1 mo1] [ms2 mo2] e x [Hms Hmo] H. cbn [cfg_ms cfg_model] in *. subst mo2.
  pose proof Hms as Hms0. destruct Hms as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  inversion H as [ms model ms' model' Hh Hsvc Hacc | | | ms model fn n eff model' model'' evs' Hh Hsvc Hacc Hfn Hn Hspec Hret Hh' Hmat
                 | | | ms model x8 eff model' model'' evs' Hh Hsvc Hspec Hns Hh' Hmat |
                 | ms model x8 eff model' evs' code Hh Hsvc Hspec Hh' Hk
                 | ms model x8 eff model' evs' sig Hh Hsvc Hspec Hk | ]; subst.
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms2 mo1) as [[a2 m2]| |] eqn:E2; try contradiction.
    destruct HA as [HA Hm2]. subst m2.
    unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc, E2.
    split; [apply sstep_cfg_instr; auto; rewrite <- Hs; exact Hsvc | split; [exact HA | reflexivity]].
  - (*          the vDSO call *)
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms2 mo1) as [[a2 m2]| |] eqn:E2; try contradiction.
    assert (Hx : succ_eqv (mkCfg ms2 mo1) (mkCfg (vdso_post segs ms1 mo1 (vdso_frame segs) eff) (with_vdso_bump model''))
                 = mkCfg (vdso_post segs ms2 mo1 (vdso_frame segs) eff) (with_vdso_bump model'')).
    { unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc, E2.
      rewrite (vdso_post_with_regs ms1 ms2 mo1 eff Hms0). reflexivity. }
    rewrite Hx. split.
    + apply (sstep_cfg_vdso_call segs rz_cfg ms2 mo1 fn n eff model' model'' _); auto.
      * rewrite <- Hs. exact Hsvc.
      * unfold ms_pc. rewrite <- Hp. exact Hfn.
      * rewrite <- (sys_input_eqv segs ms1 ms2 _ Hms0). exact Hspec.
    + split; [apply vdso_post_eqv, Hms0 | reflexivity].
  -
    assert (Hx : succ_eqv (mkCfg ms2 mo1) (mkCfg (advance_past_svc (apply_effect ms1 eff)) model'')
                 = mkCfg (advance_past_svc (apply_effect ms2 eff)) model'').
    { unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc. cbn [advance_past_svc ms_svc_pending].
      rewrite (apply_effect_with_regs ms1 ms2 eff Hms0). reflexivity. }
    rewrite Hx. split.
    + eapply sstep_cfg_syscall; eauto; [rewrite <- Hs; exact Hsvc | rewrite <- (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec
                                       | rewrite <- (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hns].
    + split; [apply apply_effect_eqv, Hms0 | reflexivity].
  -
    assert (Hx : succ_eqv (mkCfg ms2 mo1) (mkCfg ms1 model') = mkCfg ms2 model').
    { unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc. reflexivity. }
    rewrite Hx. split; [|split; [exact Hms0 | reflexivity]].
    eapply sstep_cfg_exit; eauto; [rewrite <- Hs; exact Hsvc | rewrite <- (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec].
  -
    assert (Hx : succ_eqv (mkCfg ms2 mo1) (mkCfg ms1 model') = mkCfg ms2 model').
    { unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc. reflexivity. }
    rewrite Hx. split; [|split; [exact Hms0 | reflexivity]].
    eapply sstep_cfg_killed; eauto; [rewrite <- Hs; exact Hsvc | rewrite <- (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec].
Qed.

Lemma succ_eqv_bwd : forall c1 c2 e st, cfg_eqv c1 c2 -> sstep_cfg segs rz_cfg c2 e st ->
  (exists x, sstep_cfg segs rz_cfg c1 e (SNext x) /\ st = SNext (succ_eqv c2 x)) \/ sstep_cfg segs rz_cfg c1 e SError.
Proof.
  intros [ms1 mo1] [ms2 mo2] e st [Hms Hmo] H. cbn [cfg_ms cfg_model] in *. subst mo2.
  pose proof Hms as Hms0. destruct Hms as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  assert (Hpc : ms_pc ms1 = ms_pc ms2) by (unfold ms_pc; exact Hp).
  inversion H as [ms model ms' model' Hh Hsvc Hacc | ms model Hh Hsvc Hacc | ms model Hh Hsvc Hacc Hfn0
                 | ms model fn n eff model' model'' evs' Hh Hsvc Hacc Hfn Hn Hspec Hret Hh' Hmat
                 | ms model fn n eff model' evs' Hh Hsvc Hacc Hfn Hn Hspec Hret Hh' Hmat
                 | ms model fn Hh Hsvc Hacc Hfn Hun
                 | ms model x8 eff model' model'' evs' Hh Hsvc Hspec Hns Hh' Hmat
                 | ms model x8 eff model' evs' Hh Hsvc Hspec Hns Hh' Hmat
                 | ms model x8 eff model' evs' code Hh Hsvc Hspec Hh' Hk
                 | ms model x8 eff model' evs' sig Hh Hsvc Hspec Hk
                 | ms model x8 Hh Hsvc Hspec]; subst.
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    destruct HA as [HA Hm1]. subst m1. left.
    exists (mkCfg a1 model'). split; [apply sstep_cfg_instr; auto; rewrite Hs; exact Hsvc|].
    unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc, Hacc. reflexivity.
  - pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    right. apply sstep_cfg_instr_fault; auto; rewrite Hs; exact Hsvc.
  - pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    right. apply sstep_cfg_instr_unmodeled; auto; [rewrite Hs; exact Hsvc | rewrite Hpc; exact Hfn0].
  - (*          the vDSO call *)
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    left. exists (mkCfg (vdso_post segs ms1 mo1 (vdso_frame segs) eff) (with_vdso_bump model'')). split.
    + apply (sstep_cfg_vdso_call segs rz_cfg ms1 mo1 fn n eff model' model'' _); auto.
      * rewrite Hs. exact Hsvc.
      * rewrite Hpc. exact Hfn.
      * rewrite (sys_input_eqv segs ms1 ms2 _ Hms0). exact Hspec.
    + unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc, Hacc.
      rewrite (vdso_post_with_regs ms1 ms2 mo1 eff Hms0). reflexivity.
  - pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    right. apply (sstep_cfg_vdso_materialization_fault segs rz_cfg ms1 mo1 fn n eff model' evs'); auto.
    + rewrite Hs. exact Hsvc.
    + rewrite Hpc. exact Hfn.
    + rewrite (sys_input_eqv segs ms1 ms2 _ Hms0). exact Hspec.
  - pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    right. apply (sstep_cfg_vdso_unmodeled segs rz_cfg ms1 mo1 fn); auto.
    + rewrite Hs. exact Hsvc.
    + rewrite Hpc. exact Hfn.
    + exact (vdso_call_unmodeled_eqv ms1 ms2 mo1 fn Hms0 Hun).
  -   left.
    exists (mkCfg (advance_past_svc (apply_effect ms1 eff)) model''). split.
    + eapply sstep_cfg_syscall; eauto; [rewrite Hs; exact Hsvc | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec
                                       | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hns].
    + unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc. cbn [advance_past_svc ms_svc_pending].
      rewrite (apply_effect_with_regs ms1 ms2 eff Hms0). reflexivity.
  - right. eapply sstep_cfg_syscall_materialization_fault; eauto; [rewrite Hs; exact Hsvc | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec
                                       | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hns].
  -   left. exists (mkCfg ms1 model'). split.
    + eapply sstep_cfg_exit; eauto; [rewrite Hs; exact Hsvc | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec].
    + unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc, Hs, Hsvc. reflexivity.
  -   left. exists (mkCfg ms1 model'). split.
    + eapply sstep_cfg_killed; eauto; [rewrite Hs; exact Hsvc | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec].
    + unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc, Hs, Hsvc. reflexivity.
  - right. eapply sstep_cfg_syscall_unmodeled; eauto; [rewrite Hs; exact Hsvc | rewrite (sys_input_eqv segs ms1 ms2 x8 Hms0); exact Hspec].
Qed.

Lemma node_ok_eqv : forall c1 c2 (I : Type) evs nx, cfg_eqv c1 c2 ->
  node_ok segs c1 I evs nx -> node_ok segs c2 I evs (fun i => succ_eqv c2 (nx i)).
Proof.
  intros c1 c2 I evs nx Heqv [Hfw Hbw]. split.
  - intros i. exact (proj1 (succ_eqv_fwd c1 c2 (evs i) (nx i) Heqv (Hfw i))).
  - intros e st Hst. destruct (succ_eqv_bwd c1 c2 e st Heqv Hst) as [(x & Hx & ->) | Herr].
    + destruct (Hbw e (SNext x) Hx) as (i & -> & Hxi). injection Hxi as Hxi. exists i. split; [reflexivity | rewrite Hxi; reflexivity].
    + destruct (Hbw e SError Herr) as (i & _ & Hc). discriminate Hc.
Qed.

(*            (   ): the node certificate under [cfg_eqv] (the system call's input is the same) *)
Lemma ms_eqv_set_rom : forall r ms1 ms2, ms_eqv ms1 ms2 -> ms_eqv (rz_setrom r ms1) (rz_setrom r ms2).
Proof.
  intros r ms1 ms2 (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & _).
  split; [exact HR|]. split; [exact Hf|]. split; [exact Hp|]. split; [exact Hs|].
  split; [exact Hrv|]. split; [exact Hfc|]. split; [exact Hm| reflexivity].
Qed.

Lemma rz_cert_eqv : forall c1 c2, cfg_eqv c1 c2 -> rz_cert segs c1 -> rz_cert segs c2.
Proof.
  intros [ms1 mo1] [ms2 mo2] [Hms Hmo] Hc x8 Hx Hne r Hr o. cbn [cfg_ms cfg_model] in *. subst mo2.
  pose proof Hms as (_ & _ & _ & Hs & _ & _ & _ & Hrom).
  rewrite <- (sys_input_eqv segs (rz_setrom r ms1) (rz_setrom r ms2) x8 (ms_eqv_set_rom r ms1 ms2 Hms)).
  rewrite <- (sys_input_eqv segs ms1 ms2 x8 Hms).
  assert (Hx1 : ms_svc_pending ms1 = Some x8) by (rewrite Hs; exact Hx).
  assert (Hr1 : forall a b, ms_rom ms1 a = Some b -> r a = Some b) by (rewrite Hrom; exact Hr).
  exact (Hc x8 Hx1 Hne r Hr1 o).
Qed.

Theorem realizes_eqv : forall c1 T, realizes segs c1 T -> forall c2, cfg_eqv c1 c2 -> realizes segs c2 T.
Proof.
  intros c1 T H. induction H as [c I evs nx T i0 Hnode Hcert Hcont IH | c Hh | c T T' H IH Heq]; intros c2 Heqv.
  - apply (rz_node segs c2 I evs (fun i => succ_eqv c2 (nx i)) T i0);
      [exact (node_ok_eqv c c2 I evs nx Heqv Hnode)| exact (rz_cert_eqv c c2 Heqv Hcert)|].
    intros i. apply (IH i). exact (proj2 (succ_eqv_fwd c c2 (evs i) (nx i) Heqv (proj1 Hnode i))).
  - apply rz_halt. destruct Heqv as [_ Hmo]. rewrite <- Hmo. exact Hh.
  - eapply rz_conseq; [apply (IH c2 Heqv) | exact Heq].
Qed.

Theorem srealizes_of_realizes_eqv : forall c1 c2 T, realizes segs c1 T -> cfg_eqv c1 c2 -> srealizes segs c2 T.
Proof. intros c1 c2 T H He. apply srealizes_of_realizes. exact (realizes_eqv c1 T H c2 He). Qed.

End Eqv.
