(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the run's vDSO and vvar pages; walks over the binary's own segments lifted to the run's segment list; page materialisation). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/bilateral_fuzzer/proofs/lib/K5/AG/SrzEqv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 109 of its 247 lines of code are new or changed and 111 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/SrzEqv.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RegEqv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import RzCfg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section Eqv.
Variable segs : list Segment.

Definition ms_with_regs (ms : machine_state) (R : bvmap 5 word) : machine_state :=
  {| ms_regs := R; ms_fregs := ms_fregs ms; ms_pc_val := ms_pc_val ms; ms_svc_pending := ms_svc_pending ms;
     ms_resv := ms_resv ms; ms_fcsr := ms_fcsr ms; ms_mem := ms_mem ms; ms_rom := ms_rom ms |}.

Definition succ_eqv (c2 x : config) : config :=
  match ms_svc_pending (cfg_ms c2) with
  | None => match mi_account_step segs (cfg_ms c2) (cfg_model c2) with
            | MachineOk (ms', mo') => mkCfg ms' mo'
            | MachineUnmodeled =>
                mkCfg (ms_with_regs (cfg_ms x)
                         (ms_regs (vdso_post segs (cfg_ms c2) (cfg_model c2) (vdso_frame segs)
                                     (mkEffect (reg_get (ms_regs (cfg_ms x)) 10) [] []))))
                      (cfg_model x)
            | MachineFault => x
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
Lemma set_reg_10 : forall ms v, ms_regs (set_reg ms 10 v) = bvmap_set 10 v (ms_regs ms).
Proof. reflexivity. Qed.
Lemma set_reg_eqv : forall ms1 ms2 (r : reg) v, ms_eqv ms1 ms2 -> ms_eqv (set_reg ms1 r v) (set_reg ms2 r v).
Proof.
  intros ms1 ms2 r v H. unfold set_reg. destruct (bv_eqb r 0); [exact H|].
  destruct H as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom). unfold ms_eqv.
  cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom].
  repeat split; auto. apply regs_eqv_set. exact HR.
Qed.
Lemma vwr_eqv : forall rs vs ms1 ms2, ms_eqv ms1 ms2 ->
  ms_eqv (vdso_write_regs ms1 rs vs) (vdso_write_regs ms2 rs vs).
Proof.
  induction rs as [|r rs IH]; intros vs ms1 ms2 H; [exact H|].
  destruct vs as [|v vs]; [exact H|]. cbn [vdso_write_regs]. apply IH. apply set_reg_eqv. exact H.
Qed.
Lemma vdso_tail_eqv : forall A1 A2 lo fr eff ra, ms_eqv A1 A2 ->
  ms_eqv (vdso_set_pc (apply_effect (vdso_with_mem A1 (vdso_write_frame segs (ms_mem A1) lo fr)) eff) ra)
         (vdso_set_pc (apply_effect (vdso_with_mem A2 (vdso_write_frame segs (ms_mem A2) lo fr)) eff) ra).
Proof.
  intros A1 A2 lo fr eff ra (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  unfold vdso_set_pc, apply_effect, vdso_with_mem, set_reg, ms_eqv.
  replace (bv_eqb (10 : reg) 0) with false by reflexivity.
  cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom].
  rewrite Hm. repeat split; auto. apply regs_eqv_set. exact HR.
Qed.
Lemma vdso_post_eqv : forall ms1 ms2 mo f eff, ms_eqv ms1 ms2 ->
  ms_eqv (vdso_post segs ms1 mo f eff) (vdso_post segs ms2 mo f eff).
Proof.
  intros ms1 ms2 mo f eff H.
  assert (Hra : ms_reg ms1 1 = ms_reg ms2 1) by (apply ms_reg_eqv; exact H).
  assert (Hsp : ms_sp ms1 = ms_sp ms2).
  { change (ms_reg ms1 2 = ms_reg ms2 2). apply ms_reg_eqv; exact H. }
  assert (Hrr : vdso_read_regs ms1 = vdso_read_regs ms2).
  { unfold vdso_read_regs. apply List.map_ext. intros r. cbv beta. apply ms_reg_eqv; exact H. }
  assert (Hrb : ms_read_byte ms1 = ms_read_byte ms2).
  { pose proof H as (_ & _ & _ & _ & _ & _ & Hm & Hrom). unfold ms_read_byte. rewrite Hm, Hrom. reflexivity. }
  unfold vdso_post. cbv zeta. rewrite <- Hra, <- Hsp, <- Hrr, <- Hrb.
  apply vdso_tail_eqv. apply vwr_eqv. exact H.
Qed.
Lemma vdso_post_a0 : forall ms mo f eff, reg_get (ms_regs (vdso_post segs ms mo f eff)) 10 = eff_ret eff.
Proof.
  intros ms mo f eff. unfold vdso_post, vdso_set_pc, apply_effect. cbn [ms_regs].
  rewrite set_reg_10. apply reg_get_set_same.
Qed.
Lemma vdso_post_regs_ret : forall ms mo f e1 e2, eff_ret e1 = eff_ret e2 ->
  ms_regs (vdso_post segs ms mo f e1) = ms_regs (vdso_post segs ms mo f e2).
Proof.
  intros ms mo f e1 e2 H. unfold vdso_post, vdso_set_pc, apply_effect. cbn [ms_regs]. rewrite H. reflexivity.
Qed.
Lemma with_regs_of_eqv : forall a b, ms_eqv a b -> b = ms_with_regs a (ms_regs b).
Proof.
  intros a [R F p s rv fc m ro] (_ & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  cbn [ms_regs ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_mem ms_rom] in *. subst.
  reflexivity.
Qed.
Lemma succ_vdso_regs : forall ms1 ms2 mo f eff, ms_eqv ms1 ms2 ->
  ms_with_regs (vdso_post segs ms1 mo f eff)
    (ms_regs (vdso_post segs ms2 mo f (mkEffect (reg_get (ms_regs (vdso_post segs ms1 mo f eff)) 10) [] [])))
  = vdso_post segs ms2 mo f eff.
Proof.
  intros ms1 ms2 mo f eff H. rewrite vdso_post_a0.
  rewrite (vdso_post_regs_ret ms2 mo f (mkEffect (eff_ret eff) [] []) eff eq_refl).
  symmetry. apply with_regs_of_eqv. apply vdso_post_eqv. exact H.
Qed.










Lemma succ_eqv_fwd : forall c1 c2 e x, cfg_eqv c1 c2 -> sstep_cfg segs rz_cfg c1 e (SNext x) ->
  sstep_cfg segs rz_cfg c2 e (SNext (succ_eqv c2 x)) /\ cfg_eqv x (succ_eqv c2 x).
Proof.
  intros [ms1 mo1] [ms2 mo2] e x [Hms Hmo] H. cbn [cfg_ms cfg_model] in *. subst mo2.
  pose proof Hms as Hms0. destruct Hms as (HR & Hf & Hp & Hs & Hrv & Hfc & Hm & Hrom).
  assert (Hpc : ms_pc ms1 = ms_pc ms2) by exact Hp.
  inversion H as [ms model ms' model' Hh Hsvc Hacc | | |
                 ms model fn n eff model' model'' evs' Hh Hsvc Hacc Hfn Hn Hspec Hret Hh' Hmat | | |
                 ms model x8 eff model' model'' evs' Hh Hsvc Hspec Hns Hh' Hmat |
                 | ms model x8 eff model' evs' code Hh Hsvc Hspec Hh' Hk
                 | ms model x8 eff model' evs' sig Hh Hsvc Hspec Hk | ]; subst.
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms2 mo1) as [[a2 m2]| |] eqn:E2; try contradiction.
    destruct HA as [HA Hm2]. subst m2.
    unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc, E2.
    split; [apply sstep_cfg_instr; auto; rewrite <- Hs; exact Hsvc | split; [exact HA | reflexivity]].
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms2 mo1) as [[a2 m2]| |] eqn:E2; try contradiction.
    assert (Hx : succ_eqv (mkCfg ms2 mo1) (mkCfg (vdso_post segs ms1 mo1 (vdso_frame segs) eff) (with_vdso_bump model''))
                 = mkCfg (vdso_post segs ms2 mo1 (vdso_frame segs) eff) (with_vdso_bump model'')).
    { unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite <- Hs, Hsvc, E2. cbv beta iota.
      rewrite (succ_vdso_regs ms1 ms2 mo1 (vdso_frame segs) eff Hms0). reflexivity. }
    rewrite Hx. split.
    + eapply sstep_cfg_vdso_call;
        [exact Hh | rewrite <- Hs; exact Hsvc | exact E2 | rewrite <- Hpc; exact Hfn | exact Hn
        | rewrite <- (sys_input_eqv segs ms1 ms2 (Z_to_bv 64 n) Hms0); exact Hspec | exact Hret | exact Hh' | exact Hmat].
    + split; [apply vdso_post_eqv; exact Hms0 | reflexivity].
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
  assert (Hpc : ms_pc ms1 = ms_pc ms2) by exact Hp.
  inversion H as [ms model ms' model' Hh Hsvc Hacc | ms model Hh Hsvc Hacc | ms model Hh Hsvc Hacc Hve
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
    right. apply sstep_cfg_instr_unmodeled; [exact Hh | rewrite Hs; exact Hsvc | exact E1 | rewrite Hpc; exact Hve].
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    left. exists (mkCfg (vdso_post segs ms1 mo1 (vdso_frame segs) eff) (with_vdso_bump model'')). split.
    + eapply sstep_cfg_vdso_call;
        [exact Hh | rewrite Hs; exact Hsvc | exact E1 | rewrite Hpc; exact Hfn | exact Hn
        | rewrite (sys_input_eqv segs ms1 ms2 (Z_to_bv 64 n) Hms0); exact Hspec | exact Hret | exact Hh' | exact Hmat].
    + unfold succ_eqv. cbn [cfg_ms cfg_model]. rewrite Hsvc, Hacc. cbv beta iota.
      rewrite (succ_vdso_regs ms1 ms2 mo1 (vdso_frame segs) eff Hms0). reflexivity.
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    right. eapply sstep_cfg_vdso_materialization_fault;
      [exact Hh | rewrite Hs; exact Hsvc | exact E1 | rewrite Hpc; exact Hfn | exact Hn
      | rewrite (sys_input_eqv segs ms1 ms2 (Z_to_bv 64 n) Hms0); exact Hspec | exact Hret | exact Hh' | exact Hmat].
  -
    pose proof (mi_account_step_eqv segs ms1 ms2 mo1 Hms0) as HA. rewrite Hacc in HA.
    destruct (mi_account_step segs ms1 mo1) as [[a1 m1]| |] eqn:E1; try contradiction.
    right. eapply sstep_cfg_vdso_unmodeled;
      [exact Hh | rewrite Hs; exact Hsvc | exact E1 | rewrite Hpc; exact Hfn |].
    destruct Hun as [Hn0 | [(n & Hn & Hsp) | (n & eff & model' & evs & Hn & Hsp & Hor)]].
    + left. exact Hn0.
    + right. left. exists n. split; [exact Hn|].
      rewrite (sys_input_eqv segs ms1 ms2 (Z_to_bv 64 n) Hms0). exact Hsp.
    + right. right. exists n, eff, model', evs. split; [exact Hn|]. split; [|exact Hor].
      rewrite (sys_input_eqv segs ms1 ms2 (Z_to_bv 64 n) Hms0). exact Hsp.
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

Theorem realizes_eqv : forall c1 T, realizes segs c1 T -> forall c2, cfg_eqv c1 c2 -> realizes segs c2 T.
Proof.
  intros c1 T H. induction H as [c I evs nx T i0 Hnode Hcont IH | c Hh | c T T' H IH Heq]; intros c2 Heqv.
  - apply (rz_node segs c2 I evs (fun i => succ_eqv c2 (nx i)) T i0); [exact (node_ok_eqv c c2 I evs nx Heqv Hnode)|].
    intros i. apply (IH i). exact (proj2 (succ_eqv_fwd c c2 (evs i) (nx i) Heqv (proj1 Hnode i))).
  - apply rz_halt. destruct Heqv as [_ Hmo]. rewrite <- Hmo. exact Hh.
  - eapply rz_conseq; [apply (IH c2 Heqv) | exact Heq].
Qed.

Theorem srealizes_of_realizes_eqv : forall c1 c2 T, realizes segs c1 T -> cfg_eqv c1 c2 -> srealizes segs c2 T.
Proof. intros c1 c2 T H He. apply srealizes_of_realizes. exact (realizes_eqv c1 T H c2 He). Qed.

End Eqv.
