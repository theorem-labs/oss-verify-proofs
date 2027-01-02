(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the run's vDSO and vvar pages; walks over the binary's own segments lifted to the run's segment list; page materialisation). *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/bilateral_fuzzer/proofs/lib/K5/AG/SrzEqv.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 108 of its 246 lines of code are new or changed and 111 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/A/SrzEqv.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RegEqv.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SrzEqv () := "I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common6RegEqv6ms_eqvI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common6RegEqv8regs_eqvC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_regsI47Corelib4Init5Logic2eq00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8ms_fregsC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics9ms_pc_valI47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>ms_svc_pendingC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_resvC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics7ms_fcsrC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_memC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_romC4ELinuxProcessSemantics?LinuxProcessSem3Run;vdso_set_pcC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_effectC4ELinuxProcessSemantics?LinuxProcessSem3Run=vdso_with_memC4ELinuxProcessSemantics?LinuxProcessSem3Run@vdso_write_frameK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00C4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbK45stdpp9bitvector;definitions2bv01K47Corelib7Numbers7BinNums1Z02K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic6eq_indK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state01C4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setC4ELinuxProcessSemantics?LinuxProcessSem5State7eff_retC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_writesC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_copiesC4ELinuxProcessSemantics?LinuxProcessSem3Run;apply_zerosC4ELinuxProcessSemantics?LinuxProcessSem3Run<apply_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_unmapsC4ELinuxProcessSemantics?LinuxProcessSem5State9eff_zerosC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_copiesC4ELinuxProcessSemantics?LinuxProcessSem5State:eff_writesK47Corelib4Init9Datatypes6option02C47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only6Common6RegEqv<regs_eqv_set".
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
  ltac2:(KReplay.run1 (kr_t_SrzEqv ()) [] "p%1p%2p'2g0000S10Q10g0017S11g001ZS12g0028S13Q13Q13Q13Q13Q13g002]S14O1O1O1S15O1O1S16O1O1O1S17g003BQ11Q12Q15O1O1S18O1g003bQ17g004`S19f5f4O2g006CS1:g006^S1;g008CS1<f6O1Q1<f5O1O2Q1:g009BS1=g009\Q12g00:HQ13Q14O1O1S1>O1S1?Q17O2S1@g00:mS1Af6O1Q1Af5O1O3Q1:Q1=Q17g00;mS1Bf6O1Q1Bf5O1O3Q1:Q1=g00<nS1CQ17O1S1Dg00=PS1Ef6O1Q1Ef5O1O3Q1:Q1=Q1Dg00>VS1Ff6O1Q1Ff5O1O3Q1:Q1=Q11Q12Q16O1O1S1Gg00?US1Hf6O1Q1Hf5O1O3Q1:Q1=Q17Q1CQ18O1pB1000S1Ig00@TS1Jf6O1Q1Jf5O1O3Q1=Q1Ig00ARS1Kf6O1Q1Kf5O1O3O2O2O2O2O2O2Q19g00BPS1Lg00CHS1Mg00DAS1Nf7g00E;S1Op,4segsQ1Jf7O1f5f4O4O2f3O2f2O2Q1LQ1MQ1Nf6Q1Op,4segsQ1Jf6O1f5f4O4O2f3O2f2O2O2f0Q1;Q1<f8O1Q1<f7O1O2Q1:Q1=Q1@Q1Af9O1Q1Af8O1O3Q1:Q1=Q17Q1Bf9O1Q1Bf8O1O3Q1:Q1=Q1DQ1Ef9O1Q1Ef8O1O3Q1:Q1=Q1DQ1Ff9O1Q1Ff8O1O3Q1:Q1=Q1GQ1Hf9O1Q1Hf8O1O3Q1:Q1=Q1IQ1Jf9O1Q1Jf8O1O3Q1=Q1IQ1Kf9O1Q1Kf8O1O3O2O2O2O2O2O2Q1:Q1=Q1@Q1Af:O1Q1Af9O1O3Q1:Q1=Q17Q1Bf:O1Q1Bf9O1O3Q1:Q1=Q1DQ1Ef:O1Q1Ef9O1O3Q1:Q1=Q1DQ1Ff:O1Q1Ff9O1O3Q1:Q1=Q1GQ1Hf:O1Q1Hf9O1O3Q1:Q1=Q1IQ1Jf:O1Q1Jf9O1O3Q1=Q1IQ1Kf:O1Q1Kf9O1O3O2O2O2O2O2Q19Q1LQ1MQ1Nf;Q1Op,4segsQ1Jf;O1f9f8O4O2f7O2f6O2Q1LQ1MQ1Nf:Q1Op,4segsQ1Jf:O1f9f8O4O2f7O2f6O2O2f0Q1=Q1@Q1Af<O1Q1Af;O1O3Q1:Q1=Q17Q1Bf=O1Q1Bf<O1O3Q1:Q1=Q1DQ1Ef=O1Q1Ef<O1O3Q1:Q1=Q1DQ1Ff=O1Q1Ff<O1O3Q1:Q1=Q1GQ1Hf=O1Q1Hf<O1O3Q1:Q1=Q1IQ1Jf=O1Q1Jf<O1O3Q1=Q1IQ1Kf=O1Q1Kf<O1O3O2O2O2O2O2Q1:Q1=Q17Q1Bf>O1Q1Bf=O1O3Q1:Q1=Q1DQ1Ef>O1Q1Ef=O1O3Q1:Q1=Q1DQ1Ff>O1Q1Ff=O1O3Q1:Q1=Q1GQ1Hf>O1Q1Hf=O1O3Q1:Q1=Q1IQ1Jf>O1Q1Jf=O1O3Q1=Q1IQ1Kf>O1Q1Kf=O1O3O2O2O2O2Q19Q1LQ1MQ1Nf?Q1Op,4segsQ1Jf?O1f=f<O4O2f;O2f:O2Q1LQ1MQ1Nf>Q1Op,4segsQ1Jf>O1f=f<O4O2f;O2f:O2O2f0Q1=Q17Q1Bf@O1Q1Bf?O1O3Q1:Q1=Q1DQ1EfAO1Q1Ef@O1O3Q1:Q1=Q1DQ1FfAO1Q1Ff@O1O3Q1:Q1=Q1GQ1HfAO1Q1Hf@O1O3Q1:Q1=Q1IQ1JfAO1Q1Jf@O1O3Q1=Q1IQ1KfAO1Q1Kf@O1O3O2O2O2O2Q1:Q1=Q1DQ1EfBO1Q1EfAO1O3Q1:Q1=Q1DQ1FfBO1Q1FfAO1O3Q1:Q1=Q1GQ1HfBO1Q1HfAO1O3Q1:Q1=Q1IQ1JfBO1Q1JfAO1O3Q1=Q1IQ1KfBO1Q1KfAO1O3O2O2O2Q19Q1LQ1MQ1NfCQ1Op,4segsQ1JfCO1fAf@O4O2f?O2f>O2Q1LQ1MQ1NfBQ1Op,4segsQ1JfBO1fAf@O4O2f?O2f>O2O2f0Q1=Q1DQ1EfDO1Q1EfCO1O3Q1:Q1=Q1DQ1FfEO1Q1FfDO1O3Q1:Q1=Q1GQ1HfEO1Q1HfDO1O3Q1:Q1=Q1IQ1JfEO1Q1JfDO1O3Q1=Q1IQ1KfEO1Q1KfDO1O3O2O2O2Q1:Q1=Q1DQ1FfFO1Q1FfEO1O3Q1:Q1=Q1GQ1HfFO1Q1HfEO1O3Q1:Q1=Q1IQ1JfFO1Q1JfEO1O3Q1=Q1IQ1KfFO1Q1KfEO1O3O2O2Q19Q1LQ1MQ1NfGQ1Op,4segsQ1JfGO1fEfDO4O2fCO2fBO2Q1LQ1MQ1NfFQ1Op,4segsQ1JfFO1fEfDO4O2fCO2fBO2O2f0Q1=Q1DQ1FfHO1Q1FfGO1O3Q1:Q1=Q1GQ1HfIO1Q1HfHO1O3Q1:Q1=Q1IQ1JfIO1Q1JfHO1O3Q1=Q1IQ1KfIO1Q1KfHO1O3O2O2Q1:Q1=Q1GQ1HfJO1Q1HfIO1O3Q1:Q1=Q1IQ1JfJO1Q1JfIO1O3Q1=Q1IQ1KfJO1Q1KfIO1O3O2Q19Q1LQ1MQ1NfKQ1Op,4segsQ1JfKO1fIfHO4O2fGO2fFO2Q1LQ1MQ1NfJQ1Op,4segsQ1JfJO1fIfHO4O2fGO2fFO2O2f0Q1=Q1GQ1HfLO1Q1HfKO1O3Q1:Q1=Q1IQ1JfMO1Q1JfLO1O3Q1=Q1IQ1KfMO1Q1KfLO1O3O2Q1:Q1=Q1IQ1JfNO1Q1JfMO1O3Q1=Q1IQ1KfNO1Q1KfMO1O3Q19Q1LQ1MQ1NfOQ1Op,4segsQ1JfOO1fMfLO4O2fKO2fJO2Q1LQ1MQ1NfNQ1Op,4segsQ1JfNO1fMfLO4O2fKO2fJO2O2f0Q1=Q1IQ1JfPO1Q1JfOO1O3Q1=Q1IQ1KfQO1Q1KfPO1O3g00F8S1Pg00FRS1Qg00G2S1RQ1?g00G_S1SQ1?g00HBQ13Q1>O1O1g00H`S1TO3S1UQ1SQ1?g00I<Q1TO3S1VO3S1WO2Q1=Q1Qg00IZS1XQ1RQ1?Q1UQ11Q1?O1eQ1VO3O3g00J:Q1QQ1XQ1QQ1:Q1;Q1<g00JVS1YQ1<Q1YQ1<Q1QQ10f0Q1YQ1<fTO1Q1AfTO1Q1BfTO1Q1EfTO1Q1FfTO1Q1HfTO1Q1Op,4segsQ1JfTO1fRfQO4Q1KfTO1O8S1ZQ1Yg00K]S1[Q1?Q17Q1Ug00LMS1\fPO1Q1<Q1ZO1O5Q1AQ1ZO1Q1BQ1ZO1Q1EQ1ZO1Q1FQ1ZO1Q1HQ1ZO1Q1JQ1ZO1Q1KQ1ZO1O8n0100000020001S1]O1Q1AQ1]O1Q1BQ1]O1Q1EQ1]O1Q1FQ1]O1Q1HQ1]O1g00MCS1^g00N<S1_Q1JQ1]O1S1`g00O5S1ag00OmS1bQ1`g00PfS1cfPO1O2g00Q_S1dfPO1O2g00RWS1efPO1O3g00SPS1ffPO1O2Q1KQ1]O1O8S1gO1Q1AQ1gO1fOg00TIQ17O1S1hQ1FQ1gO1Q1HQ1gO1Q1JQ1gO1Q1KQ1gO1O8S1iO1Q1<Q1YQ1<Q1YQ1<Q1QQ10f0Q1YQ1<fSO1Q1AfSO1Q1BfSO1Q1EfSO1Q1FfSO1Q1HfSO1Q1Op,4segsQ1JfSO1fRfQO4S1jQ1KfSO1O8S1kQ1YQ1[Q1?Q17Q1UQ1\fPO1Q1<Q1kO1O5Q1AQ1kO1Q1BQ1kO1Q1EQ1kO1Q1FQ1kO1Q1HQ1kO1Q1JQ1kO1Q1KQ1kO1O8n0100000020001S1lO1Q1AQ1lO1Q1BQ1lO1Q1EQ1lO1Q1FQ1lO1Q1HQ1lO1Q1^Q1_Q1JQ1lO1S1mQ1aQ1bQ1mQ1cfPO1O2Q1dfPO1O2Q1efPO1O3Q1ffPO1O2Q1KQ1lO1O8S1nO1Q1AQ1nO1fOQ1hQ1FQ1nO1Q1HQ1nO1Q1JQ1nO1Q1KQ1nO1O8S1oO1O2Q1:Q1=Q1@Q1AQ1iO1Q1AQ1oO1O3Q1:Q1=Q17Q1BQ1iO1Q1BQ1oO1O3Q1:Q1=Q1DQ1EQ1iO1Q1EQ1oO1O3Q1:Q1=Q1DQ1FQ1iO1Q1FQ1oO1O3Q1:Q1=Q1GQ1HQ1iO1Q1HQ1oO1O3Q1:Q1=Q1IQ1JQ1iO1Q1JQ1oO1O3Q1=Q1IQ1KQ1iO1Q1KQ1oO1O3O2O2O2O2O2O2O2i201bpB0120g00TkQ1IQ1JfRO1Q1IQ1:Q1;Q1[Q1?Q17Q1UQ1\fPO1Q1<fTO1O5Q1[Q1?Q17Q1UQ1\fPO1Q1<fSO1O5O2Q1:Q1=Q1@Q1AfTO1Q1AfSO1O3Q1:Q1=Q17fOfOO3Q1:Q1=Q1DQ1hQ1hO3S1pQ1:Q1=Q1DQ1FfTO1Q1FfSO1O3Q1:Q1=Q1GQ1HfTO1Q1HfSO1O3Q1:Q1=Q1IQ1^Q1_Q1Op,4segsf0fRfQO4S1qQ1aQ1bQ1qQ1cfPO1O2Q1dfPO1O2Q1efPO1O3Q1ffPO1O2Q1^Q1_Q1jQ1aQ1bQ1jQ1cfPO1O2Q1dfPO1O2Q1efPO1O3Q1ffPO1O2O3Q1=Q1IQ1KfTO1Q1KfSO1O3O2O2O2O2O2O2O2i211opB0121g00UIS1rQ1;Q1[Q1?Q17Q1UQ1\fOO1Q1<fSO1O5Q1[Q1?Q17Q1UQ1\fOO1Q1<fRO1O5O2Q1:Q1=Q1@Q1AfSO1Q1AfRO1O3S1sQ1:Q1=Q17fNfNO3S1tQ1:Q1pQ1:Q1=Q1DQ1FfSO1Q1FfRO1O3S1uQ1:Q1=Q1GQ1HfSO1Q1HfRO1O3S1vQ1:Q1=Q1IQ1^Q1_Q1Op,4segsQ1JfRO1fQfPO4S1wQ1aQ1bQ1wQ1cfOO1O2Q1dfOO1O2Q1efOO1O3Q1ffOO1O2S1xQ1xO3S1yQ1=Q1IQ1KfSO1Q1KfRO1O3S1zO2S1{O2S1|O2S1}O2S1~O2S20O2g00UdQ1<fSO1Q1<fRO1Q1UQ1\fOO1fJO5Q1rQ1sQ20fFQ1rQ1tQ1~Q1PQ17fNO2Q1rQ1pQ1}Q1PQ1DQ1hO2Q1rQ1uQ1|f:Q1rQ1vQ1{f6Q1rQ1yQ1zQ1PQ1IQ1xO2f1O4O4O4O4O4O4O4Q1JfSO1f2O6Q1:Q1;Q1<Q1YQ1<Q1YQ1<Q1YQ1[Q1?Q17Q1UQ1\fOO1Q1<Q1YQ1<fSO1Q1AfSO1Q1BfSO1Q1EfSO1Q1FfSO1Q1HfSO1Q1Op,4segsQ1JfSO1fQfPO4Q1KfSO1O8S21O1O5Q1AQ21O1Q1BQ21O1Q1EQ21O1Q1FQ21O1Q1HQ21O1Q1JQ21O1Q1KQ21O1O8S22O1Q1AQ22O1Q1BQ22O1Q1EQ22O1Q1FQ22O1Q1HQ22O1Q1^Q1_Q1JQ22O1S23Q1aQ1bQ23Q1cfOO1O2Q1dfOO1O2Q1efOO1O3Q1ffOO1O2Q1KQ22O1O8S24O1Q1AQ24O1fNQ1hQ1FQ24O1Q1HQ24O1Q1JQ24O1Q1KQ24O1O8S25O1Q1<Q1YQ1<Q1YQ1<Q1YQ1[Q1?Q17Q1UQ1\fOO1Q1<Q1YQ1<fRO1Q1AfRO1Q1BfRO1Q1EfRO1Q1FfRO1Q1HfRO1Q1wQ1KfRO1O8S26O1O5Q1AQ26O1Q1BQ26O1Q1EQ26O1Q1FQ26O1Q1HQ26O1Q1JQ26O1Q1KQ26O1O8S27O1Q1AQ27O1Q1BQ27O1Q1EQ27O1Q1FQ27O1Q1HQ27O1Q1^Q1_Q1JQ27O1S28Q1aQ1bQ28Q1cfOO1O2Q1dfOO1O2Q1efOO1O3Q1ffOO1O2Q1KQ27O1O8S29O1Q1AQ29O1fNQ1hQ1FQ29O1Q1HQ29O1Q1JQ29O1Q1KQ29O1O8S2:O1O2Q1:Q1=Q1@Q1AQ25O1Q1AQ2:O1O3Q1:Q1=Q17Q1BQ25O1Q1BQ2:O1O3Q1:Q1=Q1DQ1EQ25O1Q1EQ2:O1O3Q1:Q1=Q1DQ1FQ25O1Q1FQ2:O1O3Q1:Q1=Q1GQ1HQ25O1Q1HQ2:O1O3Q1:Q1=Q1IQ1JQ25O1Q1JQ2:O1O3Q1=Q1IQ1KQ25O1Q1KQ2:O1O3O2O2O2O2O2O2O2eQ1Wf0O6i221HpB2122Q19Q1LQ1MQ1NfRQ1Op,4segsQ1JfRO1fPfOO4O2fNO2fMO2Q1LQ1MQ1NfQQ1Op,4segsQ1JfQO1fPfOO4O2fNO2fMO2O2ei234HrompB0123i242HmpB0124f1f0O2n2001000000121000000pB0122i253HfcpB0125f1f0O2n2011000000121000000pB0122i263HrvpB0126f1f0O2n2011000000121000000pB0122i272HspB0127f1f0O2n2011000000121000000pB0122i282HppB0128f1f0O2n2011000000121000000pB0122i292HfpB0129f1f0O2n2011000000121000000pB0122i2:2HRpB012:f1f0O2n2011000000121000000pB0122i2;2rapB012;i2<3effpB012<i2=2frpB012=i2>2lopB012>i2?2A2pB012?i2@2A1pB012@o").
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

Lemma succ_eqv_fwd : forall c1 c2 e x, cfg_eqv c1 c2 -> sstep_cfg segs alloc_forced_cfg c1 e (SNext x) ->
  sstep_cfg segs alloc_forced_cfg c2 e (SNext (succ_eqv c2 x)) /\ cfg_eqv x (succ_eqv c2 x).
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

Lemma succ_eqv_bwd : forall c1 c2 e st, cfg_eqv c1 c2 -> sstep_cfg segs alloc_forced_cfg c2 e st ->
  (exists x, sstep_cfg segs alloc_forced_cfg c1 e (SNext x) /\ st = SNext (succ_eqv c2 x)) \/ sstep_cfg segs alloc_forced_cfg c1 e SError.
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
