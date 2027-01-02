(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RF_am_F.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import F_malloc_free MallocTree MallocModel_B F_ntf_B MallocKit_B MallocKit_B3 F_am_A F_am_K F_am_C F_am_F.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.MallocP Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B3 RF_mm_syscalls RF_ntf_A RF_am_A RF_am_K RF_am_C.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RF_am_F () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc7CeilWinAceil_window_holdsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Malloc7CeilWin;ceil_windowI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics5Riscv3Sem2w0C45stdpp9bitvector;definitions9bv_signedK45stdpp9bitvector;definitions2bv01K47Corelib7Numbers7BinNums1Z02C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1I47Corelib4Init5Logic2eq00C45stdpp9bitvector;definitions7Z_to_bvC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z01K47Corelib4Init5Logic2eq01C45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC4ELinuxProcessSemantics5Riscv3Sem5alu64K4ELinuxProcessSemantics5Riscv5Instr5aluop01C4ELinuxProcessSemantics5Riscv7Prelude4sextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Image5psegsI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit7MallocP:RMallocRep?rmprotect_entryK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romK4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI47Corelib4Init9Datatypes4prod00I4ELinuxProcessSemantics5Riscv5Instr5instr00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z7add_0_rC45stdpp9bitvector;definitions6bv_addK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast:sf_transMRC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_done".
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma ram_disp_fin : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (st : mstate) (p : aptr) (r : region),
  rmrep st m -> c_avail_meta_area_count (ctx st) <> 0 -> 0 <= c_avail_meta_area_count (ctx st) < 2^64 ->
  c_avail_meta_areas (ctx st) = Some p -> (s_regions st) !! (fst p) = Some r -> pgal (snd p) -> 0 <= snd p -> snd p + 4096 <= round_up_pg (r_len r) ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (conc st p)) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x21488) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x212e8) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until r. intros MR CNT CR AMA Hr SAL S0 S1.
  pose proof MR as (WF & (C1 & _) & _). unfold rctx_head_cells in C1. rewrite AMA in C1.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  pose proof WF as (_ & WR & _). destruct (WR _ _ Hr) as (RB0 & RBAL & RL0 & RBC & _). unfold OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  pose proof (conc_region' st p r Hr) as Cp. pose proof (round_up_pg_ge (r_len r)) as RU.
  assert (AL : Z.land (conc st p) 4095 = 0).
  { rewrite Cp. unfold pgal in SAL. change 4095 with (Z.ones 12). rewrite Z.land_ones by lia. change (2 ^ 12) with 4096.
    clear - RBAL SAL S0 RB0. Z.div_mod_to_equations. lia. }
  assert (AL' : Z.land 4095 (conc st p) = 0) by (rewrite Z.land_comm; exact AL).
  assert (PB : 0 <= conc st p < 2^64) by lia.
  clear RBAL RU RBC RL0 WR.
  unfold RCTX, RMLOCK, RSSP_GUARD in *.

  st1. st1.
  assert (CF : negb (bv_eqb (Z_to_bv 64 (c_avail_meta_area_count (ctx st))) (Z_to_bv 64 0)) = true)
    by (unfold bv_eqb; rewrite !unsigned_lit by lia; apply Bool.negb_true_iff; apply Z.eqb_neq; exact CNT).
  rewrite CF.

  st1. apply Bool.negb_true_iff in CF. rewrite CF. clear CF.
  st1. st1.

  st1. st1. rewrite ?AL, ?AL'. st1.
  change (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) with true. cbv iota.
  apply evt_done. reflexivity.
Qed.

Lemma ram_to_mprotect : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (P : Z),
  evt psegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 0x21498) sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 P)
                                   (Z_to_bv 64 P) (Z_to_bv 64 4096) (Z_to_bv 64 3) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 rmprotect_entry) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 P) a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x21488) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1 (kr_t_RF_am_F ()) [] "p%1p%2p%3p'2g0000p,4CE__O1g001Wp,4CE__O1g0038S10g003[S11g0049S12Q12Q12Q12Q12Q12g004^S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g005CQ11g005oS1;Q12Q13O1O1S1<O1S1=Q1:O2Q10Q11Q17O1S1>O1S1?Q1:g006TS1@Q10Q11Q15O1O1O1pB1000g0076S1Ag007TS1BQ1:g0082g009OS1Cg00:4Q11Q12Q12Q1;Q13O1O1O1S1DO1S1Eg00:\S1FQ1Eg00;?S1GQ1;Q13O1O1S1Hg00;]S1IQ1EQ1HO2O3S1JO2S1KO2Q1:g00<PS1LQ1:f0g00<jS1MQ19Q1HO2S1NO3i201bpB0120S1OQ1BQ1:Q1MQ19g00=PS1Pg00=mS1QQ1KO2O2Q1Og00>KS1RQ1:Q1NO2Q1MQ19Q1Pg00>eS1SQ19Q1MQ19Q1QO2O2Q1KO2O2g00?OS1TQ1QQ1KO2O6g00A3S1Ug00A[S1VQ1Cg00BGS1WQ1EQ19Q1JO3O3S1Xg00C2S1YQ1CQ1EQ1JO3O6Q1LQ1:Q1XQ1NQ1:eO3g00DQS1Zg00F0S1[g00GFS1\Q1LQ1\f0g00HMS1]g00IaS1^Q1MQ19Q1GQ12Q12Q12Q1;Q1;Q12Q12Q1;Q12Q12Q1;Q12Q1;Q16O1O1O1O1O1O1O1O1S1_O1S1`O1O1O1O1O1O2S1afRfQfPfOfNfMQ1MQ19Q1GQ12Q12Q12Q12Q12Q12Q18O1S1bO1O1O1O1O1O1S1cO2S1dQ1MQ19f2O2S1eQ1eQ1dQ1NfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7OOS1ff5Q1MQ19g00K5O2S1gf4g00L^Q1:O1S1hf3g00M@S1iQ1[O1O7S1jO3i213ms'pB0121S1kQ1^f5fQfPfOfNfMfLQ1dQ1MQ19f1O2S1lfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6OOf4Q1MQ19Q1GQ12Q12Q12Q1;Q12Q1_O1O1S1mO1O1O1O1O2S1nf3Q1hf2Q1iQ1[O1Q1FQ1>Q1GQ1;Q1;Q12Q12Q1;Q12Q12Q12Q12Q1;Q1;Q12Q12Q12Q12Q12Q12Q12Q1DO1O1O1S1oO1O1O1O1O1O1O1O1S1pO1O1O1O1O1O1O1O1S1qQ1IQ1>Q1qO2O3S1rg00N^S1sQ1VQ1FQ1=Q1GQ1DO1Q1IQ1=Q1GQ1pO1O2O3Q1FQ1=Q1QQ1IQ1=Q1GQ1oO1O2O3Q1JO4S1tQ1GQ14O1S1uQ1]g00OJS1vQ1:Q1vQ1:Q1vQ1:Q1vQ1:Q1vQ1:Q1vQ1:g00P7Q1:O1S1wg00PdS1xQ1:f6O2S1yQ1wO4Q1xQ1:fFO2S1zQ1wO4Q1xQ1:fLO2S1{Q1vQ1:Q1wQ1xQ1:f>O2Q1wO4S1|O4S1}Q1xQ1:fPO2S1~Q1vQ1:Q1vQ1:Q1wQ1xQ1:fBO2Q1wO4S20Q1xQ1:fJO2Q1vQ1:Q1wQ1xQ1:f:O2Q1wO4S21O4S22O4Q1xQ1:f5O2S23Q1vQ1:Q1vQ1:Q1vQ1:Q1wQ1xQ1:fDO2Q1wO4S24Q1xQ1:Q1lO2S25Q1vQ1:Q1wQ1xQ1:f<O2Q1wO4S26O4Q1xQ1:fNO2S27Q1vQ1:Q1vQ1:Q1wQ1xQ1:f@O2Q1wO4S28Q1xQ1:fHO2S29Q1vQ1:Q1wQ1xQ1:f8O2Q1wO4S2:O4S2;O4S2<O4S2=Q1hQ1vQ1:Q1vQ1:Q1vQ1:Q1vQ1:Q1wQ1xQ1:fEO2Q1wO4S2>Q1xQ1:Q1dO2S2?Q1vQ1:Q1wQ1xQ1:f=O2Q1wO4S2@O4Q1xQ1:fOO2S2AQ1vQ1:Q1vQ1:Q1wQ1xQ1:fAO2Q1wO4S2BQ1xQ1:Q1NO2S2CQ1vQ1:Q1wQ1xQ1:f9O2Q1wO4S2DO4O4S2EQ1xQ1:fQO2S2FQ1vQ1:Q1vQ1:Q1vQ1:Q1wQ1xQ1:fCO2Q1wO4S2GQ1xQ1:fKO2Q1vQ1:Q1wQ1xQ1:f;O2Q1wO4S2HO4S2IQ1xQ1:fMO2S2JQ1vQ1:Q1vQ1:Q1wQ1xQ1:f?O2Q1wO4S2KQ1xQ1:fGO2S2LQ1vQ1:Q1wQ1xQ1:f7O2Q1wO4S2MO4S2NO4O4O4S2Of4Q1MQ19Q1GQ12Q12Q1;Q1mO1O1O1O1O2S2Pf3Q1hf2Q1iQ1[O1O7Q1RQ1@Q1?O1S2QQ1xQ1?Q1rO2S2RO2Q1LQ2Qg00QFS2SQ1[Q1nO2Q2RO3dQ1Rg00RHS2Tg00RhS2UO2S2VQ1LQ2Tg00SHS2WQ1rO1Q2UO3dQ1RQ1@g00THg00ThS2XQ1AO2S2YO1S2ZQ1xQ2Yg00UTS2[Q2XQ1AQ1tQ1uO4O2S2\O2Q1LQ2Zg00V4S2]Q1rO1Q2\O3dg00VeS2^Q1:Q1:g00XAS2_Q1\Q1]Q1vQ1:Q1vQ1:Q1vQ1:Q1vQ1:Q1vQ1:Q2MQ2LQ1wO4Q2JQ2KO4S2`Q2FQ2IO4Q1yQ1vQ1:Q1vQ1:Q2>Q1xQ1:Q1eO2S2aQ2@O4Q2AQ1vQ1:Q2BQ1xQ1:fIO2Q2DO4S2bO4S2cO4S2dQ1hQ1vQ1:Q1vQ1:Q1vQ1:Q1vQ1:Q1wQ1zQ1wO4S2eQ2?Q1|O4S2fQ1~Q1vQ1:Q20Q1xQ1:f0O2S2gQ21O4O4Q1xQ1:fRO2S2hQ1vQ1:Q1vQ1:Q24Q1{Q26O4Q27Q2;O4O4O4f5Q2Pf4Q1hf3Q1iQ1[O1O7O2i221tpB0122Q1XQ1Nf0O5Q1ZQ1[Q1kQ2Of4Q2Pf3Q1hf2Q1iQ1[O1Q1FQ1>Q1GQ1;Q1;Q12Q12Q1;Q12Q12Q12Q1;Q12Q1;Q12Q12Q12Q12Q1;Q14O1S2iO1O1O1O1O1O1O1O1S2jO1O1O1O1O1O1O1O1S2kQ1IQ1>Q2kO2O3S2lQ1sQ1VQ1FQ1=Q1GQ12Q1<O1S2mO1Q1IQ1=Q1GQ2jO1O2O3Q1FQ1=Q1GQ2iO1S2nQ1IQ1=Q2nO2O3Q1FQ1EQ1QQ1IQ1EQ1QO2O3S2oO4S2pQ1uQ1]Q1vQ1:Q2=Q1hQ1vQ1:Q2EQ2FQ1vQ1:Q1vQ1:Q2GQ25Q2HO4Q2JQ2NO4O4S2qO4S2rf4Q1MQ19Q1GQ12Q12Q12Q12Q1`O1S2sO1O1O1O1O2S2tf3Q1hf2Q1iQ1[O1O7Q1RQ2QQ1xQ1?Q2lO2S2uO2Q1LQ2QQ2SQ1[Q2PO2Q2uO3dQ2VQ1LQ2TQ2WQ2lO1Q2UO3dQ1RQ2ZQ1xQ2YQ2[Q2XQ1AQ2pQ1uO4O2S2vO2Q1LQ2ZQ2]Q2lO1Q2vO3dQ2^Q1:Q1:Q2_Q1\Q1]Q1vQ1:Q2dQ1hQ1vQ1:Q1vQ1:Q2fQ1~Q1vQ1:Q20Q2CQ21O4O4S2wQ2hQ1vQ1:Q1vQ1:Q24Q2gQ26O4Q27Q2;O4O4O4f5Q2tf4Q1hf3Q1iQ1[O1O7O2pB0122Q1UQ1VQ1lQ1WQ1EQ19Q2oO3S2xO3S2yQ1lg00YIS2zQ1:Q2yQ1MQ19Q1Pf1Q1QO2S2{O2S2|Q1lQ2zQ1:Q2yQ1MQ19Q1PQ1SQ19Q1lO2Q1QO2O2Q2|Q1YQ1lQ1EQ2oO3Q1Tf1Q1QO2O6g00YgQ1AQ1:Q1MQ19O1Q2{f1g00ZDf1O1O6O6O5Q1ZQ1[Q1kQ2rf4Q2tf3Q1hf2Q1iQ1[O1Q1FQ1>Q1GQ1;Q1;Q12Q12Q1;Q12Q12Q1;Q1;Q12Q1;Q1bO1O1O1O1S2}O1O1O1O1O1O1O1O1S2~Q1IQ1>Q2~O2O3S30Q1sQ1VQ1FQ1=Q1GQ1;Q1<O1O1Q1IQ1=Q1GQ2}O1O2O3Q1FQ1=Q1GQ15O1S31Q1IQ1=Q31O2O3Q2oO4S32Q1uQ1]Q1vQ1:Q1vQ1:Q1vQ1:Q1}Q1~Q1vQ1:Q20Q2?Q21O4O4Q23Q2<O4Q1hQ2qO4f4Q1MQ19Q1GQ12Q12Q1;Q2sO1O1O1O1S33O2S34f3Q1hf2Q1iQ1[O1O7Q1RQ2QQ1xQ1?Q30O2S35O2Q1LQ2QQ2SQ1[Q2tO2Q35O3dQ2VQ1LQ2TQ2WQ30O1Q2UO3dQ1RQ2ZQ1xQ2YQ2[Q2XQ1AQ32Q1uO4O2S36O2Q1LQ2ZQ2]Q30O1Q36O3dQ2^Q1:Q1:Q2_Q1\Q1]Q1vQ1:Q1vQ1:Q1vQ1:Q2`Q2FQ1vQ1:Q2GQ2gQ2HO4O4Q1yQ2cO4Q1hQ1vQ1:Q2wQ2hQ1vQ1:Q1vQ1:Q24Q2aQ26O4Q27Q2;O4O4S37O4f5Q34f4Q1hf3Q1iQ1[O1O7O2pB0122Q1UQ1VQ1dQ2xO3S38Q1dQ2zQ1:Q38Q1MQ19Q1PQ1SQ19Q1dO2Q1QO2O2Q1MQ19Q1PQ1cQ1QO2O2Q1YQ1dQ1EQ2oO3Q1TQ1cQ1QO2O6O5Q1RQ1:Q1aO2Q1LQ1:g00ZeS39Q19Q34Q1MQ19Q1uO2O3S3:Q1aQ1:eO3Q1ZQ1[Q1\Q1LQ1\f0Q1]Q1^Q1afSfRfQfPfOfNQ1dQ1MQ19f3O2S3;Q3;Q1dQ1NfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8OOf6Q1gf5Q1hf4Q1iQ1[O1O7O3pB0121S3<Q1vQ1:Q1vQ1:Q1vQ1:Q2`Q2FQ1vQ1:Q2GQ2?Q2HO4O4S3=Q1yQ2cO4Q1hQ37O4f5Q34f4Q1hf3Q1iQ1[O1Q1FQ1>Q1GQ1;Q1;Q1;Q1;Q12Q1;Q1;Q1;Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q1;Q12Q12Q12Q1;Q1;Q1;Q1;Q1;Q1;Q13O1O1O1O1O1O1S3>O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3?O1O1O1O1O1O1O1O1S3@Q1IQ1>Q3@O2O3S3Ag00[JQ1FQ1=Q1GQ13O1Q1IQ1=Q1GQ3?O1O2O3Q1FQ11Q1;Q2mO1O1S3BQ1GQ12Q12Q12Q12Q1;Q3>O1O1O1O1O1O1S3CQ1IQ3BQ3CO2O3S3DO2S3EQ1uQ1]Q1vQ1:Q1vQ1:Q3=Q1xQ1:Q1aO2S3FQ2cO4Q1hQ37O4S3Gf5Q1MQ19Q1GQ12Q12Q1;Q12Q12Q12Q12Q1;Q12Q12Q1;Q12Q12Q1;Q15O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S3HO2S3If4Q1hf3Q1iQ1[O1O7S3JQ1RQ2QQ1xQ1?Q3AO2S3KO2Q1LQ2QQ2SQ1[Q34O2Q3KO3dQ2VQ1LQ2TQ2WQ3AO1Q2UO3dQ1RQ2ZQ1xQ2YQ2[Q2XQ1AQ3EQ1uO4O2S3LO2Q1LQ2ZQ2]Q3AO1Q3LO3dg00\6Q2_Q1\Q1]Q1vQ1:Q1vQ1:Q3=Q1xQ1:Q3:O2Q2cO4Q1hQ37O4f5Q39Q19Q34Q1WQ3BQ19Q3DO3O3S3Mf4Q1hf3Q1iQ1[O1O7O2Q2_Q1\Q1]Q3Gf5Q3Mf4Q1hf3Q1iQ1[O1O7O2Q2_Q1\Q3JO2Q2^Q1:Q1:Q2_Q1\Q1]Q1vQ1:Q1vQ1:Q1vQ1:Q1vQ1:Q1vQ1:Q2:Q29Q1wO4Q27Q28O4Q2hQ1vQ1:Q24Q2?Q26O4O4S3NQ2gQ1vQ1:Q1vQ1:Q2eQ1xQ1:Q3;O2S3OQ1|O4Q1~Q22O4S3PO4Q1hQ1vQ1:Q1vQ1:Q1vQ1:Q1vQ1:Q1wQ2LQ1wO4Q2?Q2KO4Q2FQ1vQ1:Q2GQ2CQ2HO4O4Q1xQ1:fSO2Q1vQ1:Q1vQ1:Q2>Q3OQ2@O4Q2AQ2bO4O4S3QO4f6Q3Mf5Q1hf4Q1iQ1[O1O7O2pB0122Q3:Q1af0O5g00]TQ1:Q2_Q1\Q1]Q1vQ1:Q1vQ1:Q3NQ3FQ3PO4Q1hQ3QO4f6f0f5Q1hf4Q1iQ1[O1O7O2i231ypB0123Q3MQ3Ig00_0Q33Q3HQ3BQ3DQ1RQ1AQ3HO2O5O4O5g00`KQ1[Q3<Q3JQ1RQ1\Q1]Q1ff5Q3If4Q1hf3Q1iQ1[O1O7O2Q1LQ1\Q3JQ1jO3eO4OBi243sfEpB2124OBOBOBpB2124i251PpB0125i261mpB0126i272fcpB0127i281FpB0128i292x1pB0129i2:2t6pB012:i2;2t5pB012;i2<2t4pB012<i2=2t3pB012=i2>3s11pB012>i2?3s10pB012?i2@2s9pB012@i2A2s8pB012Ai2B2s7pB012Bi2C2s6pB012Ci2D2s5pB012Di2E2s4pB012Ei2F2s3pB012Fi2G2s2pB012Gi2H2a7pB012Hi2I2a6pB012Ii2J2a5pB012Ji2K2a4pB012Ki2L2a3pB012Li2M2a2pB012Mi2N2a1pB012Ni2O2a0pB012Oi2P2t2pB012Pi2Q2t1pB012Qi2R2t0pB012Ri2S2tppB012Si2T2gppB012Ti2U2sppB012Ui2V<CEIL_RANGE__pB212Vo").
Qed.

Lemma ram_mp_ok0 : forall (sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte),
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x213f8) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x21498) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros.
  st1. rewrite bv_eqb_refl. cbv iota.
  apply evt_done. reflexivity.
Qed.

Lemma ram_mp_fail : forall (sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 raw s0o s1o s2o s3o s4o : word) F fc
    (m0 m : word -> option byte) (junk : list byte) (lo e : Z) (st : mstate),
  rmrep st m -> mem_inv psegs m -> tp = Z_to_bv 64 0x3a900 ->
  rw_cells psegs m (errno_addr tp) [C4 (Z_to_bv 64 e)] -> 1 <= e <= 4095 -> e <> 38 ->
  rpres_except (ram_fp st lo (bv_unsigned sp)) m0 m -> wmono psegs m0 m ->
  rw_cells psegs m (bv_unsigned sp + -64) (ram_frame junk s4o s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -64) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - 64 ->
  evt psegs (fun ms' => ram_ret_post raw sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo st m0 st (Z_to_bv 64 0) ms'
                        /\ rw_cells psegs (ms_mem ms') (errno_addr tp) [C4 (Z_to_bv 64 e)])
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x21498) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until st. intros MR MI TP ERR ER E38 PE0 WM0 FR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof MR as (_ & _ & (_ & _ & _ & _ & GUARD) & _).
  subst tp. rewrite (unsigned_lit 0x3a900) in * by lia. change (239872 + -164) with 239708 in *.
  change (Z_to_bv 64 e) with (wz e) in ERR.
  unfold RCTX, RMLOCK, RSSP_GUARD, ram_frame, OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.

  st1. change (bv_eqb (Z_to_bv 64 (-1)) (Z_to_bv 64 0)) with false. cbv iota.

  st1. st1. st1. st1.

  st1. rewrite sx32_wz by lia. st1. st1.
  assert (CF : bv_eqb (wz e) (Z_to_bv 64 38) = false)
    by (unfold bv_eqb, wz; rewrite !unsigned_lit by lia; apply Z.eqb_neq; exact E38).
  rewrite CF; clear CF.

  st1. st1. st1. st1. st1. if_cases K; zify_cond K. { exfalso. apply K. reflexivity. }

  st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MRX : rmrep st mX) end.
  { eapply rmrep_transport_high; [exact MR| exact MU| exact WM|]. intros l h [E|[]]; inversion E; subst; unfold OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.Malloc.MCEIL; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; lia. }
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. split.
  - unfold ram_ret_post. do 15 eexists. split; [reflexivity|].
    split.
    { eapply rpres_except_trans; [exact PE0|].
      apply (rpres_except_of_munch_cov (ram_fp st lo (bv_unsigned sp))) in MU; [exact MU|exact WM|].
      cbn [ivs_covered]. split; [|exact I]. intros x Hx. apply ram_fp_stack. lia. }
    split; [eapply wmono_trans; [exact WM0| exact WM]|]. split; [assumption|]. split; [exact ST|]. exact MRX.
  - cbn [ms_mem]. change (wz e) with (Z_to_bv 64 e) in ERR. exact ERR.
Qed.
End WithCeiling0.
