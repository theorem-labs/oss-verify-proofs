(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/B/D_trwalk.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 86 of its 208 lines of code are new or changed and 85 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_iface D_defs D_kit D_libiface D_clx D_trpro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_D_trwalk () := "I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums8positive01I47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:munch_reflK47Corelib4Init9Datatypes4list01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame:wmono_reflC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepI47Corelib4Init5Logic2eq00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums1Z03K47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romK45stdpp9bitvector;definitions2bv01C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr08K4ELinuxProcessSemantics5Riscv5Instr5aluop01K4ELinuxProcessSemantics5Riscv7Prelude4tree02K4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K47Corelib4Init5Logic2eq01C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallI47Corelib4Init9Datatypes4prod00I4ELinuxProcessSemantics5Riscv5Instr5instr00K47Corelib4Init9Datatypes4prod01C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTK4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C4ELinuxProcessSemantics5Riscv3Sem5alu64C4ELinuxProcessSemantics5Riscv7Prelude4sextC47Corelib4Init5Logic8eq_transC56Stdlib6ZArith6BinInt1Z3addC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z7add_0_rK4ELinuxProcessSemantics5Riscv5Instr5instr03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_cong1C45stdpp9bitvector;definitions6bv_addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_btgtC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC4ELinuxProcessSemantics5Riscv3Sem2w0C45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_done".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Lemma wr_at_app' : forall segs m a n1 n2, (0 <= n1)%Z -> (0 <= n2)%Z ->
  wr_at segs m a (n1 + n2) <-> wr_at segs m a n1 /\ wr_at segs m (a + n1) n2.
Proof.
  intros segs m a n1 n2 H1 H2. unfold wr_at. split.
  - intros (Ha & Hb & H). repeat split; try lia.
    + intros i Hi. apply H. lia.
    + intros i Hi. replace (a + n1 + i)%Z with (a + (n1 + i))%Z by lia. apply H. lia.
  - intros ((Ha & Hb & HA) & (Ha' & Hb' & HB)). repeat split; try lia.
    intros i Hi. destruct (Z.lt_ge_cases i n1).
    + apply HA. lia.
    + replace (a + i)%Z with (a + n1 + (i - n1))%Z by lia. apply HB. lia.
Qed.

Lemma rw_cells_app' : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <-> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  rewrite wr_at_app' by lia. rewrite bytes_at_app.
  split.
  - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)).
    rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)).
    rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
Qed.

Lemma rw_cells_addr : forall segs m A A' cs, rw_cells segs m A cs -> A = A' -> rw_cells segs m A' cs.
Proof. intros segs m A A' cs H <-. exact H. Qed.

Lemma tr_copy_walk : forall (sp owned : Z) (gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  0 < owned < 2^64 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1
                          (Z_to_bv 64 owned) s1 s0 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 F fc e_memcpy m))
    (MS (mkR (Z_to_bv 64 RET_MALLOC) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 owned)
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 RET_MALLOC) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Ho MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EO : bv_unsigned (Z_to_bv 64 owned) = owned) by (apply unsigned_lit; lia).
  step. if_false. do 4 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma tr_copy_ret_walk : forall (sp owned : Z) (gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : word -> option byte),
  mem_inv bsegs m ->
  evt bsegs (eq (MS (mkR (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 (Z_to_bv 64 owned) v a1 a2 a3 a4 a5 a6 a7
                       (Z_to_bv 64 owned) s3 s4 s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom bsegs)))
    (MS (mkR (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 v
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 RET_MEMCPY) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1 (kr_t_D_trwalk ()) [] "p%1p%2p%3p'2g0000S10Q10g000NS11g0011S12g001OS13Q13Q13Q13Q13Q13g0024S14O1O1S15O1S16O1S17O1S18O1O1S19O1S1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g002YQ12g003ES1;Q13Q14O1O1S1<O1S1=Q1:O2Q11Q12Q18O1S1>O1S1?Q1:g003jS1@Q11Q12Q16O1O1O1pB1000g004Lg005bS1Af0O2g0079g008TS1Bg0094S1CO1f1O2g00:HQ1BQ1CO1f1f1O3g00;^Q1Af2O2g00=9Q1Af2f2O3g00>OS1DQ1Ag00?nS1Eg00@HS1Fg00AOS1Gg00BcS1Hg00D7S1IQ19g00D]S1JQ13Q13Q1;Q13Q1;Q1;Q13Q1;Q13Q13Q1;Q1;Q13Q13Q1;Q17O1O1O1O1O1O1O1O1S1KO1O1O1S1LO1O1O1O1O1O2S1MQ1IQ19fSO2S1NfQfPfOfNfMfLQ1IQ19fRO2S1OfJfIfHfGfFfEfDfCQ1OfBfAf@Q1IQ19g00E;S1PO2S1QQ1IQ19g00EYQ13Q14O1O1O2S1Rf=f<f;f:f9f8f7f6OOf5Q1IQ19Q1JQ13Q13Q1;Q13Q1;Q1;Q1;Q1KO1O1S1SO1O1S1TO1O1O1O1O2S1Uf4g00F7Q1:O1S1Vf3g00FYS1WQ1AO1O7O2S1XQ1HQ1MQ1NfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCQ1OfBfAf@f?f>f=f<f;f:f9f8f7f6OOf5Q1Mf4Q1Vf3Q1WQ1AO1g00H7S1YQ1>Q1JQ1;Q1;Q13Q13Q1;Q13Q13Q1;Q13Q13Q1;Q13Q13Q13Q13Q13Q1;Q15O1S1ZO1S1[O1O1O1O1O1O1O1O1S1\O1O1O1O1O1O1O1O1S1]g00HZS1^Q1>Q1]O2O3S1_g00IMS1`g00J9S1aQ1YQ1=Q1JQ1ZO1Q1^Q1=Q1JQ1\O1O2O3Q1YQ1=Q1JQ1[O1S1bQ1^Q1=Q1bO2O3Q1YQ12Q13Q13Q1;Q14O1O1S1cO1O1S1dQ1PQ1^Q1dQ1PO2O3S1eO4S1fQ1JQ15O1S1gQ1Gg00JeS1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:g00KRQ1:O1S1ig00L?S1jQ1:f6O2Q1iO4Q1jQ1:fEO2S1kQ1iO4Q1jQ1:fMO2S1lQ1hQ1:Q1iQ1jQ1:f>O2Q1iO4S1mO4Q1jQ1:fQO2S1nQ1hQ1:Q1hQ1:Q1iQ1jQ1:fBO2Q1iO4Q1jQ1:fIO2S1oQ1hQ1:Q1iQ1jQ1:f:O2Q1iO4S1pO4S1qO4Q1jQ1:Q1MO2S1rQ1hQ1:Q1hQ1:Q1hQ1:Q1iQ1jQ1:fCO2Q1iO4S1sQ1jQ1:Q1OO2S1tQ1hQ1:Q1iQ1jQ1:f<O2Q1iO4S1uO4Q1jQ1:fOO2S1vQ1hQ1:Q1hQ1:Q1iQ1jQ1:f@O2Q1iO4S1wQ1jQ1:fGO2S1xQ1hQ1:Q1iQ1jQ1:f8O2Q1iO4S1yO4S1zO4O4Q1VQ1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q1iQ1jQ1:fDO2Q1iO4S1{Q1jQ1:fLO2S1|Q1hQ1:Q1iQ1jQ1:f=O2Q1iO4S1}O4Q1jQ1:fPO2S1~Q1hQ1:Q1hQ1:Q1iQ1jQ1:fAO2Q1iO4Q1jQ1:fHO2S20Q1hQ1:Q1iQ1jQ1:f9O2Q1iO4S21O4S22O4Q1jQ1:Q1NO2S23Q1hQ1:Q1hQ1:Q1hQ1:Q1iQ1tQ1iO4Q1jQ1:fJO2S24Q1hQ1:Q1iQ1jQ1:f;O2Q1iO4S25O4Q1jQ1:fNO2S26Q1hQ1:Q1hQ1:Q1iQ1jQ1:f?O2Q1iO4S27Q1jQ1:fFO2S28Q1hQ1:Q1iQ1jQ1:f7O2Q1iO4S29O4O4O4O4S2:f5Q1IQ19Q1JQ13Q13Q13Q1;Q1LO1O1O1O1O1S2;O2S2<f4Q1Vf3Q1WQ1AO1O7g00LaS2=Q1@Q1?O1S2>Q1jQ1?Q1_O2S2?O2Q1EQ2>g00M;S2@Q1AQ1MO2Q2?O3dQ2=g00N=S2Ag00N]S2BO2S2CQ1EQ2Ag00O=S2DQ1_O1Q2BO3dQ2=Q1@g00P=g00P]S2EQ10O2S2FO1S2GQ1jQ2Fg00QIS2HQ2EQ10Q1fQ1gO4O2S2IO2Q1EQ2Gg00QiS2JQ1_O1Q2IO3dg00RZS2KQ1:Q1:g00T6S2LQ1FQ1GQ1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q29Q28Q1iO4Q26Q27O4Q1jQ1:fRO2S2MQ1hQ1:Q1sQ24Q25O4S2NO4S2OQ1rQ1hQ1:Q1hQ1:Q1{Q1jQ1:f0O2S2PQ1}O4Q1~Q22O4O4Q1VQ1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q1iQ1kQ1iO4S2QQ1lQ1mO4Q1nQ1qO4S2RQ1jQ1:Q1IQ19fTO2S2SO2S2TQ1hQ1:Q1hQ1:Q1hQ1:Q1iQ23Q1iO4Q1jQ1:fKO2S2UQ1uO4S2VQ1vQ1zO4O4S2WO4f6Q2<f5Q1Vf4Q1WQ1AO1O7O2i201tpB0120g00U>S2XQ1aQ1Og00UfS2YQ1dQ19Q1eO3S2ZO3S2[Q1Og00VQS2\Q1:Q2[Q1IQ19g00VoS2]fRQ1PO2S2^O2S2_Q1OQ2\Q1:Q2[Q1IQ19Q2]g00WLS2`Q19Q1OO2Q1PO2O2Q2_g00X6S2aQ1OQ1dQ1eO3g00YUS2bfRQ1PO2O6g00[9Q10Q1:Q1IQ19O1Q2^fRg00[VfRO1O6O6O5Q1DQ1AQ1XQ2:f5Q2<f4Q1Vf3Q1WQ1AO1Q1YQ1>Q1JQ1;Q1;Q1;Q1;Q13Q1;Q1;Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q1;Q1cO1O1O1S2cO1O1O1O1O1O1O1O1O1O1O1O1O1S2dO1O1O1O1O1O1O1O1S2eQ1^Q1>Q2eO2O3S2fg00\7Q1YQ1=Q1PQ1^Q1=Q1JQ2dO1O2O3Q1YQ12Q1;Q13Q1<O1O1O1S2gQ1JQ2cO1S2hQ1^Q2gQ2hO2O3S2iO2S2jQ1gQ1GQ2:f5Q1IQ19Q1JQ13Q13Q1;Q1;Q13Q1SO1O1O1O1O1O1S2kO2S2lf4Q1Vf3Q1WQ1AO1O7Q2=Q2>Q1jQ1?Q2fO2S2mO2Q1EQ2>Q2@Q1AQ2<O2Q2mO3dQ2CQ1EQ2AQ2DQ2fO1Q2BO3dQ2=Q2GQ1jQ2FQ2HQ2EQ10Q2jQ1gO4O2S2nO2Q1EQ2GQ2JQ2fO1Q2nO3dg00\cQ1:Q2LQ1FQ1GQ1hQ1:Q1hQ1:Q2OQ1rQ1hQ1:Q1hQ1:Q1{Q23Q1}O4Q1~Q22O4O4S2oQ1VQ2WO4S2pf6f0f5Q1Vf4Q1WQ1AO1O7O2i211ypB0121g00^?Q19Q2<Q2YQ2gQ19Q2iO3O3Q2lg00^dQ2;Q2kQ2gQ2iQ2=Q10Q2kO2O5O4g00`?S2qQ1:g00`]S2rg00b:S2sg00b_S2tQ1dQ1eO2S2uO2Q1:Q1EQ1:f0Q1QO3i221bpB0122S2vQ2qQ1:Q1IQ19Q2]Q1PQ2uO2O2Q2vQ2=Q1:Q1QO2Q1IQ19Q2]Q2`Q19Q1QO2S2wQ2uO2O2Q2bQ1PQ2uO2O6Q2XQ1aQ2sQ2ZO3S2xQ2aQ2sQ1dQ1eO3O6Q1EQ1:Q2xQ1QQ1:eO3Q1DQ1AQ1EQ1FQ1GQ1HQ1MQ2SfRfQfPfOfNfMQ1NfKfJfIfHfGfFfEfDQ1NfCfBfAQ1QQ1Rf>f=f<f;f:f9f8f7OOf6Q1Uf5Q1Vf4Q1WQ1AO1O7O2Q2pf6Q2lf5Q1Vf4Q1WQ1AO1Q1YQ1>Q1JQ1;Q1;Q13Q13Q1;Q13Q13Q13Q1;Q1<O1S2yO1S2zO1O1O1O1O1O1O1O1S2{Q1^Q1>Q2{O2O3S2|Q1`Q1aQ1YQ1=Q1JQ2zO1S2}Q1^Q1=Q2}O2O3Q1YQ1=Q1PQ1^Q1=Q1PO2O3Q1eO4S2~Q1gQ1GQ1hQ1:Q2oQ1VQ1hQ1:Q2RQ2TQ1hQ1:Q2VQ1vQ1hQ1:Q1hQ1:Q1iQ1jQ1:Q1QO2Q1iO4S30Q1xQ1yO4O4O4O4f6Q1IQ19Q1JQ13Q13Q13Q1TO1O1O1O1O2S31f5Q1Vf4Q1WQ1AO1O7Q2=Q2>Q1jQ1?Q2|O2S32O2Q1EQ2>Q2@Q1AQ2lO2Q32O3dQ2CQ1EQ2AQ2DQ2|O1Q2BO3dQ2=Q2GQ1jQ2FQ2HQ2EQ10Q2~Q1gO4O2S33O2Q1EQ2GQ2JQ2|O1Q33O3dQ2KQ1:Q1:Q2LQ1FQ1GQ1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q1yQ1xQ1iO4S34Q1vQ1wO4Q1jQ1:fSO2S35Q1hQ1:Q1{Q2UQ1uO4S36O4Q1rQ1hQ1:Q1hQ1:Q2QQ2TQ1mO4Q1nQ1qO4S37O4S38Q1VQ1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q1iQ28Q1iO4S39Q26Q27O4Q2MQ2NO4S3:Q1jQ1:Q1IQ19fUO2S3;O2S3<Q1hQ1:Q1hQ1:Q1hQ1:Q1iQ2TQ1iO4Q1|Q1}O4S3=Q1~Q1hQ1:Q1hQ1:Q1iQ2PQ1iO4S3>Q20Q21O4O4O4O4f7Q31f6Q1Vf5Q1WQ1AO1O7O2pB0120Q2xQ1Qf0O5Q2qQ1:Q2rQ2sQ2tQ1dQ1YQ1dQ1JQ13Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q14O1O1O1O1O1O1O1O1O1O1O1S3?O1S3@Q1^Q1dQ3@O2O3S3AO2S3BO2Q1:Q1EQ1:f0Q1RO3pB0122S3CQ2qQ1:Q1IQ19Q2]Q1PQ3BO2O2Q3CQ2=Q1:Q1RO2Q1IQ19Q2]Q2wQ3BO2O2Q2bQ1PQ3BO2O6Q2XQ1aQ2sQ2YQ1dQ19Q3AO3O3S3DQ2aQ2sQ1dQ3AO3O6Q1EQ1:Q3DQ1RQ1:eO3Q1DQ1AQ1EQ1FQ1GQ1HQ1MQ3;fSfRfQfPfOfNQ2SfLfKfJfIfHfGfFfEQ2SfDfCfBQ1QQ1Rf?f>f=f<f;f:f9f8OOf7Q1Uf6Q1Vf5Q1WQ1AO1O7O2S3EQ1hQ1:Q38Q1VQ1hQ1:Q3:Q3<Q1hQ1:Q3=Q1~Q1hQ1:Q30Q20Q21O4O4O4S3FO4f7Q31f6Q1Vf5Q1WQ1AO1Q1YQ1>Q1JQ1;Q1;Q13Q13Q1;Q13Q13Q1;Q1;Q1;Q13Q1;Q13Q13Q13Q13Q13Q13Q13Q13Q3?O1O1O1O1O1S3GO1O1O1O1O1O1O1O1S3HO1O1O1O1O1O1O1O1S3IQ1^Q1>Q3IO2O3S3JQ1`Q1aQ1YQ1=Q1JQ1;Q2yO1O1Q1^Q1=Q1JQ3HO1O2O3Q1YQ1=Q1PQ1^Q1=Q1JQ3GO1O2O3Q3AO4S3KQ1gQ1GQ1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q34Q1vQ1hQ1:Q1iQ1jQ1:Q1RO2Q1iO4O4Q35Q36O4Q1rQ37O4Q1VQ3FO4f7Q1Uf6Q1Vf5Q1WQ1AO1O7S3LQ2=Q2>Q1jQ1?Q3JO2S3MO2Q1EQ2>Q2@Q1AQ31O2Q3MO3dQ2CQ1EQ2AQ2DQ3JO1Q2BO3dQ2=Q2GQ1jQ2FQ2HQ2EQ10Q3KQ1gO4O2S3NO2Q1EQ2GQ2JQ3JO1Q3NO3dQ2KQ1:Q1:Q2LQ1FQ1GQ1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q21Q20Q1iO4Q1~Q3>O4Q1jQ1:fTO2Q1hQ1:Q2QQ1|Q1}O4O4Q1rQ1hQ1:Q1hQ1:Q39Q3<Q27O4Q2MQ2NO4O4Q1VQ1hQ1:Q1hQ1:Q1hQ1:Q1hQ1:Q1iQ1xQ1iO4Q1vQ1wO4Q35Q36O4Q1jQ1:Q1IQ19fVO2O2Q1hQ1:Q1hQ1:Q1hQ1:Q1iQ3<Q1iO4Q1lQ1mO4Q1nQ1hQ1:Q30Q1oQ1pO4O4O4O4f8Q1Uf7Q1Vf6Q1WQ1AO1O7O2pB0120Q3DQ1Rf0O5g00cGQ1AQ3EQ3LQ2=Q1FQ3LO2O4OBi233sfEpB2123OBpB2123OBOBi242WMpB2124i252MUpB2125i262MIpB0126i271mpB0127i282fcpB0128i291FpB0129i2:2t6pB012:i2;2t5pB012;i2<2t4pB012<i2=2t3pB012=i2>3s11pB012>i2?3s10pB012?i2@2s9pB012@i2A2s8pB012Ai2B2s7pB012Bi2C2s6pB012Ci2D2s5pB012Di2E2s4pB012Ei2F2s3pB012Fi2G2a7pB012Gi2H2a6pB012Hi2I2a5pB012Ii2J2a4pB012Ji2K2a3pB012Ki2L2a2pB012Li2M2a1pB012Mi2N1vpB012Ni2O2s1pB012Oi2P2s0pB012Pi2Q2t2pB012Qi2R2t1pB012Ri2S2t0pB012Si2T2tppB012Ti2U2gppB012Ui2V5ownedpB012Vi2W2sppB012Wo").
Qed.

Lemma tr_loop_top : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word) (v : byte)
    F fc (m : word -> option byte),
  rw_cells bsegs m IN_CB [C1 v] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 ms' = entry_st (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 s1 s0 a2 a3 a4 a5 a6 a7 s2 s3
                          (Z_to_bv 64 TR_LATCH) s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fuzz m'
       /\ munch [(IN_CB, IN_CB + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' IN_CB [C1 (Z_to_bv 8 1)])
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 TR_LATCH) s5 (Z_to_bv 64 0)
             (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros INCB MI. unfold TR_LATCH in *. unfold IN_CB in INCB.
  pose proof (munch_refl [(IN_CB, IN_CB + 1)] m) as MU. unfold IN_CB in MU. pose proof (wmono_refl bsegs m) as WM.
  step. step.
  change (le1 (Z_to_bv 64 1)) with (le1 (zxb (Z_to_bv 8 1))). mem_after_store.
  step. step. step.
  apply evt_done. eexists. split; [unfold entry_st; reflexivity|].
  unfold IN_CB. split; [assumption|]. split; [assumption|]. split; assumption.
Qed.

Lemma tr_fuzz_ret_walk : forall (sp : Z) (gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word) (v : byte)
    F fc (m : word -> option byte) (lo : Z),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  rw_cells bsegs m IN_CB [C1 v] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte) junk,
                 ms' = entry_st (Z_to_bv 64 RET_VPRINTF) (Z_to_bv 64 (sp - 80)) gp tp t0 t1 t2 s0 s1
                          (Z_to_bv 64 FMT_emit) (Z_to_bv 64 (sp - 80 + 24)) a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 0) (Z_to_bv 64 TR_LATCH) s5
                          (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_vprintf m'
       /\ munch [(sp - 80, sp); (IN_CB, IN_CB + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
       /\ rw_cells bsegs m' (sp - 80) [C8 (Z_to_bv 64 (sp - 80 + 24)); C8 (Z_to_bv 64 RET_EMIT); CB 8 junk]
       /\ rw_cells bsegs m' (sp - 80 + 24) [C8 (Z_to_bv 64 0)]
       /\ rw_cells bsegs m' (sp - 80 + 32) [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]
       /\ stk bsegs m' lo (sp - 80) /\ rw_cells bsegs m' IN_CB [C1 (Z_to_bv 8 0)])
    (MS (mkR (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0)
             a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 TR_LATCH) s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 RET_FUZZ) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros ST SL LO U16 UT INCB MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  unfold TR_LATCH in *. unfold IN_CB in INCB.
  pose proof (munch_refl [(sp - 80, sp); (IN_CB, IN_CB + 1)] m) as MU. unfold IN_CB in MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
  step. step.
  change (le1 (Z_to_bv 64 0)) with (le1 (zxb (Z_to_bv 8 0))). mem_after_store.
  step. step.

  carve_frame 80%nat ST.
  step. step.
  change (Z_to_le_bytes 8 RET_EMIT) with (le8 (Z_to_bv 64 RET_EMIT)). mem_after_store.
  do 3 step.
  step. change (Z_to_le_bytes 8 0) with (le8 (Z_to_bv 64 0)). mem_after_store.
  do 3 step.
  step. step.
  do 4 step.
  apply evt_done. do 2 eexists. split.
  { unfold entry_st, FMT_emit. replace (sp - 80 + 24) with (sp + -56) by lia. reflexivity. }
  replace (sp - 80) with (sp + -80) by lia.
  unfold IN_CB. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  idtac.
  lazymatch goal with FR : rw_cells bsegs _ (sp + -80) ?cs |- _ =>
    lazymatch cs with [?c0; ?c1; ?c2; ?c3; ?c4; ?c5; ?c6; ?c7; ?c8; ?c9] =>
      change cs with ([c0; c1; c2] ++ [c3] ++ [c4; c5; c6; c7; c8; c9]) in FR end end.
  lazymatch goal with FR : rw_cells bsegs _ (sp + -80) (_ ++ _ ++ _) |- _ =>
    apply rw_cells_app' in FR; destruct FR as [FR1 FR2]; apply rw_cells_app' in FR2; destruct FR2 as [FR2 FR3];
    cbn [cells_size csize Nat.add] in FR2, FR3;
    replace (sp + -80 + Z.of_nat 24 + Z.of_nat 8) with (sp + -80 + 32) in FR3 by lia;
    replace (sp + -80 + Z.of_nat 24) with (sp + -80 + 24) in FR2 by lia;
    split; [eapply rw_cells_addr; [| reflexivity]; replace (sp + -80 + 24) with (sp + -56) by lia; exact FR1|];
    split; [eapply rw_cells_addr; [exact FR2| lia]|]; split; [eapply rw_cells_addr; [exact FR3| lia]|] end.
  split; assumption.
Qed.

Lemma tr_emit_ret_walk : forall (sp k : Z) (gp tp t0 t1 t2 s0 s1 v a1 a2' a3' a4' a5' a6' a7' s2 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (a2 a3 a4 a5 a6 a7 : word) F fc (m : word -> option byte) (lo : Z) junk,
  stk bsegs m lo (sp - 80) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 -> 1 <= k <= 4 ->
  rw_cells bsegs m (sp - 80) [C8 (Z_to_bv 64 (sp - 80 + 24)); C8 (Z_to_bv 64 RET_EMIT); CB 8 junk] ->
  rw_cells bsegs m (sp - 80 + 24) [C8 (Z_to_bv 64 0)] ->
  rw_cells bsegs m (sp - 80 + 32) [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => (exists s3' : word,
                  (1 < k /\ ms' = MS (mkR (Z_to_bv 64 RET_EMIT) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 v a1 a2' a3' a4' a5' a6' a7'
                                           s2 s3' (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 (k - 1)) (Z_to_bv 64 0) (Z_to_bv 64 W_M2)
                                           s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom bsegs))
                   \/ (k = 1 /\ ms' = entry_st (Z_to_bv 64 RET_FREE) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1
                          s2 a1 a2' a3' a4' a5' a6' a7' s2 s3' (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 W_M2)
                          s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m))
                 /\ stk bsegs m lo sp)
    (MS (mkR (Z_to_bv 64 RET_VPRINTF) (Z_to_bv 64 (sp - 80)) gp tp t0 t1 t2 s0 s1 v
             a1 a2' a3' a4' a5' a6' a7' s2 (Z_to_bv 64 0) (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 RET_VPRINTF) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST SL LO U16 UT Hk FR1 FR2 FR3 MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  unfold TR_LATCH in *.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp - 80)) = sp - 80) by (apply unsigned_lit; lia).
  assert (FR : rw_cells bsegs m (sp - 80) ([C8 (Z_to_bv 64 (sp - 80 + 24)); C8 (Z_to_bv 64 0x84d18); CB 8 junk] ++ [C8 (Z_to_bv 64 0)]
                                            ++ [C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7])).
  { apply rw_cells_app'. split; [exact FR1|]. apply rw_cells_app'.
    pose proof (rw_cells_bound bsegs m _ _ FR1) as B1. cbn [cells_size csize Nat.add] in B1.
    split; [eapply rw_cells_addr; [exact FR2| cbn; lia]| eapply rw_cells_addr; [exact FR3| cbn; lia]]. }
  clear FR1 FR2 FR3. cbn [app] in FR.
  pose proof (stk_release bsegs m lo (sp - 80) _ ST FR ltac:(lia)) as ST'. cbn [cells_size csize Nat.add] in ST'.
  replace (sp - 80 + Z.of_nat 80) with sp in ST' by lia.

  assert (E19 : bv_swrap 32 (bv_unsigned (Z_to_bv 64 0) + -1) = -1).
  { rewrite unsigned_lit by lia. apply bv_swrap_small. change (bv_half_modulus 32) with (2^31). lia. }
  step. step. step. step. try rewrite E19. step. if_true.
  assert (EK : bv_swrap 32 (bv_unsigned (Z_to_bv 64 k) + -1) = k - 1).
  { rewrite unsigned_lit by lia. apply bv_swrap_small. change (bv_half_modulus 32) with (2^31). lia. }
  step. rewrite EK. replace (sp - 80 + 80) with sp by lia.
  assert (EK1 : bv_unsigned (Z_to_bv 64 (k - 1)) = k - 1) by (apply unsigned_lit; lia).
  destruct (Z.eq_dec k 1) as [K1|K1].
  - step. if_false. do 2 step.
    apply evt_done. split; [| exact ST']. eexists. right. split; [exact K1|].
    unfold entry_st. replace (k - 1) with 0 by lia. reflexivity.
  - step. if_true.
    apply evt_done. split; [| exact ST']. eexists. left. split; [lia|]. reflexivity.
Qed.

Lemma tr_free_ret_walk : forall (sp : Z) (gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (x0 x1 x2 x3 x4 x5 x6 x7 : word) F fc (m : word -> option byte) (lo : Z),
  stk bsegs m lo (sp - 80) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  tr_frame m sp (Z_to_bv 64 RET_TR) x0 x1 x2 x3 x4 x5 x6 x7 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 RET_TR) (Z_to_bv 64 sp) gp tp t0 t1 t2 x0 x1 (Z_to_bv 64 0)
                                      a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 RET_TR) fc None m (seg_rom bsegs)
                       /\ stk bsegs m lo sp)
    (MS (mkR (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (sp - 80)) gp tp t0 t1 t2 s0 s1 v
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 RET_FREE) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros ST SL LO U16 UT (junk & FR) MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp - 80)) = sp - 80) by (apply unsigned_lit; lia).
  do 3 step.
  do 11 step.
  release_frame FR ST sp.
  apply evt_done. split; [| exact ST].
  replace (sp - 80 + 80) with sp by lia. reflexivity.
Qed.
