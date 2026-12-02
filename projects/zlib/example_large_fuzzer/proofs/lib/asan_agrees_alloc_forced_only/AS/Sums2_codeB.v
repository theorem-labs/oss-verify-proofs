(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Sums2_codeB () := "I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums1Z02K45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics5Riscv5Instr5instr05K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C35stdpp9decidable;prod_eq_decC35stdpp6option=option_eq_decC35stdpp4base:decide_relK47Corelib4Init5Logic2eq01C35stdpp9decidable;bool_decideC35stdpp9decidableEbool_decide_eq_true_1I4ELinuxProcessSemantics5Riscv5Instr5instr00I47Corelib7Numbers7BinNums1Z00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e24K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K47Corelib7Numbers7BinNums8positive03K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics5Riscv5Instr<instr_eq_decC45stdpp7numbers1Z6eq_decI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K4ELinuxProcessSemantics5Riscv5Instr5instr08c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e28K4ELinuxProcessSemantics5Riscv5Instr5aluop01K4ELinuxProcessSemantics5Riscv5Instr5instr0:c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e2cK4ELinuxProcessSemantics5Riscv5Instr5instr06c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e30K4ELinuxProcessSemantics5Riscv5Instr5msize01K47Corelib4Init9Datatypes4bool02c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e34c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e38c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e3cK4ELinuxProcessSemantics5Riscv5Instr5instr07c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e40c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e44K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e48c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e4cK4ELinuxProcessSemantics5Riscv5Instr5instr0=c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e50K4ELinuxProcessSemantics5Riscv5Instr5aluop02c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e54K4ELinuxProcessSemantics5Riscv5Instr5aluop09c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e58K4ELinuxProcessSemantics5Riscv5Instr5aluop0:c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e5cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e60c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e64c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e68c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e6cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e70K4ELinuxProcessSemantics5Riscv5Instr5instr03c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e74c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e78c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e7cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e80K4ELinuxProcessSemantics5Riscv5Instr5msize04c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e84c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e88c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e8cK4ELinuxProcessSemantics5Riscv5Instr;branch_cond05K4ELinuxProcessSemantics5Riscv5Instr5instr04c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;Sums2_codeB7W_64e90".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Definition W_64e24 : bv 32 := 0x06060663.
Lemma D_64e24 : decode_any W_64e24 = Some (Branch BC_EQ 12 0 108, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00:Q#9R4P0P1g00<7g00<iR5#0R6#1#5R7%15#0R5#0#3g00=NR832g00=j=278%15R5#5%15#0#0#3;28C8%06#3C7,62R634R8P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=86=442d3>o"). Qed.

Definition W_64e28 : bv 32 := 0x00000693.
Lemma D_64e28 : decode_any W_64e28 = Some (OpImm ALU_ADD 13 0 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00@Rj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00A>#9R4P0P1g00Bdg00<iR5#0R6#2#5R7%25#0R5#2#3g00=NR831g00=jR9=178%05#5?198C8%06#3C7,62R634R9P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=96=442d3>o"). Qed.

Definition W_64e2c : bv 32 := 0x00d58733.
Lemma D_64e2c : decode_any W_64e2c = Some (Op ALU_ADD 14 11 13, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00CPj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00D<#8R4P0P1g00Bdg00<iR5#2R6#0R7#:R8%05R5#0#2#1g00=NR933%07#1=389%25#0#1=389C7%26#1C6,52R634R9P3P3%93P0g00>HP1g00?9C@,?2P4P6E;R6g00?RR4g00@2R2'<1=96=442d3>o"). Qed.

Definition W_64e30 : bv 32 := 0x00074703.
Lemma D_64e30 : decode_any W_64e30 = Some (Load SZ1 false 14 14 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;5p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00Ebj58Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00FN#9R4P0P1g00H4g00H`g00<iR5#0R6#1#5%15R5#1#0#3g00=NR732R8P8%05#0#5g00=j;27D8%06#3C7,62R634R7P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=76=442d3>o"). Qed.

Definition W_64e34 : bv 32 := 0x00070c63.
Lemma D_64e34 : decode_any W_64e34 = Some (Branch BC_EQ 14 0 24, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00I@#9R4P0P1g00<7g00<iR5#0R6#1#5R7%15R5#1#0#3g00=NR832g00=j=278%05R5#1#5%05#0#3;28C8%06#3C7,62R634R8P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=86=442d3>o"). Qed.

Definition W_64e38 : bv 32 := 0x00d507b3.
Lemma D_64e38 : decode_any W_64e38 = Some (Op ALU_ADD 15 10 13, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00CPj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00Jf#8R4P0P1g00Bdg00<iR5#2R6#0R7#:R8%05R5#0#0#1g00=NR933%27#1=389%25#0#1=389C7%26#1C6,52R634R9P3P3%93P0g00>HP1g00?9C@,?2P4P6E;R6g00?RR4g00@2R2'<1=96=442d3>o"). Qed.

Definition W_64e3c : bv 32 := 0x00168693.
Lemma D_64e3c : decode_any W_64e3c = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00@Rj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00LL#9R4P0P1g00Bdg00<iR5#0R6#1#5%15#0R7#1#2g00=NR833R9P9%07#5%25;38C8%06#2C7,62R634R8P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=86=442d3>o"). Qed.

Definition W_64e40 : bv 32 := 0x00e78023.
Lemma D_64e40 : decode_any W_64e40 = Some (Store SZ1 15 14 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00N2j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00N^#9R4P0P1g00H4g00<iR5#0R6#1#5R7%15R5#1R8#1#3g00=NR932%08#3=279%05#0#5g00=j;29C8%06#3C7,62R634R9P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=96=442d3>o"). Qed.

Definition W_64e44 : bv 32 := 0xfed614e3.
Lemma D_64e44 : decode_any W_64e44 = Some (Branch BC_NE 12 13 8168, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00PD#9R4P0P1g00Qjg00<iR5#1R6#0#5R7%05R5#1R8#1#2g00=NR933%08R8#2=379%58%05#0#0#0#0#0#1#0#1#1#1#2;39C8%16#2C7,62R634R9P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=96=442d3>o"). Qed.

Definition W_64e48 : bv 32 := 0x00060693.
Lemma D_64e48 : decode_any W_64e48 = Some (OpImm ALU_ADD 13 12 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00@Rj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00R\#9R4P0P1g00Bdg00<iR5#0R6#2#5R7%25#0R5#2#3g00=NR831%05R5#3=178%55g00=j;18C8%06#3C7,62R634R8P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=86=442d3>o"). Qed.

Definition W_64e4c : bv 32 := 0x00d505b3.
Lemma D_64e4c : decode_any W_64e4c = Some (Op ALU_ADD 11 10 13, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj12Tg002mj1:Tg003Kj11Tg003ij33Tg00CPj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00TB#8R4P0P1g00Bdg00<iR5#0R6#2R7#:R8%27#1g00=NR933%07#1=389%25#0#2#1=389C7%06#1C6,52R634R9P3P3%93P0g00>HP1g00?9C@,?2P4P6E;R6g00?RR4g00@2R2'<1=96=442d3>o"). Qed.

Definition W_64e50 : bv 32 := 0x40d6073b.
Lemma D_64e50 : decode_any W_64e50 = Some (Op32 ALU_SUB 14 12 13, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj12Tg002mj1:Tg003Kj11Tg003ij33Tg00Uhj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00VT#8R4P0P1g00X:g00<iR5#0R6#2#:R7%25R5#2#0#1g00=NR833%05R5#0#1=378%25#1=378C7%06#1C6,52R634R8P3P3%93P0g00>HP1g00?9C@,?2P4P6E;R6g00?RR4g00@2R2'<1=86=442d3>o"). Qed.

Definition W_64e54 : bv 32 := 0x00b76733.
Lemma D_64e54 : decode_any W_64e54 = Some (Op ALU_OR 14 14 11, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00CPj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00Xf#8R4P0P1g00ZLg00<iR5#2R6#0R7#:R8%05#0#2#1g00=NR533R9P9%07#1=385C7%26#1C6,52R634R5P3P3%93P0g00>HP1g00?9C@,?2P4P6E;R6g00?RR4g00@2R2'<1=56=442d3>o"). Qed.

Definition W_64e58 : bv 32 := 0x00f77713.
Lemma D_64e58 : decode_any W_64e58 = Some (OpImm ALU_AND 14 14 15, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00@Rj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00[8#9R4P0P1g00\^g00<iR5#0R6#1#5%15R5#1R7#0#2g00=NR833R9P9%05#0#5%17#2;38C8%06#2C7,62R634R8P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=86=442d3>o"). Qed.

Definition W_64e5c : bv 32 := 0x00070e63.
Lemma D_64e5c : decode_any W_64e5c = Some (Branch BC_EQ 14 0 28, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00]J#9R4P0P1g00<7g00<iR5#0R6#1#5R7%15R5#1#0R8#3g00=NR932g00=j=279%05#1#5%08#3;29C8%06#3C7,62R634R9P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=96=442d3>o"). Qed.

Definition W_64e60 : bv 32 := 0x02d60863.
Lemma D_64e60 : decode_any W_64e60 = Some (Branch BC_EQ 12 13 48, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj13Tg002mj15Tg003Kj11Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00_0#9R4P0P1g00<7g00<iR5#0R6#3#5R7%35#0R5#0R8#1g00=NR932%35R5#1=279%55%08#0#1;29C8%06#1C7,62R634R9P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=96=442d3>o"). Qed.

Definition W_64e64 : bv 32 := 0x00c50633.
Lemma D_64e64 : decode_any W_64e64 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj14Tg002mj1:Tg003Kj11Tg003ij32Tg00CPj47Tg0058j46Tg005Xj25Tg006:j33j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00`V#8R4P0P1g00Bdg00<iR5#0R6#4R7#:R8%45#0#0#1g00=NR532R9%07#1=285P9C7%06#1C6,52R633R9P3P3%93P0g00>HP1g00?9C@,?2P4P6E;R6g00?RR4g00@2R2'<1=96=342d3>o"). Qed.

Definition W_64e68 : bv 32 := 0x00058023.
Lemma D_64e68 : decode_any W_64e68 = Some (Store SZ1 11 0 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00N2j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00b<#9R4P0P1g00H4g00<iR5#0R6#2R7#5R8%27#3g00=NR731g00=jR9=187%25#0#0#5?197C8%06#3C7,62R634R9P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=96=442d3>o"). Qed.

Definition W_64e6c : bv 32 := 0x00158593.
Lemma D_64e6c : decode_any W_64e6c = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00@Rj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00cb#9R4P0P1g00Bdg00<iR5#0R6#1R7#5%17#2g00=NR733R8P8%15#0#0#5%25;37C8%06#2C7,62R634R7P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=76=442d3>o"). Qed.

Definition W_64e70 : bv 32 := 0xfec59ce3.
Lemma D_64e70 : decode_any W_64e70 = Some (Branch BC_NE 11 12 8184, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00eH#9R4P0P1g00Qjg00<iR5#1R6#0R7#5R8%07#2g00=NR733%05R5#1R9#1#2=387%09#5%05#0#0#0#0#0#0#0#1#1#1#2;37C8%16#2C7,62R634R7P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=76=442d3>o"). Qed.

Definition W_64e74 : bv 32 := 0x01c0006f.
Lemma D_64e74 : decode_any W_64e74 = Some (Jal 0 28, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003ij33Tg003Kj12Tg00fnj28Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00gZ#9R4P0P1g00<iR5#0R6#1R7#5g00=jg00=NR833%07#1#5%15#1#0#0#2;38'8%06#2C7,62R634R8P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=86=442d3>o"). Qed.

Definition W_64e78 : bv 32 := 0x00d60c63.
Lemma D_64e78 : decode_any W_64e78 = Some (Branch BC_EQ 12 13 24, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj13Tg002mj15Tg003Kj11Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00i@#9R4P0P1g00<7g00<iR5#0R6#3#5R7%35#0R5#0R8#1g00=NR932%35R5#1=279%55%08#1;29C8%06#1C7,62R634R9P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=96=442d3>o"). Qed.

Definition W_64e7c : bv 32 := 0x00c50633.
Lemma D_64e7c : decode_any W_64e7c = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj14Tg002mj1:Tg003Kj11Tg003ij32Tg00CPj47Tg0058j46Tg005Xj25Tg006:j33j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00jf#8R4P0P1g00Bdg00<iR5#0R6#4R7#:R8%45#0#0#1g00=NR532R9%07#1=285P9C7%06#1C6,52R633R9P3P3%93P0g00>HP1g00?9C@,?2P4P6E;R6g00?RR4g00@2R2'<1=96=342d3>o"). Qed.

Definition W_64e80 : bv 32 := 0x0005b023.
Lemma D_64e80 : decode_any W_64e80 = Some (Store SZ8 11 0 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00N2j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00lL#9R4P0P1g00n2g00<iR5#0R6#2R7#5R8%27#3g00=NR731g00=jR9=187%25#0#0#5?197C8%06#3C7,62R634R9P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=96=442d3>o"). Qed.

Definition W_64e84 : bv 32 := 0x0005b423.
Lemma D_64e84 : decode_any W_64e84 = Some (Store SZ8 11 0 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00N2j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00n^#9R4P0P1g00n2g00<iR5#0R6#2R7#5R8%27#3g00=NR731g00=j=187%25#0#0#5%06R6#0#3;17C8%36C7,62R634R7P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=76=442d3>o"). Qed.

Definition W_64e88 : bv 32 := 0x01058593.
Lemma D_64e88 : decode_any W_64e88 = Some (OpImm ALU_ADD 11 11 16, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00@Rj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g010D#9R4P0P1g00Bdg00<iR5#0R6#1R7#5%17#2g00=NR733R8P8%15#0#0#5%06R6#0#0#2;37C8%26C7,62R634R7P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=76=442d3>o"). Qed.

Definition W_64e8c : bv 32 := 0xfec5eae3.
Lemma D_64e8c : decode_any W_64e8c = Some (Branch BC_LTU 11 12 8180, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g011j#9R4P0P1g013Pg00<iR5#1R6#0R7#5R8%07#2g00=NR733%05R5#1R9#1#2=387%09#5%05#0#0#0#0#0#0#1#0#1#1#2;37C8%16#2C7,62R634R7P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=76=442d3>o"). Qed.

Definition W_64e90 : bv 32 := 0x00008067.
Lemma D_64e90 : decode_any W_64e90 = Some (Jalr 0 1 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums2_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003ij31Tg003Kj12Tg014Bj38Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g014n#9R4P0P1g00<iR5#0R6#5#3R7g00=jR8g00=NR931%25=179%55#0#0#3?18938%06#2C7,62R634R9P3P3%:3P0g00>HP1g00?9C@,?2P4P6E<R6g00?RR4g00@2R2';1=96=442d3>o"). Qed.

Definition W_52508 : bv 32 := 0x00200613.

Definition W_5250c : bv 32 := 0x14c5ea63.

Definition W_52510 : bv 32 := 0x00100613.

Definition W_52514 : bv 32 := 0x00100693.

Definition W_52518 : bv 32 := 0x00c0006f.

Definition W_5251c : bv 32 := 0x00160613.

Definition W_52520 : bv 32 := 0x12b60c63.

Definition W_52524 : bv 32 := 0x00461713.

Definition W_52528 : bv 32 := 0x00e50733.

Definition W_5252c : bv 32 := 0x00072703.

Definition W_52530 : bv 32 := 0x00060893.

Definition W_52534 : bv 32 := 0xfff88793.

Definition W_52538 : bv 32 := 0x0017d813.

Definition W_5253c : bv 32 := 0x00481293.

Definition W_52540 : bv 32 := 0x005502b3.

Definition W_52544 : bv 32 := 0x0002a303.

Definition W_52548 : bv 32 := 0xfce37ae3.

Definition W_5254c : bv 32 := 0x0002b303.

Definition W_52550 : bv 32 := 0x00489893.

Definition W_52554 : bv 32 := 0x011508b3.

Definition W_52558 : bv 32 := 0x0048a383.

Definition W_5255c : bv 32 := 0x0068b023.

Definition W_52560 : bv 32 := 0x0082b303.

Definition W_52564 : bv 32 := 0x0088be03.

Definition W_52568 : bv 32 := 0x0068b423.

Definition W_5256c : bv 32 := 0x00e2a023.

Definition W_52570 : bv 32 := 0x0072a223.

Definition W_52574 : bv 32 := 0x01c2b423.

Definition W_52578 : bv 32 := 0x00080893.

Definition W_5257c : bv 32 := 0xfaf6ece3.

Definition W_52580 : bv 32 := 0xf9dff06f.

Definition W_52584 : bv 32 := 0x00000613.

Definition W_52588 : bv 32 := 0x00459693.

Definition W_5258c : bv 32 := 0x00d506b3.

Definition W_52590 : bv 32 := 0x0006b703.

Definition W_52594 : bv 32 := 0x0086b783.

Definition W_52598 : bv 32 := 0x00053803.

Definition W_5259c : bv 32 := 0x00853883.

Definition W_525a0 : bv 32 := 0x00e53023.

Definition W_525a4 : bv 32 := 0x00f53423.

Definition W_525a8 : bv 32 := 0x0106b023.

Definition W_525ac : bv 32 := 0x0116b423.

Definition W_525b0 : bv 32 := 0x00000693.

Definition W_525b4 : bv 32 := 0x00161793.

Definition W_525b8 : bv 32 := 0x00178813.

Definition W_525bc : bv 32 := 0x00461713.

Definition W_525c0 : bv 32 := 0x00b86a63.

Definition W_525c4 : bv 32 := 0x00278793.

Definition W_525c8 : bv 32 := 0x02b7ea63.

Definition W_525cc : bv 32 := 0x04c69c63.

Definition W_525d0 : bv 32 := 0x0880006f.

Definition W_525d4 : bv 32 := 0x00e506b3.

Definition W_525d8 : bv 32 := 0x00481893.

Definition W_525dc : bv 32 := 0x011508b3.

Definition W_525e0 : bv 32 := 0x0006a683.

Definition W_525e4 : bv 32 := 0x0008a883.

Definition W_525e8 : bv 32 := 0x0116e463.

Definition W_525ec : bv 32 := 0x00060813.

Definition W_525f0 : bv 32 := 0x00080693.

Definition W_525f4 : bv 32 := 0x00278793.

Definition W_525f8 : bv 32 := 0xfcb7fae3.

Definition W_525fc : bv 32 := 0x00469813.

Definition W_52600 : bv 32 := 0x00479893.

Definition W_52604 : bv 32 := 0x01050833.

Definition W_52608 : bv 32 := 0x011508b3.

Definition W_5260c : bv 32 := 0x00082803.

Definition W_52610 : bv 32 := 0x0008a883.

Definition W_52614 : bv 32 := 0x01186463.

Definition W_52618 : bv 32 := 0x00068793.

Definition W_5261c : bv 32 := 0x00078693.

Definition W_52620 : bv 32 := 0x02c78c63.

Definition W_52624 : bv 32 := 0x00469613.

Definition W_52628 : bv 32 := 0x00c50633.

Definition W_5262c : bv 32 := 0x00063783.

Definition W_52630 : bv 32 := 0x00e50733.

Definition W_52634 : bv 32 := 0x00073803.

Definition W_52638 : bv 32 := 0x00873883.

Definition W_5263c : bv 32 := 0x00f73023.

Definition W_52640 : bv 32 := 0x00863783.

Definition W_52644 : bv 32 := 0x00f73423.

Definition W_52648 : bv 32 := 0x01063023.

Definition W_5264c : bv 32 := 0x01163423.

Definition W_52650 : bv 32 := 0x00068613.

Definition W_52654 : bv 32 := 0xf6b6e0e3.

Definition W_52658 : bv 32 := 0xfff58593.

Definition W_5265c : bv 32 := 0xf20594e3.

Definition W_52660 : bv 32 := 0x00008067.

