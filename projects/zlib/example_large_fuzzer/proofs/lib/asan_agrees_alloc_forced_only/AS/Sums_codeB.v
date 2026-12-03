(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Sums_codeB () := "I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums1Z02K45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics5Riscv5Instr5instr05K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C35stdpp9decidable;prod_eq_decC35stdpp6option=option_eq_decC35stdpp4base:decide_relK47Corelib4Init5Logic2eq01C35stdpp9decidable;bool_decideC35stdpp9decidableEbool_decide_eq_true_1I4ELinuxProcessSemantics5Riscv5Instr5instr00I47Corelib7Numbers7BinNums1Z00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_6497cK4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K47Corelib7Numbers7BinNums8positive03K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics5Riscv5Instr<instr_eq_decC45stdpp7numbers1Z6eq_decI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K4ELinuxProcessSemantics5Riscv5Instr5instr0:c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64980K4ELinuxProcessSemantics5Riscv5Instr5aluop01K4ELinuxProcessSemantics5Riscv5Instr5instr08c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64984K4ELinuxProcessSemantics5Riscv5Instr5instr06c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64988K4ELinuxProcessSemantics5Riscv5Instr5msize01K47Corelib4Init9Datatypes4bool02K4ELinuxProcessSemantics5Riscv5Instr5instr07c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_6498cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64990c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64994c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64998K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K4ELinuxProcessSemantics5Riscv5Instr5instr04c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_6499cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_649f8K4ELinuxProcessSemantics5Riscv5Instr5aluop09c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_649fcK4ELinuxProcessSemantics5Riscv5Instr5aluop0:c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a04c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a08c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a0cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a10c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a14c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a18K4ELinuxProcessSemantics5Riscv5Instr5instr03c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a1cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a20c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a24K4ELinuxProcessSemantics5Riscv5Instr5instr09c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a28K4ELinuxProcessSemantics5Riscv5Instr5aluop03c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a2cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a30c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a34c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a38c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a3cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a40c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a44K4ELinuxProcessSemantics5Riscv5Instr5msize04c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a48c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a4cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a50K4ELinuxProcessSemantics5Riscv5Instr;branch_cond05c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64a54c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f28c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f2cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f30c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f34c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f38c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f3cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f40K4ELinuxProcessSemantics5Riscv5Instr;branch_cond06c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f44c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f48c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f4cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f50c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f54c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f58c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f5cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f60c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f64c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f68c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f6cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f70c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f74c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f78c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f7cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f80c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f84c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f88c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f8cc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f90c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f94c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f98c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64f9cK4ELinuxProcessSemantics5Riscv5Instr5aluop02c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64fa0c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64fa4c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64fa8c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64facc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64fb0c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64fb4K4ELinuxProcessSemantics5Riscv5Instr5aluop05c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64fb8c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64fbcc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:Sums_codeB7W_64fc0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Definition W_6497c : bv 32 := 0x02060063.
Lemma D_6497c : decode_any W_6497c = Some (Branch BC_EQ 12 0 32, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00:Q#9R4P0P1g00<6g00<hR5#0R6#2#5R7%25#0R5#0#3g00=MR831g00=i=178%25#5%06R6#0#0#0#3;18C8%36C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64980 : bv 32 := 0x00c50633.
Lemma D_64980 : decode_any W_64980 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj14Tg002mj1:Tg003Kj11Tg003ij32Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j33j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00A=#8R4P0P1g00Bbg00<hR5#0R6#4R7#:R8%45#0#0#1g00=MR532R9%07#1=285P9C7%06#1C6,52R633R9P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=96=342d3>o"). Qed.

Definition W_64984 : bv 32 := 0x00050693.
Lemma D_64984 : decode_any W_64984 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00D:#9R4P0P1g00Bbg00<hR5#0R6#2R7#5R8%25#0R5#2#3g00=MR931%07#3=189%05#5g00=i;19C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64988 : bv 32 := 0x0005c703.
Lemma D_64988 : decode_any W_64988 = Some (Load SZ1 false 14 11 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;5p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00E_j58Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00FK#9R4P0P1g00H0g00H\g00<hR5#0R6#1R7#5R8%15R5#1#0#3g00=MR932%17#3=289%05#0#5g00=i;29D8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_6498c : bv 32 := 0x00e68023.
Lemma D_6498c : decode_any W_6498c = Some (Store SZ1 13 14 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00I<j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00Ih#9R4P0P1g00H0g00<hR5#0R6#1#5R7%15R5#0R8#1#3g00=MR932%15#0#3=279%08#5g00=i;29C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64990 : bv 32 := 0x00168693.
Lemma D_64990 : decode_any W_64990 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00KM#9R4P0P1g00Bbg00<hR5#0R6#1#5%15#0R7#1#2g00=MR833R9P9%07#5%25;38C8%06#2C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64994 : bv 32 := 0x00158593.
Lemma D_64994 : decode_any W_64994 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00M2#9R4P0P1g00Bbg00<hR5#0R6#1R7#5%17#2g00=MR733R8P8%15#0#0#5%25;37C8%06#2C7,62R634R7P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=76=442d3>o"). Qed.

Definition W_64998 : bv 32 := 0xfec698e3.
Lemma D_64998 : decode_any W_64998 = Some (Branch BC_NE 13 12 8176, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00NW#9R4P0P1g00P<g00<hR5#1R6#0#5R7%05R5#1R8#0R9#2g00=MR:33%18#2=37:%59%05#0#0#0#0#0#0#1#1#1#1#2;3:C8%16#2C7,62R634R:P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=:6=442d3>o"). Qed.

Definition W_6499c : bv 32 := 0x00008067.
Lemma D_6499c : decode_any W_6499c = Some (Jalr 0 1 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003ij31Tg003Kj12Tg00Pnj38Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00QZ#9R4P0P1g00<hR5#0R6#5#3R7g00=iR8g00=MR931%25=179%55#0#0#3?18938%06#2C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_649f8 : bv 32 := 0x00a666b3.
Lemma D_649f8 : decode_any W_649f8 = Some (Op ALU_OR 13 12 10, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj13Tg002mj1:Tg003Kj11Tg003ij32Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00S?#8R4P0P1g00Tdg00<hR5#0R6#3R7#:R8%35#0R5#3#1g00=MR932%05#1=289%07#1=289C7%06#1C6,52R634R9P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=96=442d3>o"). Qed.

Definition W_649fc : bv 32 := 0x00f6f693.
Lemma D_649fc : decode_any W_649fc = Some (OpImm ALU_AND 13 13 15, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00UP#9R4P0P1g00W5g00<hR5#1R6#0#5%05R5#1R7#0#2g00=MR833R9P9%17#5%05#0#2;38C8%16#2C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64a00 : bv 32 := 0x02068063.
Lemma D_64a00 : decode_any W_64a00 = Some (Branch BC_EQ 13 0 32, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00Wa#9R4P0P1g00<6g00<hR5#0R6#2#5R7%25#0#2R5#3g00=MR831g00=i=178%55%06R6#0#0#0#3;18C8%36C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64a04 : bv 32 := 0x04060863.
Lemma D_64a04 : decode_any W_64a04 = Some (Branch BC_EQ 12 0 80, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00YF#9R4P0P1g00<6g00<hR5#0R6#2R7#5R8%25#0R5#0#3g00=MR931g00=i=189%25#5%07#0#0#0#3;19C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64a08 : bv 32 := 0x00c50633.
Lemma D_64a08 : decode_any W_64a08 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj14Tg002mj1:Tg003Kj11Tg003ij32Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j33j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00Zk#8R4P0P1g00Bbg00<hR5#0R6#4R7#:R8%45#0#0#1g00=MR532R9%07#1=285P9C7%06#1C6,52R633R9P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=96=342d3>o"). Qed.

Definition W_64a0c : bv 32 := 0x00050693.
Lemma D_64a0c : decode_any W_64a0c = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00\P#9R4P0P1g00Bbg00<hR5#0R6#2R7#5R8%25#0R5#2#3g00=MR931%07#3=189%05#5g00=i;19C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64a10 : bv 32 := 0x00b68023.
Lemma D_64a10 : decode_any W_64a10 = Some (Store SZ1 13 11 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00I<j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00^5#9R4P0P1g00H0g00<hR5#0R6#1R7#5R8%15#0R5#1#3g00=MR932%17#3=289%05#5g00=i;29C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64a14 : bv 32 := 0x00168693.
Lemma D_64a14 : decode_any W_64a14 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00_Z#9R4P0P1g00Bbg00<hR5#0R6#1#5%15#0R7#1#2g00=MR833R9P9%07#5%25;38C8%06#2C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64a18 : bv 32 := 0xfec69ce3.
Lemma D_64a18 : decode_any W_64a18 = Some (Branch BC_NE 13 12 8184, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00a?#9R4P0P1g00P<g00<hR5#1R6#0#5R7%05R5#1R8#0R9#2g00=MR:33%18#2=37:%59%05#0#0#0#0#0#0#0#1#1#1#2;3:C8%16#2C7,62R634R:P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=:6=442d3>o"). Qed.

Definition W_64a1c : bv 32 := 0x0380006f.
Lemma D_64a1c : decode_any W_64a1c = Some (Jal 0 56, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003ij33Tg003Kj12Tg00bdj28Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00cP#9R4P0P1g00<hR5#0R6#1R7#5g00=ig00=MR833%07#1#5%15#1#0#0#0#2;38'8%06#2C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64a20 : bv 32 := 0x02060a63.
Lemma D_64a20 : decode_any W_64a20 = Some (Branch BC_EQ 12 0 52, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00e5#9R4P0P1g00<6g00<hR5#0R6#2#5R7%25#0R5#0#3g00=MR831g00=i=178%25R5#5%05#0#3;18C8%06#3C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64a24 : bv 32 := 0x00c50633.
Lemma D_64a24 : decode_any W_64a24 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj14Tg002mj1:Tg003Kj11Tg003ij32Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j33j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00fZ#8R4P0P1g00Bbg00<hR5#0R6#4R7#:R8%45#0#0#1g00=MR532R9%07#1=285P9C7%06#1C6,52R633R9P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=96=342d3>o"). Qed.

Definition W_64a28 : bv 32 := 0x00859693.
Lemma D_64a28 : decode_any W_64a28 = Some (ShiftImm ALU_SLL 13 11 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg00h?j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00hk#9R4P0P1g00jPg00<hR5#1R6#0R7#5R8%05#1R5#0#2g00=MR933%07#2=389%55%16R6#1#2;39C8%26C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64a2c : bv 32 := 0x00b6e5b3.
Lemma D_64a2c : decode_any W_64a2c = Some (Op ALU_OR 11 13 11, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00k<#8R4P0P1g00Tdg00<hR5#2R6#0R7#:R8%07#1g00=MR733R9%05#2#0#1=387P9C7%26#1C6,52R634R9P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=96=442d3>o"). Qed.

Definition W_64a30 : bv 32 := 0x01059693.
Lemma D_64a30 : decode_any W_64a30 = Some (ShiftImm ALU_SLL 13 11 16, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00h?j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00la#9R4P0P1g00jPg00<hR5#0R6#1R7#5R8%15#0R5#1#2g00=MR933%17#2=389%55%06R6#0#0#2;39C8%26C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64a34 : bv 32 := 0x00b6e5b3.
Lemma D_64a34 : decode_any W_64a34 = Some (Op ALU_OR 11 13 11, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00nF#8R4P0P1g00Tdg00<hR5#2R6#0R7#:R8%07#1g00=MR733R9%05#2#0#1=387P9C7%26#1C6,52R634R9P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=96=442d3>o"). Qed.

Definition W_64a38 : bv 32 := 0x02059693.
Lemma D_64a38 : decode_any W_64a38 = Some (ShiftImm ALU_SLL 13 11 32, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00h?j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00ok#9R4P0P1g00jPg00<hR5#0R6#1R7#5R8%15#0R5#1#2g00=MR933%17#2=389%55%06R6#0#0#0#2;39C8%26C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64a3c : bv 32 := 0x00b6e5b3.
Lemma D_64a3c : decode_any W_64a3c = Some (Op ALU_OR 11 13 11, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g011P#8R4P0P1g00Tdg00<hR5#2R6#0R7#:R8%07#1g00=MR733R9%05#2#0#1=387P9C7%26#1C6,52R634R9P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=96=442d3>o"). Qed.

Definition W_64a40 : bv 32 := 0x00050693.
Lemma D_64a40 : decode_any W_64a40 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g0135#9R4P0P1g00Bbg00<hR5#0R6#2R7#5R8%25#0R5#2#3g00=MR931%07#3=189%05#5g00=i;19C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64a44 : bv 32 := 0x00b6b023.
Lemma D_64a44 : decode_any W_64a44 = Some (Store SZ8 13 11 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00I<j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g014Z#9R4P0P1g016?g00<hR5#0R6#1R7#5R8%15#0R5#1#3g00=MR932%17#3=289%05#5g00=i;29C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64a48 : bv 32 := 0x00b6b423.
Lemma D_64a48 : decode_any W_64a48 = Some (Store SZ8 13 11 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00I<j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g016k#9R4P0P1g016?g00<hR5#0R6#1R7#5R8%15#0R5#1#2g00=MR933%17#2=389%05#5%06R6#0#2;39C8%26C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64a4c : bv 32 := 0x01068693.
Lemma D_64a4c : decode_any W_64a4c = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g018P#9R4P0P1g00Bbg00<hR5#0R6#1#5%15#0R5#1#2g00=MR733R8P8%05#5%06R6#0#0#2;37C8%26C7,62R634R7P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=76=442d3>o"). Qed.

Definition W_64a50 : bv 32 := 0xfec6eae3.
Lemma D_64a50 : decode_any W_64a50 = Some (Branch BC_LTU 13 12 8180, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01:5#9R4P0P1g01;Zg00<hR5#1R6#0#5R7%05R5#1R8#0R9#2g00=MR:33%18#2=37:%59%05#0#0#0#0#0#0#1#0#1#1#2;3:C8%16#2C7,62R634R:P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=:6=442d3>o"). Qed.

Definition W_64a54 : bv 32 := 0x00008067.
Lemma D_64a54 : decode_any W_64a54 = Some (Jalr 0 1 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003ij31Tg003Kj12Tg00Pnj38Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01<L#9R4P0P1g00<hR5#0R6#5#3R7g00=iR8g00=MR931%25=179%55#0#0#3?18938%06#2C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f28 : bv 32 := 0xff010113.
Lemma D_64f28 : decode_any W_64f28 = Some (OpImm ALU_ADD 2 2 4080, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01>1#9R4P0P1g00Bbg00<hR5#1R6#0#5%26g00=MR733R8P8%05R5#1#1#5%05#0#0#0#0#0#1#1#1#1#2;37C8%16#2C7,62R634R7P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=76=442d3>o"). Qed.

Definition W_64f2c : bv 32 := 0x00113423.
Lemma D_64f2c : decode_any W_64f2c = Some (Store SZ8 2 1 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003Kj11Tg003ij32Tg00I<j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01?V#9R4P0P1g016?g00<hR5#0R6#5#3R7%16g00=MR832%15=278%55#0#0#3%06R6#0#1;28C8%16C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64f30 : bv 32 := 0x00058693.
Lemma D_64f30 : decode_any W_64f30 = Some (OpImm ALU_ADD 13 11 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01A;#9R4P0P1g00Bbg00<hR5#0R6#1R7#5R8%15#0R5#1#3g00=MR932%17#3=289%05#5g00=i;29C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f34 : bv 32 := 0x00100713.
Lemma D_64f34 : decode_any W_64f34 = Some (OpImm ALU_ADD 14 0 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01B`#9R4P0P1g00Bbg00<hR5#0R6#2#5R7%25R8#2#0#3g00=MR931g00=i=179%08#0#5%35;19C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f38 : bv 32 := 0x02871713.
Lemma D_64f38 : decode_any W_64f38 = Some (ShiftImm ALU_SLL 14 14 40, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00h?j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01DE#9R4P0P1g00jPg00<hR5#0R6#1R7#5%15R5#1#0#2g00=MR833R9P9%05#5%07#0#0#2;38C8%06#2C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64f3c : bv 32 := 0x00170593.
Lemma D_64f3c : decode_any W_64f3c = Some (OpImm ALU_ADD 11 14 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01Ej#9R4P0P1g00Bbg00<hR5#0R6#1R7#5R8%17#2g00=MR733%15R9#1#0#2=387%09#0#5%25;37C8%06#2C7,62R634R7P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=76=442d3>o"). Qed.

Definition W_64f40 : bv 32 := 0x08b6f263.
Lemma D_64f40 : decode_any W_64f40 = Some (Branch BC_GEU 13 11 132, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01GO#9R4P0P1g01I4g00<hR5#0R6#1R7#5R8%15#0#1R5#2g00=MR933%17#2=389%55%06R6#0#0#1#0#0#2;39C8%26C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f44 : bv 32 := 0x00000593.
Lemma D_64f44 : decode_any W_64f44 = Some (OpImm ALU_ADD 11 0 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01If#9R4P0P1g00Bbg00<hR5#0R6#2R7#5R8%27#3g00=MR731g00=iR9=187%25#0#0#5?197C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f48 : bv 32 := 0x00d50733.
Lemma D_64f48 : decode_any W_64f48 = Some (Op ALU_ADD 14 10 13, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj12Tg002mj1:Tg003Kj11Tg003ij33Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01KK#8R4P0P1g00Bbg00<hR5#0R6#2R7#:R8%25R5#2#0#1g00=MR933%07#1=389%05#2#1=389C7%06#1C6,52R634R9P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=96=442d3>o"). Qed.

Definition W_64f4c : bv 32 := 0x00750793.
Lemma D_64f4c : decode_any W_64f4c = Some (OpImm ALU_ADD 15 10 7, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01M0#9R4P0P1g00Bbg00<hR5#0R6#1R7#5R8%15R5#1R9#1#2g00=MR:33%07#2=38:%05#0#5%29;3:C8%06#2C7,62R634R:P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=:6=442d3>o"). Qed.

Definition W_64f50 : bv 32 := 0xff87f793.
Lemma D_64f50 : decode_any W_64f50 = Some (OpImm ALU_AND 15 15 4088, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01NU#9R4P0P1g00W5g00<hR5#1R6#0#5%05R5#0#0R7#2g00=MR833R9P9%15#1#5%07#0#0#0#0#1#1#1#2;38C8%16#2C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64f54 : bv 32 := 0xff877613.
Lemma D_64f54 : decode_any W_64f54 = Some (OpImm ALU_AND 12 14 4088, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01P:#9R4P0P1g00W5g00<hR5#1R6#0#5R7%05R5#1#1R8#2g00=MR933%05R5#1#2=379%58%05#0#0#0#0#0#1#1#1#2;39C8%16#2C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f58 : bv 32 := 0x02f57463.
Lemma D_64f58 : decode_any W_64f58 = Some (Branch BC_GEU 10 15 40, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01Q_#9R4P0P1g01I4g00<hR5#0R6#1R7#5R8%07R7#2g00=MR933%15R5#1#1#2=389%05#1#5%07#0#2;39C8%06#2C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f5c : bv 32 := 0x02068263.
Lemma D_64f5c : decode_any W_64f5c = Some (Branch BC_EQ 13 0 36, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01SD#9R4P0P1g00<6g00<hR5#0R6#1#5R7%15#0#1R5#3g00=MR832g00=i=278%55%06R6#1#0#0#3;28C8%36C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64f60 : bv 32 := 0x00000593.
Lemma D_64f60 : decode_any W_64f60 = Some (OpImm ALU_ADD 11 0 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01Ti#9R4P0P1g00Bbg00<hR5#0R6#2R7#5R8%27#3g00=MR731g00=iR9=187%25#0#0#5?197C8%06#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f64 : bv 32 := 0x00150693.
Lemma D_64f64 : decode_any W_64f64 = Some (OpImm ALU_ADD 13 10 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj13Tg002mj15Tg003Kj11Tg003ij32Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01VN#9R4P0P1g00Bbg00<hR5#0R6#3R7#5R8%35#0R9#3#1g00=MR:32%07#1=28:%09#5%15;2:C8%06#1C7,62R634R:P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=:6=442d3>o"). Qed.

Definition W_64f68 : bv 32 := 0x00068813.
Lemma D_64f68 : decode_any W_64f68 = Some (OpImm ALU_ADD 16 13 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01X3#9R4P0P1g00Bbg00<hR5#0R6#2#5R7%06R6#0#0#3g00=MR831%25#0R5#2#3=178%05#5g00=i;18C8%36C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64f6c : bv 32 := 0xfff6c683.
Lemma D_64f6c : decode_any W_64f6c = Some (Load SZ1 false 13 13 4095, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;5p;4p;6g0000j2CTg000Pj1BTg0012j1:Tg001cj12Tg002Hj10Tg002mj16Tg003Kj13Tg003ij34Tg00E_j59Tg0058j47Tg005Xj28Tg006:j35j1ATg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2=Tg008Aj2>Tg008_j3;Tf0#0#0p=1g009GR0g00:3R1'CR2#BR3g01YX#:R4P0P1g00H0g00H\g00<hR5#2R6#0#6%05R5#2R7#0#3g00=MR834R9P9%27#6%15#1#1#1#1#3;48D9%26#3C7,82R635R8P3P3%A3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2'=1>86=542d3;o"). Qed.

Definition W_64f70 : bv 32 := 0x00d5e5b3.
Lemma D_64f70 : decode_any W_64f70 = Some (Op ALU_OR 11 11 13, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01[=#8R4P0P1g00Tdg00<hR5#2R6#0R7#:R8%07#1g00=MR733R9P9%05#2#0#1=387C7%26#1C6,52R634R7P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=76=442d3>o"). Qed.

Definition W_64f74 : bv 32 := 0x00f87663.
Lemma D_64f74 : decode_any W_64f74 = Some (Branch BC_GEU 16 15 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01\b#9R4P0P1g01I4g00<hR5#0R6#1#5R7%06R6#0#0#2g00=MR833%15R5#1#1#2=378%05R5#1#5%05#2;38C8%26C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64f78 : bv 32 := 0x00180693.
Lemma D_64f78 : decode_any W_64f78 = Some (OpImm ALU_ADD 13 16 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj13Tg002mj15Tg003Kj11Tg003ij32Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01^G#9R4P0P1g00Bbg00<hR5#0R6#3#5R7%35#0R8#3#1g00=MR932%06R6#0#0#1=279%08#5%15;29C8%16C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f7c : bv 32 := 0xfee866e3.
Lemma D_64f7c : decode_any W_64f7c = Some (Branch BC_LTU 16 14 8172, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01_l#9R4P0P1g01;Zg00<hR5#1R6#0#5R7%16R6#1#1#2g00=MR833%05R5#0R9#1#2=378%15#0#5%09#0#0#0#0#1#0#0#1#1#2;38C8%26C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64f80 : bv 32 := 0x00c7fa63.
Lemma D_64f80 : decode_any W_64f80 = Some (Branch BC_GEU 15 12 20, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01aQ#9R4P0P1g01I4g00<hR5#0R6#1R7#5R8%15R5#1#1#2g00=MR933%05R5#0#2=389%15#5%07#0#2;39C8%06#2C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f84 : bv 32 := 0x0007b683.
Lemma D_64f84 : decode_any W_64f84 = Some (Load SZ8 true 13 15 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;5p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj13Tg003ij32Tg00E_j58Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01c6#9R4P0P1g016?g00@1R5g00<hR6#1R7#0#5R8%06R6#1R9#0#3g00=MR:32%06#0#3=28:%19#5g00=i;2:D8%17#3C7,62R734R:P3P3%:3P0g00>GP1g00?8C@,?2P4P7E<R7g00?QR4/;51=:7=445d3>o"). Qed.

Definition W_64f88 : bv 32 := 0x00878793.
Lemma D_64f88 : decode_any W_64f88 = Some (OpImm ALU_ADD 15 15 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01d[#9R4P0P1g00Bbg00<hR5#0R6#1#5%15R5#1#1#2g00=MR733R8P8%05#0#5%06R6#0#2;37C8%26C7,62R634R7P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=76=442d3>o"). Qed.

Definition W_64f8c : bv 32 := 0x00b6e5b3.
Lemma D_64f8c : decode_any W_64f8c = Some (Op ALU_OR 11 13 11, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01f@#8R4P0P1g00Tdg00<hR5#2R6#0R7#:R8%07#1g00=MR733R9%05#2#0#1=387P9C7%26#1C6,52R634R9P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=96=442d3>o"). Qed.

Definition W_64f90 : bv 32 := 0xfec7eae3.
Lemma D_64f90 : decode_any W_64f90 = Some (Branch BC_LTU 15 12 8180, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01ge#9R4P0P1g01;Zg00<hR5#1R6#0#5R7%05R5#0#0R8#2g00=MR933%15R5#1#2=379%05#5%08#0#0#0#0#1#0#1#1#2;39C8%16#2C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f94 : bv 32 := 0x02a66063.
Lemma D_64f94 : decode_any W_64f94 = Some (Branch BC_LTU 12 10 32, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj13Tg002mj15Tg003Kj11Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01iJ#9R4P0P1g01;Zg00<hR5#0R6#3R7#5R8%35#0R5#0#1g00=MR932%07#1=289%35#5%06R6#0#0#0#1;29C8%16C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f98 : bv 32 := 0x00e67e63.
Lemma D_64f98 : decode_any W_64f98 = Some (Branch BC_GEU 12 14 28, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01jo#9R4P0P1g01I4g00<hR5#0R6#1#5R7%15R5#0R8#0#2g00=MR933%15#0R5#2=379%18#5%05#2;39C8%06#2C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64f9c : bv 32 := 0x40c70733.
Lemma D_64f9c : decode_any W_64f9c = Some (Op ALU_SUB 14 14 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj12Tg002mj1:Tg003Kj11Tg003ij33Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01lT#8R4P0P1g01n9g00<hR5#0R6#2#:R7%25R5#2#0#1g00=MR833R9P9%05#0#1=378C7%06#1C6,52R634R8P3P3%93P0g00>GP1g00?8C@,?2P4P6E;R6g00?QR4g00@1R2'<1=86=442d3>o"). Qed.

Definition W_64fa0 : bv 32 := 0x00064503.
Lemma D_64fa0 : decode_any W_64fa0 = Some (Load SZ1 false 10 12 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;5p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003Kj12Tg003ij31Tg00E_j58Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01ne#9R4P0P1g00H0g00H\g00<hR5#0R6#5R7#3R8%07#2g00=MR731%55#0#0R5#2=187%35g00=i;17D8%06#2C7,62R634R7P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=76=442d3>o"). Qed.

Definition W_64fa4 : bv 32 := 0xfff70713.
Lemma D_64fa4 : decode_any W_64fa4 = Some (OpImm ALU_ADD 14 14 4095, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2CTg000Pj1BTg0012j1:Tg001cj11Tg002Hj10Tg002mj16Tg003Kj13Tg003ij34Tg00CNj49Tg0058j47Tg005Xj28Tg006:j35j1ATg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2=Tg008Aj2>Tg008_j3;Tf0#0#0p=2g009GR0g00:3R1'CR2#BR3g020J#:R4P0P1g00Bbg00<hR5#1R6#0#6%05R5#0R7#1#3g00=MR834R9P9%15#1#6%07#2#2#2#2#3;48C9%16#3C7,82R635R8P3P3%A3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2'=1>86=542d3;o"). Qed.

Definition W_64fa8 : bv 32 := 0x00a5e5b3.
Lemma D_64fa8 : decode_any W_64fa8 = Some (Op ALU_OR 11 11 10, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj11Tg002Hj14Tg002mj1:Tg003Kj10Tg003ij32Tg00@Qj47Tg0058j46Tg005Xj25Tg006:j33j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g021o#8R4P0P1g00Tdg00<h#1R5#4R6#:R7%46#0g00=MR832R9P9%16#0=278C7%15#0C6,52R533R8P3P3%93P0g00>GP1g00?8C@,?2P4P5E;R5g00?QR4g00@1R2'<1=85=342d3>o"). Qed.

Definition W_64fac : bv 32 := 0x00160613.
Lemma D_64fac : decode_any W_64fac = Some (OpImm ALU_ADD 12 12 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003Kj11Tg003ij32Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g023T#9R4P0P1g00Bbg00<hR5#0R6#5#3%55#0#0R7#1g00=MR832R9P9%37%15;28C8%06#1C7,62R634R8P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=86=442d3>o"). Qed.

Definition W_64fb0 : bv 32 := 0xfe0718e3.
Lemma D_64fb0 : decode_any W_64fb0 = Some (Branch BC_NE 14 0 8176, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj13Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g0259#9R4P0P1g00P<g00<hR5#1R6#0#5R7%05R5#0R8#1#3g00=MR932g00=i=279%15#0#5%08#0#0#0#0#0#1#1#1#1#3;29C8%16#3C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64fb4 : bv 32 := 0x0015b513.
Lemma D_64fb4 : decode_any W_64fb4 = Some (OpImm ALU_SLTU 10 11 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj13Tg002mj15Tg003Kj11Tg003ij32Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g026^#9R4P0P1g028Cg00<hR5#0R6#3R7#5R8%07#1g00=MR932%37#1=289%35#0#0#5%15;29C8%06#1C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.

Definition W_64fb8 : bv 32 := 0x00813083.
Lemma D_64fb8 : decode_any W_64fb8 = Some (Load SZ8 true 1 2 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;5p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003Kj11Tg003ij32Tg00E_j58Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g028o#9R4P0P1g016?g00@1R5g00<hR6#0R7#5#3R8%16g00=MR932%17=289%56#0#0#3%07R7#0#1;29D8%17C7,62R734R9P3P3%:3P0g00>GP1g00?8C@,?2P4P7E<R7g00?QR4/;51=97=445d3>o"). Qed.

Definition W_64fbc : bv 32 := 0x01010113.
Lemma D_64fbc : decode_any W_64fbc = Some (OpImm ALU_ADD 2 2 16, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003Kj11Tg003ij32Tg00CNj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g02:T#9R4P0P1g00Bbg00<hR5#0R6#5#3%16g00=MR732R8P8%55#0#0#3%06R6#0#0#1;27C8%16C7,62R634R7P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=76=442d3>o"). Qed.

Definition W_64fc0 : bv 32 := 0x00008067.
Lemma D_64fc0 : decode_any W_64fc0 = Some (Jalr 0 1 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_codeB ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003ij31Tg003Kj12Tg00Pnj38Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g02<9#9R4P0P1g00<hR5#0R6#5#3R7g00=iR8g00=MR931%25=179%55#0#0#3?18938%06#2C7,62R634R9P3P3%:3P0g00>GP1g00?8C@,?2P4P6E<R6g00?QR4g00@1R2';1=96=442d3>o"). Qed.
