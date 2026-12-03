(* This file states or restates instruction words of the task's compiled program (third-party object code: the upstream library at its pinned commit, the C library, the sanitizer runtime and the task authors' wrapper) for use in the proofs - see NOTICE. *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Sums_code () := "I47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums1Z02K45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics5Riscv5Instr5instr05K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C35stdpp9decidable;prod_eq_decC35stdpp6option=option_eq_decC35stdpp4base:decide_relK47Corelib4Init5Logic2eq01C35stdpp9decidable;bool_decideC35stdpp9decidableEbool_decide_eq_true_1I4ELinuxProcessSemantics5Riscv5Instr5instr00I47Corelib7Numbers7BinNums1Z00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64968K4ELinuxProcessSemantics5Riscv5Instr;branch_cond01K47Corelib7Numbers7BinNums8positive03K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums1Z01C4ELinuxProcessSemantics5Riscv5Instr<instr_eq_decC45stdpp7numbers1Z6eq_decI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K4ELinuxProcessSemantics5Riscv5Instr5instr0:c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_6496cK4ELinuxProcessSemantics5Riscv5Instr5aluop01K4ELinuxProcessSemantics5Riscv5Instr5instr08c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64970K4ELinuxProcessSemantics5Riscv5Instr5instr06c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64974K4ELinuxProcessSemantics5Riscv5Instr5msize01K47Corelib4Init9Datatypes4bool02K4ELinuxProcessSemantics5Riscv5Instr5instr07c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64978c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_6497cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64980c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64984K4ELinuxProcessSemantics5Riscv5Instr;branch_cond02K4ELinuxProcessSemantics5Riscv5Instr5instr04c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64988c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_649e4K4ELinuxProcessSemantics5Riscv5Instr5aluop09c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_649e8K4ELinuxProcessSemantics5Riscv5Instr5aluop0:c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_649ecc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_649f0c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_649f4c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_649f8c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_649fcc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a04K4ELinuxProcessSemantics5Riscv5Instr5instr03c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a08c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a0cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a10K4ELinuxProcessSemantics5Riscv5Instr5instr09c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a14K4ELinuxProcessSemantics5Riscv5Instr5aluop03c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a18c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a1cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a20c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a24c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a28c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a2cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a30K4ELinuxProcessSemantics5Riscv5Instr5msize04c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a34c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a38c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a3cK4ELinuxProcessSemantics5Riscv5Instr;branch_cond05c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64a40c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f14c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f18c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f1cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f20c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f24c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f28c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f2cK4ELinuxProcessSemantics5Riscv5Instr;branch_cond06c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f30c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f34c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f38c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f3cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f40c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f44c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f48c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f4cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f50c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f54c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f58c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f5cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f60c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f64c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f68c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f6cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f70c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f74c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f78c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f7cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f80c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f84c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f88K4ELinuxProcessSemantics5Riscv5Instr5aluop02c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f8cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f90c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f94c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f98c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64f9cc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64fa0K4ELinuxProcessSemantics5Riscv5Instr5aluop05c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64fa4c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64fa8c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only2AS9Sums_code7W_64fac".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Definition W_64968 : bv 32 := 0x02060063.
Lemma D_64968 : decode_any W_64968 = Some (Branch BC_EQ 12 0 32, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00:Q#9R4P0P1g00<4g00<fR5#0R6#2#5R7%25#0R5#0#3g00=KR831g00=g=178%25#5%06R6#0#0#0#3;18C8%36C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_6496c : bv 32 := 0x00c50633.
Lemma D_6496c : decode_any W_6496c = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj14Tg002mj1:Tg003Kj11Tg003ij32Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j33j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00A;#8R4P0P1g00B^g00<fR5#0R6#4R7#:R8%45#0#0#1g00=KR532R9%07#1=285P9C7%06#1C6,52R633R9P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=96=342d3>o"). Qed.

Definition W_64970 : bv 32 := 0x00050693.
Lemma D_64970 : decode_any W_64970 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00D6#9R4P0P1g00B^g00<fR5#0R6#2R7#5R8%25#0R5#2#3g00=KR931%07#3=189%05#5g00=g;19C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64974 : bv 32 := 0x0005c703.
Lemma D_64974 : decode_any W_64974 = Some (Load SZ1 false 14 11 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;5p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00EYj58Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00FE#9R4P0P1g00Ghg00HTg00<fR5#0R6#1R7#5R8%15R5#1#0#3g00=KR932%17#3=289%05#0#5g00=g;29D8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64978 : bv 32 := 0x00e68023.
Lemma D_64978 : decode_any W_64978 = Some (Store SZ1 13 14 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00I4j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00I`#9R4P0P1g00Ghg00<fR5#0R6#1#5R7%15R5#0R8#1#3g00=KR932%15#0#3=279%08#5g00=g;29C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_6497c : bv 32 := 0x00168693.
Lemma D_6497c : decode_any W_6497c = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00KC#9R4P0P1g00B^g00<fR5#0R6#1#5%15#0R7#1#2g00=KR833R9P9%07#5%25;38C8%06#2C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64980 : bv 32 := 0x00158593.
Lemma D_64980 : decode_any W_64980 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00Lf#9R4P0P1g00B^g00<fR5#0R6#1R7#5%17#2g00=KR733R8P8%15#0#0#5%25;37C8%06#2C7,62R634R7P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=76=442d3>o"). Qed.

Definition W_64984 : bv 32 := 0xfec698e3.
Lemma D_64984 : decode_any W_64984 = Some (Branch BC_NE 13 12 8176, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00NI#9R4P0P1g00Olg00<fR5#1R6#0#5R7%05R5#1R8#0R9#2g00=KR:33%18#2=37:%59%05#0#0#0#0#0#0#1#1#1#1#2;3:C8%16#2C7,62R634R:P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=:6=442d3>o"). Qed.

Definition W_64988 : bv 32 := 0x00008067.
Lemma D_64988 : decode_any W_64988 = Some (Jalr 0 1 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003ij31Tg003Kj12Tg00P^j38Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00QJ#9R4P0P1g00<fR5#0R6#5#3R7g00=gR8g00=KR931%25=179%55#0#0#3?18938%06#2C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_649e4 : bv 32 := 0x00a666b3.
Lemma D_649e4 : decode_any W_649e4 = Some (Op ALU_OR 13 12 10, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj13Tg002mj1:Tg003Kj11Tg003ij32Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00Rm#8R4P0P1g00TPg00<fR5#0R6#3R7#:R8%35#0R5#3#1g00=KR932%05#1=289%07#1=289C7%06#1C6,52R634R9P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=96=442d3>o"). Qed.

Definition W_649e8 : bv 32 := 0x00f6f693.
Lemma D_649e8 : decode_any W_649e8 = Some (OpImm ALU_AND 13 13 15, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00U<#9R4P0P1g00V_g00<fR5#1R6#0#5%05R5#1R7#0#2g00=KR833R9P9%17#5%05#0#2;38C8%16#2C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_649ec : bv 32 := 0x02068063.
Lemma D_649ec : decode_any W_649ec = Some (Branch BC_EQ 13 0 32, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00WK#9R4P0P1g00<4g00<fR5#0R6#2#5R7%25#0#2R5#3g00=KR831g00=g=178%55%06R6#0#0#0#3;18C8%36C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_649f0 : bv 32 := 0x04060863.
Lemma D_649f0 : decode_any W_649f0 = Some (Branch BC_EQ 12 0 80, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00Xn#9R4P0P1g00<4g00<fR5#0R6#2R7#5R8%25#0R5#0#3g00=KR931g00=g=189%25#5%07#0#0#0#3;19C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_649f4 : bv 32 := 0x00c50633.
Lemma D_649f4 : decode_any W_649f4 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj14Tg002mj1:Tg003Kj11Tg003ij32Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j33j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00ZQ#8R4P0P1g00B^g00<fR5#0R6#4R7#:R8%45#0#0#1g00=KR532R9%07#1=285P9C7%06#1C6,52R633R9P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=96=342d3>o"). Qed.

Definition W_649f8 : bv 32 := 0x00050693.
Lemma D_649f8 : decode_any W_649f8 = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00\4#9R4P0P1g00B^g00<fR5#0R6#2R7#5R8%25#0R5#2#3g00=KR931%07#3=189%05#5g00=g;19C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_649fc : bv 32 := 0x00b68023.
Lemma D_649fc : decode_any W_649fc = Some (Store SZ1 13 11 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00I4j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00]W#9R4P0P1g00Ghg00<fR5#0R6#1R7#5R8%15#0R5#1#3g00=KR932%17#3=289%05#5g00=g;29C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64a00 : bv 32 := 0x00168693.
Lemma D_64a00 : decode_any W_64a00 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00_:#9R4P0P1g00B^g00<fR5#0R6#1#5%15#0R7#1#2g00=KR833R9P9%07#5%25;38C8%06#2C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64a04 : bv 32 := 0xfec69ce3.
Lemma D_64a04 : decode_any W_64a04 = Some (Branch BC_NE 13 12 8184, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00`]#9R4P0P1g00Olg00<fR5#1R6#0#5R7%05R5#1R8#0R9#2g00=KR:33%18#2=37:%59%05#0#0#0#0#0#0#0#1#1#1#2;3:C8%16#2C7,62R634R:P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=:6=442d3>o"). Qed.

Definition W_64a08 : bv 32 := 0x0380006f.
Lemma D_64a08 : decode_any W_64a08 = Some (Jal 0 56, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003ij33Tg003Kj12Tg00b@j28Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00bl#9R4P0P1g00<fR5#0R6#1R7#5g00=gg00=KR833%07#1#5%15#1#0#0#0#2;38'8%06#2C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64a0c : bv 32 := 0x02060a63.
Lemma D_64a0c : decode_any W_64a0c = Some (Branch BC_EQ 12 0 52, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00dO#9R4P0P1g00<4g00<fR5#0R6#2#5R7%25#0R5#0#3g00=KR831g00=g=178%25R5#5%05#0#3;18C8%06#3C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64a10 : bv 32 := 0x00c50633.
Lemma D_64a10 : decode_any W_64a10 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj14Tg002mj1:Tg003Kj11Tg003ij32Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j33j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00f2#8R4P0P1g00B^g00<fR5#0R6#4R7#:R8%45#0#0#1g00=KR532R9%07#1=285P9C7%06#1C6,52R633R9P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=96=342d3>o"). Qed.

Definition W_64a14 : bv 32 := 0x00859693.
Lemma D_64a14 : decode_any W_64a14 = Some (ShiftImm ALU_SLL 13 11 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg00gUj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00hA#9R4P0P1g00idg00<fR5#1R6#0R7#5R8%05#1R5#0#2g00=KR933%07#2=389%55%16R6#1#2;39C8%26C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64a18 : bv 32 := 0x00b6e5b3.
Lemma D_64a18 : decode_any W_64a18 = Some (Op ALU_OR 11 13 11, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00jP#8R4P0P1g00TPg00<fR5#2R6#0R7#:R8%07#1g00=KR733R9%05#2#0#1=387P9C7%26#1C6,52R634R9P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=96=442d3>o"). Qed.

Definition W_64a1c : bv 32 := 0x01059693.
Lemma D_64a1c : decode_any W_64a1c = Some (ShiftImm ALU_SLL 13 11 16, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00gUj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00l3#9R4P0P1g00idg00<fR5#0R6#1R7#5R8%15#0R5#1#2g00=KR933%17#2=389%55%06R6#0#0#2;39C8%26C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64a20 : bv 32 := 0x00b6e5b3.
Lemma D_64a20 : decode_any W_64a20 = Some (Op ALU_OR 11 13 11, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00mV#8R4P0P1g00TPg00<fR5#2R6#0R7#:R8%07#1g00=KR733R9%05#2#0#1=387P9C7%26#1C6,52R634R9P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=96=442d3>o"). Qed.

Definition W_64a24 : bv 32 := 0x02059693.
Lemma D_64a24 : decode_any W_64a24 = Some (ShiftImm ALU_SLL 13 11 32, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00gUj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g00o9#9R4P0P1g00idg00<fR5#0R6#1R7#5R8%15#0R5#1#2g00=KR933%17#2=389%55%06R6#0#0#0#2;39C8%26C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64a28 : bv 32 := 0x00b6e5b3.
Lemma D_64a28 : decode_any W_64a28 = Some (Op ALU_OR 11 13 11, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g010\#8R4P0P1g00TPg00<fR5#2R6#0R7#:R8%07#1g00=KR733R9%05#2#0#1=387P9C7%26#1C6,52R634R9P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=96=442d3>o"). Qed.

Definition W_64a2c : bv 32 := 0x00050693.
Lemma D_64a2c : decode_any W_64a2c = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g012?#9R4P0P1g00B^g00<fR5#0R6#2R7#5R8%25#0R5#2#3g00=KR931%07#3=189%05#5g00=g;19C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64a30 : bv 32 := 0x00b6b023.
Lemma D_64a30 : decode_any W_64a30 = Some (Store SZ8 13 11 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00I4j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g013b#9R4P0P1g015Eg00<fR5#0R6#1R7#5R8%15#0R5#1#3g00=KR932%17#3=289%05#5g00=g;29C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64a34 : bv 32 := 0x00b6b423.
Lemma D_64a34 : decode_any W_64a34 = Some (Store SZ8 13 11 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00I4j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g0161#9R4P0P1g015Eg00<fR5#0R6#1R7#5R8%15#0R5#1#2g00=KR933%17#2=389%05#5%06R6#0#2;39C8%26C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64a38 : bv 32 := 0x01068693.
Lemma D_64a38 : decode_any W_64a38 = Some (OpImm ALU_ADD 13 13 16, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g017T#9R4P0P1g00B^g00<fR5#0R6#1#5%15#0R5#1#2g00=KR733R8P8%05#5%06R6#0#0#2;37C8%26C7,62R634R7P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=76=442d3>o"). Qed.

Definition W_64a3c : bv 32 := 0xfec6eae3.
Lemma D_64a3c : decode_any W_64a3c = Some (Branch BC_LTU 13 12 8180, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g0197#9R4P0P1g01:Zg00<fR5#1R6#0#5R7%05R5#1R8#0R9#2g00=KR:33%18#2=37:%59%05#0#0#0#0#0#0#1#0#1#1#2;3:C8%16#2C7,62R634R:P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=:6=442d3>o"). Qed.

Definition W_64a40 : bv 32 := 0x00008067.
Lemma D_64a40 : decode_any W_64a40 = Some (Jalr 0 1 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003ij31Tg003Kj12Tg00P^j38Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01;L#9R4P0P1g00<fR5#0R6#5#3R7g00=gR8g00=KR931%25=179%55#0#0#3?18938%06#2C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f14 : bv 32 := 0xff010113.
Lemma D_64f14 : decode_any W_64f14 = Some (OpImm ALU_ADD 2 2 4080, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01<o#9R4P0P1g00B^g00<fR5#1R6#0#5%26g00=KR733R8P8%05R5#1#1#5%05#0#0#0#0#0#1#1#1#1#2;37C8%16#2C7,62R634R7P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=76=442d3>o"). Qed.

Definition W_64f18 : bv 32 := 0x00113423.
Lemma D_64f18 : decode_any W_64f18 = Some (Store SZ8 2 1 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003Kj11Tg003ij32Tg00I4j48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01>R#9R4P0P1g015Eg00<fR5#0R6#5#3R7%16g00=KR832%15=278%55#0#0#3%06R6#0#1;28C8%16C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64f1c : bv 32 := 0x00058693.
Lemma D_64f1c : decode_any W_64f1c = Some (OpImm ALU_ADD 13 11 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01@5#9R4P0P1g00B^g00<fR5#0R6#1R7#5R8%15#0R5#1#3g00=KR932%17#3=289%05#5g00=g;29C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f20 : bv 32 := 0x00100713.
Lemma D_64f20 : decode_any W_64f20 = Some (OpImm ALU_ADD 14 0 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01AX#9R4P0P1g00B^g00<fR5#0R6#2#5R7%25R8#2#0#3g00=KR931g00=g=179%08#0#5%35;19C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f24 : bv 32 := 0x02871713.
Lemma D_64f24 : decode_any W_64f24 = Some (ShiftImm ALU_SLL 14 14 40, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00gUj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01C;#9R4P0P1g00idg00<fR5#0R6#1R7#5%15R5#1#0#2g00=KR833R9P9%05#5%07#0#0#2;38C8%06#2C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64f28 : bv 32 := 0x00170593.
Lemma D_64f28 : decode_any W_64f28 = Some (OpImm ALU_ADD 11 14 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01D^#9R4P0P1g00B^g00<fR5#0R6#1R7#5R8%17#2g00=KR733%15R9#1#0#2=387%09#0#5%25;37C8%06#2C7,62R634R7P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=76=442d3>o"). Qed.

Definition W_64f2c : bv 32 := 0x08b6f263.
Lemma D_64f2c : decode_any W_64f2c = Some (Branch BC_GEU 13 11 132, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01FA#9R4P0P1g01Gdg00<fR5#0R6#1R7#5R8%15#0#1R5#2g00=KR933%17#2=389%55%06R6#0#0#1#0#0#2;39C8%26C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f30 : bv 32 := 0x00000593.
Lemma D_64f30 : decode_any W_64f30 = Some (OpImm ALU_ADD 11 0 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01HV#9R4P0P1g00B^g00<fR5#0R6#2R7#5R8%27#3g00=KR731g00=gR9=187%25#0#0#5?197C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f34 : bv 32 := 0x00d50733.
Lemma D_64f34 : decode_any W_64f34 = Some (Op ALU_ADD 14 10 13, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj12Tg002mj1:Tg003Kj11Tg003ij33Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01J9#8R4P0P1g00B^g00<fR5#0R6#2R7#:R8%25R5#2#0#1g00=KR933%07#1=389%05#2#1=389C7%06#1C6,52R634R9P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=96=442d3>o"). Qed.

Definition W_64f38 : bv 32 := 0x00750793.
Lemma D_64f38 : decode_any W_64f38 = Some (OpImm ALU_ADD 15 10 7, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01K\#9R4P0P1g00B^g00<fR5#0R6#1R7#5R8%15R5#1R9#1#2g00=KR:33%07#2=38:%05#0#5%29;3:C8%06#2C7,62R634R:P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=:6=442d3>o"). Qed.

Definition W_64f3c : bv 32 := 0xff87f793.
Lemma D_64f3c : decode_any W_64f3c = Some (OpImm ALU_AND 15 15 4088, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01M?#9R4P0P1g00V_g00<fR5#1R6#0#5%05R5#0#0R7#2g00=KR833R9P9%15#1#5%07#0#0#0#0#1#1#1#2;38C8%16#2C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64f40 : bv 32 := 0xff877613.
Lemma D_64f40 : decode_any W_64f40 = Some (OpImm ALU_AND 12 14 4088, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01Nb#9R4P0P1g00V_g00<fR5#1R6#0#5R7%05R5#1#1R8#2g00=KR933%05R5#1#2=379%58%05#0#0#0#0#0#1#1#1#2;39C8%16#2C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f44 : bv 32 := 0x02f57463.
Lemma D_64f44 : decode_any W_64f44 = Some (Branch BC_GEU 10 15 40, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01PE#9R4P0P1g01Gdg00<fR5#0R6#1R7#5R8%07R7#2g00=KR933%15R5#1#1#2=389%05#1#5%07#0#2;39C8%06#2C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f48 : bv 32 := 0x02068263.
Lemma D_64f48 : decode_any W_64f48 = Some (Branch BC_EQ 13 0 36, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj13Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01Qh#9R4P0P1g00<4g00<fR5#0R6#1#5R7%15#0#1R5#3g00=KR832g00=g=278%55%06R6#1#0#0#3;28C8%36C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64f4c : bv 32 := 0x00000593.
Lemma D_64f4c : decode_any W_64f4c = Some (OpImm ALU_ADD 11 0 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01SK#9R4P0P1g00B^g00<fR5#0R6#2R7#5R8%27#3g00=KR731g00=gR9=187%25#0#0#5?197C8%06#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f50 : bv 32 := 0x00150693.
Lemma D_64f50 : decode_any W_64f50 = Some (OpImm ALU_ADD 13 10 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj13Tg002mj15Tg003Kj11Tg003ij32Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01Tn#9R4P0P1g00B^g00<fR5#0R6#3R7#5R8%35#0R9#3#1g00=KR:32%07#1=28:%09#5%15;2:C8%06#1C7,62R634R:P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=:6=442d3>o"). Qed.

Definition W_64f54 : bv 32 := 0x00068813.
Lemma D_64f54 : decode_any W_64f54 = Some (OpImm ALU_ADD 16 13 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj12Tg002mj15Tg003Kj13Tg003ij31Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01VQ#9R4P0P1g00B^g00<fR5#0R6#2#5R7%06R6#0#0#3g00=KR831%25#0R5#2#3=178%05#5g00=g;18C8%36C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64f58 : bv 32 := 0xfff6c683.
Lemma D_64f58 : decode_any W_64f58 = Some (Load SZ1 false 13 13 4095, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;5p;4p;6g0000j2CTg000Pj1BTg0012j1:Tg001cj12Tg002Hj10Tg002mj16Tg003Kj13Tg003ij34Tg00EYj59Tg0058j47Tg005Xj28Tg006:j35j1ATg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2=Tg008Aj2>Tg008_j3;Tf0#0#0p=1g009GR0g00:3R1'CR2#BR3g01X4#:R4P0P1g00Ghg00HTg00<fR5#2R6#0#6%05R5#2R7#0#3g00=KR834R9P9%27#6%15#1#1#1#1#3;48D9%26#3C7,82R635R8P3P3%A3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2'=1>86=542d3;o"). Qed.

Definition W_64f5c : bv 32 := 0x00d5e5b3.
Lemma D_64f5c : decode_any W_64f5c = Some (Op ALU_OR 11 11 13, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01YW#8R4P0P1g00TPg00<fR5#2R6#0R7#:R8%07#1g00=KR733R9P9%05#2#0#1=387C7%26#1C6,52R634R7P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=76=442d3>o"). Qed.

Definition W_64f60 : bv 32 := 0x00f87663.
Lemma D_64f60 : decode_any W_64f60 = Some (Branch BC_GEU 16 15 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01[:#9R4P0P1g01Gdg00<fR5#0R6#1#5R7%06R6#0#0#2g00=KR833%15R5#1#1#2=378%05R5#1#5%05#2;38C8%26C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64f64 : bv 32 := 0x00180693.
Lemma D_64f64 : decode_any W_64f64 = Some (OpImm ALU_ADD 13 16 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj13Tg002mj15Tg003Kj11Tg003ij32Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01\]#9R4P0P1g00B^g00<fR5#0R6#3#5R7%35#0R8#3#1g00=KR932%06R6#0#0#1=279%08#5%15;29C8%16C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f68 : bv 32 := 0xfee866e3.
Lemma D_64f68 : decode_any W_64f68 = Some (Branch BC_LTU 16 14 8172, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01^@#9R4P0P1g01:Zg00<fR5#1R6#0#5R7%16R6#1#1#2g00=KR833%05R5#0R9#1#2=378%15#0#5%09#0#0#0#0#1#0#0#1#1#2;38C8%26C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64f6c : bv 32 := 0x00c7fa63.
Lemma D_64f6c : decode_any W_64f6c = Some (Branch BC_GEU 15 12 20, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01_c#9R4P0P1g01Gdg00<fR5#0R6#1R7#5R8%15R5#1#1#2g00=KR933%05R5#0#2=389%15#5%07#0#2;39C8%06#2C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f70 : bv 32 := 0x0007b683.
Lemma D_64f70 : decode_any W_64f70 = Some (Load SZ8 true 13 15 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;5p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj13Tg003ij32Tg00EYj58Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01aF#9R4P0P1g015Eg00?oR5g00<fR6#1R7#0#5R8%06R6#1R9#0#3g00=KR:32%06#0#3=28:%19#5g00=g;2:D8%17#3C7,62R734R:P3P3%:3P0g00>EP1g00?6C@,?2P4P7E<R7g00?OR4/;51=:7=445d3>o"). Qed.

Definition W_64f74 : bv 32 := 0x00878793.
Lemma D_64f74 : decode_any W_64f74 = Some (OpImm ALU_ADD 15 15 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01bi#9R4P0P1g00B^g00<fR5#0R6#1#5%15R5#1#1#2g00=KR733R8P8%05#0#5%06R6#0#2;37C8%26C7,62R634R7P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=76=442d3>o"). Qed.

Definition W_64f78 : bv 32 := 0x00b6e5b3.
Lemma D_64f78 : decode_any W_64f78 = Some (Op ALU_OR 11 13 11, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj12Tg002Hj10Tg002mj1:Tg003Kj11Tg003ij33Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01dL#8R4P0P1g00TPg00<fR5#2R6#0R7#:R8%07#1g00=KR733R9%05#2#0#1=387P9C7%26#1C6,52R634R9P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=96=442d3>o"). Qed.

Definition W_64f7c : bv 32 := 0xfec7eae3.
Lemma D_64f7c : decode_any W_64f7c = Some (Branch BC_LTU 15 12 8180, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01eo#9R4P0P1g01:Zg00<fR5#1R6#0#5R7%05R5#0#0R8#2g00=KR933%15R5#1#2=379%05#5%08#0#0#0#0#1#0#1#1#2;39C8%16#2C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f80 : bv 32 := 0x02a66063.
Lemma D_64f80 : decode_any W_64f80 = Some (Branch BC_LTU 12 10 32, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj13Tg002mj15Tg003Kj11Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01gR#9R4P0P1g01:Zg00<fR5#0R6#3R7#5R8%35#0R5#0#1g00=KR932%07#1=289%35#5%06R6#0#0#0#1;29C8%16C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f84 : bv 32 := 0x00e67e63.
Lemma D_64f84 : decode_any W_64f84 = Some (Branch BC_GEU 12 14 28, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj11Tg002mj15Tg003Kj12Tg003ij33Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01i5#9R4P0P1g01Gdg00<fR5#0R6#1#5R7%15R5#0R8#0#2g00=KR933%15#0R5#2=379%18#5%05#2;39C8%06#2C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64f88 : bv 32 := 0x40c70733.
Lemma D_64f88 : decode_any W_64f88 = Some (Op ALU_SUB 14 14 12, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj10Tg002Hj12Tg002mj1:Tg003Kj11Tg003ij33Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j34j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01jX#8R4P0P1g01l;g00<fR5#0R6#2#:R7%25R5#2#0#1g00=KR833R9P9%05#0#1=378C7%06#1C6,52R634R8P3P3%93P0g00>EP1g00?6C@,?2P4P6E;R6g00?OR4g00?oR2'<1=86=442d3>o"). Qed.

Definition W_64f8c : bv 32 := 0x00064503.
Lemma D_64f8c : decode_any W_64f8c = Some (Load SZ1 false 10 12 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;5p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003Kj12Tg003ij31Tg00EYj58Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01lg#9R4P0P1g00Ghg00HTg00<fR5#0R6#5R7#3R8%07#2g00=KR731%55#0#0R5#2=187%35g00=g;17D8%06#2C7,62R634R7P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=76=442d3>o"). Qed.

Definition W_64f90 : bv 32 := 0xfff70713.
Lemma D_64f90 : decode_any W_64f90 = Some (OpImm ALU_ADD 14 14 4095, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2CTg000Pj1BTg0012j1:Tg001cj11Tg002Hj10Tg002mj16Tg003Kj13Tg003ij34Tg00CJj49Tg0058j47Tg005Xj28Tg006:j35j1ATg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2=Tg008Aj2>Tg008_j3;Tf0#0#0p=2g009GR0g00:3R1'CR2#BR3g01nJ#:R4P0P1g00B^g00<fR5#1R6#0#6%05R5#0R7#1#3g00=KR834R9P9%15#1#6%07#2#2#2#2#3;48C9%16#3C7,82R635R8P3P3%A3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2'=1>86=542d3;o"). Qed.

Definition W_64f94 : bv 32 := 0x00a5e5b3.
Lemma D_64f94 : decode_any W_64f94 = Some (Op ALU_OR 11 11 10, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j18Tg001cj11Tg002Hj14Tg002mj1:Tg003Kj10Tg003ij32Tg00@Oj47Tg0058j46Tg005Xj25Tg006:j33j19Tg006Tj4@Tg0072j2?Tg007Oj6;Tg007gj2<Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g01om#8R4P0P1g00TPg00<f#1R5#4R6#:R7%46#0g00=KR832R9P9%16#0=278C7%15#0C6,52R533R8P3P3%93P0g00>EP1g00?6C@,?2P4P5E;R5g00?OR4g00?oR2'<1=85=342d3>o"). Qed.

Definition W_64f98 : bv 32 := 0x00160613.
Lemma D_64f98 : decode_any W_64f98 = Some (OpImm ALU_ADD 12 12 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003Kj11Tg003ij32Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g021P#9R4P0P1g00B^g00<fR5#0R6#5#3%55#0#0R7#1g00=KR832R9P9%37%15;28C8%06#1C7,62R634R8P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=86=442d3>o"). Qed.

Definition W_64f9c : bv 32 := 0xfe0718e3.
Lemma D_64f9c : decode_any W_64f9c = Some (Branch BC_NE 14 0 8176, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj11Tg002Hj10Tg002mj15Tg003Kj13Tg003ij32Tg004Lj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g0233#9R4P0P1g00Olg00<fR5#1R6#0#5R7%05R5#0R8#1#3g00=KR932g00=g=279%15#0#5%08#0#0#0#0#0#1#1#1#1#3;29C8%16#3C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64fa0 : bv 32 := 0x0015b513.
Lemma D_64fa0 : decode_any W_64fa0 = Some (OpImm ALU_SLTU 10 11 1, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj13Tg002mj15Tg003Kj11Tg003ij32Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g024V#9R4P0P1g0269g00<fR5#0R6#3R7#5R8%07#1g00=KR932%37#1=289%35#0#0#5%15;29C8%06#1C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.

Definition W_64fa4 : bv 32 := 0x00813083.
Lemma D_64fa4 : decode_any W_64fa4 = Some (Load SZ8 true 1 2 8, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;5p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003Kj11Tg003ij32Tg00EYj58Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g026e#9R4P0P1g015Eg00?oR5g00<fR6#0R7#5#3R8%16g00=KR932%17=289%56#0#0#3%07R7#0#1;29D8%17C7,62R734R9P3P3%:3P0g00>EP1g00?6C@,?2P4P7E<R7g00?OR4/;51=97=445d3>o"). Qed.

Definition W_64fa8 : bv 32 := 0x01010113.
Lemma D_64fa8 : decode_any W_64fa8 = Some (OpImm ALU_ADD 2 2 16, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003Kj11Tg003ij32Tg00CJj48Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g028H#9R4P0P1g00B^g00<fR5#0R6#5#3%16g00=KR732R8P8%55#0#0#3%06R6#0#0#1;27C8%16C7,62R634R7P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=76=442d3>o"). Qed.

Definition W_64fac : bv 32 := 0x00008067.
Lemma D_64fac : decode_any W_64fac = Some (Jalr 0 1 0, 4%Z).
Proof.
ltac2:(KReplay.run1 (kr_t_Sums_code ()) [] "p;2p;1p;3p;4p;6g0000j2BTg000Pj1ATg0012j19Tg001cj10Tg002Hj15Tg002mj13Tg003ij31Tg003Kj12Tg00P^j38Tg0058j47Tg005Xj26Tg006:j34j1:Tg006Tj4@Tg0072j2?Tg007Oj6<Tg007gj2;Tg008Aj2=Tg008_j3>Tg009GR0g00:3R1'BR2#AR3g029k#9R4P0P1g00<fR5#0R6#5#3R7g00=gR8g00=KR931%25=179%55#0#0#3?18938%06#2C7,62R634R9P3P3%:3P0g00>EP1g00?6C@,?2P4P6E<R6g00?OR4g00?oR2';1=96=442d3>o"). Qed.
