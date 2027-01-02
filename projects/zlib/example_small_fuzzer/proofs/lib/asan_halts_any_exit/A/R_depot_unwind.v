(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA Arr Walk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import R_unwind_defs R_depot_defs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_R_depot_unwind () := "I47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C45stdpp9bitvector;definitions7Z_to_bvC47Corelib5Lists7ListDef3mapC47Corelib4Init9Datatypes6lengthC47Corelib5Lists7ListDef5skipnC47Corelib4Init9Datatypes3appK47Corelib4Init5Logic2eq01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03C45stdpp9bitvector;definitions;bv_unsignedI47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic9False_indc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A>R_depot_unwind5rng64C47Corelib4Init5Logic7f_equalK47Corelib4Init9Datatypes4list02C35stdpp7tactics<f_equal_helpK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6MState<unsigned_litC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes8list_indI47Corelib5Lists7ListDef6Forall00K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic4True01K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation mem := (word -> option byte).

Definition rng64 (x : Z) : Prop := 0 <= x < 2 ^ 64.

Lemma wr_trace_split : forall tr tb, wr_trace tr tb = map (Z_to_bv 64) tr ++ skipn (length tr) tb.
Proof.
ltac2:(KReplay.run1 (kr_t_R_depot_unwind ()) [] "h02tbh12trp;1p;4p;2p;3g0000j11Tg000Pj10Tg0015j13Tg001Sj12Tg0026j19Tg002\j48Tg0038j27Tg003Xj34Tg0046j35Tg004Sj26Tg004mR0#1g005K#0#0#0#0#0#0#3R1#2R2#1R3P0P2%91f1R1C81701f0542552,63W0W1o"). Qed.

Lemma map_unsigned_lits : forall tr, Forall rng64 tr -> map bv_unsigned (map (Z_to_bv 64) tr) = tr.
Proof.
ltac2:(KReplay.run1 (kr_t_R_depot_unwind ()) [] "p'0h01Hh12H0h23Htrh32Hxh41eh51li001lh62trh72HFh82Hah96__sat1h:4__x1h;1zi011zh<2H1h=2IHh>7__arithh?4__ffh@6__sat0hA8__varmaphB5__withC1xi021xhD2x0p;1p;3p;2p;6p;8p;4p;7p;5g0000R0j1CTg000Pj15Tg0015j1GTg001Sj1bTg0060j1Xj2OTg0026j1Rj2QTg006Zj30Tg0074j1ATg004Sj27Tg007Tj6aTg0080j2\Tg008OR1j1:Tg009kj6>Tg00:Hj2Vj3WTg00:hj8UTg00;Ej1;Tg00;cj2NTg00<Kj28Tg00<gj26Tg00=Cj2MTg00=`j3LTg00>Dj2KTg00>ej2HTg00?Cj1ITg00?aj1JTg00@Lj2<Tg00@oj2FTg00ARj4@Tg00B=j3ETg00B`j7PTg00CDj1DTg00Cfj8STg00DJj2TTg00Dlj2`Tg00EXj3_Tg00F7j4^Tg00Fij2?Tg00GDj2[Tg00Haj69Tg00I?j5YTg00IaR2j3ZTg002\j4BTg00JBj7]Tg004mR3f0R47Z1p=4P3f2R5f1R6P4CBp=3P5P3P6P4CBp=2AW364p=1P6g00JfR7g00KER8P8g00KeR9P4g00LEF]p==%C3R:P3%44g005KR;#5R<#5#5#5#5#5R=#GR>#bR?%X>R@%R>RA=3?632=0:6[RBX6:%A3RC#417:CW71156#4P2P3P1f5R1f4R2'1RD90:6f6RE/11RF93?A92?@=0:FRG[P4f3RH/15RI90:C112HRJ90:CP:PCP0P3p-0P4g00LeRCg00MARKn10110000020020000000X4:g00M^PDP4EaPK1\G4b1W0P4O1W0%:6RG%46RKf;RLf:RM'190:If<RN/1L90:JP:P:P0P3P:P4P1P4n10110000020020101100X4:PDf=RO/1NP4E>A0:2NP:P3P0P3P3P4f7R0P6n10110000020020101100X4:PFf>RF/1OP6E>A03EFf?9030P4f8R0f@RF503P3fAREf9RO=0:ERE%4LfERLfDRN'1R293?A92?@=0:2R2]2^3G[X;3A0:0FP4PEP:fB%:NfF/1LRE93?A92?@=0:E^2K]3X5:fCRK#:%4KP3PLA3?AL92?@,14=0:EX;3P:P:1V3LREPEA3?AN92?@PNP:\:/7EPKP4O1GU1Q>L,O>%;<R<%;=R='Ng00N:RK/8<RE16K=1M<=RN,8K[RF[16K<R0AL<=6VCW816KN\C^80P6g00NX1KK<'7PEeO1PFg00O>RF#A%CF1H36%I3%J3RFP7P8P8P9PFP7P8P8P9P31<3Kg00Oj1F3;R;C@,=FP3P;g00PQ1<3<=E3>C@,=FFPR>%D8P>GS1TF9P4P5g00Q8RFg00QXR9'71`45=0F9dA_3K6C^b?bAbBX:316K4184N'?16K6186N'?[^:3P4fIP1O2b>b9b@b9,[LE9P2eW2W3PMP4E9b<W1POP4E9b1W0P4O1b1P4O1b1W0P4P5P6O3W0W2W3X5:XD3PHP5P6P4O4n200210000000020041102100000000A0:4JA3?AD92?@=0:D[X5:PIO1P417:JO1b0W7X=BX6:XC3P4DYW6o"). Qed.

