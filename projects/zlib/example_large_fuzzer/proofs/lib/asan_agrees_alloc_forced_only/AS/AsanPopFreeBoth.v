(* reloc-zl14c a145dee5bc1781bb845e7e658a953122 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_large_fuzzer_both.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec CatExec CatSim SeqExec StoreOk AsanPopFree.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanPopFreeBoth () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C45stdpp9bitvector;definitions7Z_to_bvC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C45stdpp9bitvector;definitions9bv_eq_decC35stdpp6option=option_eq_decC35stdpp4base:decide_relK47Corelib4Init5Logic2eq01C35stdpp9decidable;bool_decideC35stdpp9decidableEbool_decide_eq_true_1K47Corelib7Numbers7BinNums8positive03C79OSSVerify4zlibDexample_large_fuzzer6images9AsanUbsan1M?loaded_segmentsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPopFreeBothAasan_popfree_headC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanPopFree3PW0I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanPopFree3PW1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanPopFree3PW2K47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanPopFree3PW3C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanPopFree3PW4C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanPopFree3PW5C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanPopFree3PW6C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanPopFree3PW7C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init5Logic3and00K46Stdlib9micromega5Tauto8GFormula04C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanPopFreeDpopfree_spec_of_codeC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPopFreeBoth3PF0c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPopFreeBoth3PF1c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPopFreeBoth3PF2c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPopFreeBoth3PF3c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPopFreeBoth3PF4c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPopFreeBoth3PF5c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPopFreeBoth3PF6c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPopFreeBoth3PF7K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

#[local] Notation ASEGS := Tgt_example_large_fuzzer_both.M.loaded_segments (only parsing).

Definition asan_popfree_head : Z := 0x3af04.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Lemma PF0 : fetch_word ASEGS (Z_to_bv 64 asan_popfree_head) = Some PW0.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeBoth ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg0028j2>Tg002^j2;Tg003`j2:Tg004Bj31j15Tg004\j16Tg005Dj27Tg005aj68Tg0069j29Tg006Sj2=Tg0071j3<Tg007Y#0#0#0#0#0R0#2R1#4R2#3R3g008>%00#2g009G'>';R0g00;;,:2R431R5P3P3%53%61,72P0P4E8R4g00<]R0g00==R2'91=54=102d3<o"). Qed.
Lemma PF1 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 4)) = Some PW1.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeBoth ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00=]j1@Tg00>;j2;Tg0028j2:Tg002^j25Tg003`j26Tg004Bj31j17Tg004\j18Tg005Dj29Tg005aj6?Tg0069j2>Tg006Sj2=Tg0071j3<Tg007Y#0#0R0#0#0#0R1#2R2#4R3#3R4g008>%01#2g009G%@0';':'5R0g00>X,63R131R5P4P4%74%82,93P0P1E?R1g00<]R0g00==R3'>1=51=103d3<o"). Qed.
Lemma PF2 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 8)) = Some PW2.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeBoth ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00=]j1@Tg00>;j2;Tg0028j2:Tg002^j25Tg003`j26Tg004Bj31j17Tg004\j18Tg005Dj29Tg005aj6?Tg0069j2>Tg006Sj2=Tg0071j3<Tg007Y#0#0#0R0#0#0R1#2R2#4R3#3R4g008>%01#2g009G%@0';':'5R0g00@:,63R131R5P4P4%74%82,93P0P1E?R1g00<]R0g00==R3'>1=51=103d3<o"). Qed.
Lemma PF3 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 12)) = Some PW3.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeBoth ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00A\j1ATg00=]j1;Tg00>;j2:Tg0028j25Tg002^j26Tg003`j27Tg004Bj31j18Tg004\j19Tg005Dj2@Tg005aj6?Tg0069j2>Tg006Sj2<Tg0071j3=Tg007YR0#0#0#0#0#0R1#2R2#4R3#3R4g008>%01#2g009G%A0#0#0#;':'5'6R0g00BA,73R131R5P4P4%84%92,@3P0P1E?R1g00<]R0g00==R3'>1<51=103d3=o"). Qed.
Lemma PF4 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 16)) = Some PW4.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeBoth ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00=]j1@Tg00>;j2;Tg0028j2:Tg002^j25Tg003`j26Tg004Bj31j17Tg004\j18Tg005Dj29Tg005aj6?Tg0069j2>Tg006Sj2=Tg0071j3<Tg007Y#0#0#0#0R0#0R1#2R2#4R3#3R4g008>%01#2g009G%@0';':'5R0g00Cc,63R131R5P4P4%74%82,93P0P1E?R1g00<]R0g00==R3'>1=51=103d3<o"). Qed.
Lemma PF5 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 20)) = Some PW5.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeBoth ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00A\j1ATg00=]j1;Tg00>;j2:Tg0028j25Tg002^j26Tg003`j27Tg004Bj31j18Tg004\j19Tg005Dj2@Tg005aj6?Tg0069j2>Tg006Sj2<Tg0071j3=Tg007Y#0R0#0#0#0#0R1#2R2#4R3#3R4g008>%01#2g009G%A0#0#0#;':'5'6R0g00EE,73R131R5P4P4%84%92,@3P0P1E?R1g00<]R0g00==R3'>1<51=103d3=o"). Qed.
Lemma PF6 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 24)) = Some PW6.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeBoth ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00A\j1ATg00=]j1;Tg00>;j2:Tg0028j25Tg002^j26Tg003`j27Tg004Bj31j18Tg004\j19Tg005Dj2@Tg005aj6?Tg0069j2>Tg006Sj2<Tg0071j3=Tg007YR0#0#0#0#0#0R1#2R2#4R3#3R4g008>%01#2g009G%A0#0#0#0#;':'5'6R0g00Fg,73R131R5P4P4%84%92,@3P0P1E?R1g00<]R0g00==R3'>1<51=103d3=o"). Qed.
Lemma PF7 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 28)) = Some PW7.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeBoth ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj11Tg0013j18Tg001Vj14Tg00A\j13Tg00=]j1<Tg00>;j2;Tg0028j27Tg002^j25Tg003`j26Tg004Bj32j19Tg004\j1:Tg005Dj2ATg005aj6@Tg0069j2?Tg006Sj2=Tg0071j3>Tg007YR0#0#0#0#0#0R1#1R2#8R3#4R4g008>%01#1g009G%30#3#0#0#<';'7'5R0g00HI,63R132R5P4P4%94%:2,A3P0P1E@R1g00<]R0g00==R3'?1=51=203d3>o"). Qed.

Theorem asan_popfree_spec : popfree_spec Tgt_example_large_fuzzer_both.M.loaded_segments asan_popfree_head.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeBoth ()) [] "h02Hah17__arithh24__ffh36__sat0h46__sat1h58__varmaph65__witp;1p;2p;3p;4p;7p;;g0000j10Tg00=]j12Tg00Ikj2?Tg00JSj24Tg00Joj23Tg00KKj2NTg00Khj3GTg00LLj1>Tg00Llj1=Tg00MLj1<Tg00Mjj1;Tg00NHj1:Tg00A\j11Tg00O3j25Tg00OVj49Tg00PAj3MTg000Uj1LTg00Pdj3KTg00QGj7FTg00Qkj2@Tg0069j2ATg00RMj2BTg004Bj3CTg00S9j3DTg00SXj4ETg00>;j26Tg00TJj27Tg00Tej7ITg00UIl;JTf1R0g00W<R1g00W[R2P2g00X;R3f0R4g00X[FIp=8g008>g009GR5P4g00Y;g00Zag00\Gg00]mg00_Sg00a9g00b_g00dEM;Jp=Hg007YR6#0R7#2R8%07#0#0#0R7#0R9#2R:'?g00ekR;/4813;:1N8:R<,4;[[13;8R=g00fIR>AG8:0UW013;<\>^0=g00feR=#>%==g00gQR=#<%;=%:=R>P1P2P2P3P=%16#1#0R6#0#2R2,5=g00go%16#0#1#1#1#0#1#0#1#1#0#0#0#0Tg0000g0000g00A\g00A\g00A\g0000g0000g0000g00A\g00A\g00A\g00A\g0000g00A\g0000g00A\g00A\g007YO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#2R6,5=R1C9,8>P=%27R7,5=9M=1g00hV15=8%L95K=C9,8>FF1@>3P4f2R>g00<]R3g00==R9'A1B4>=C39dAD=;0CEb2b5b613261667/4<'7P4b1b3b413251657/4<'7e#Ho"). Qed.

