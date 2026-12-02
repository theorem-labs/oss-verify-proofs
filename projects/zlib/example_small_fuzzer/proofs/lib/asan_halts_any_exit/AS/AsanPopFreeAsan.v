(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/pix_orient_fuzzer/proofs/lib/K5/AS23/AsanPopFreeAsan.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 10 of its 45 lines of code are new or changed and 27 lines of the source are left out. *)




From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_example_small_fuzzer_asan.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec CatExec CatSim SeqExec StoreOk AsanPopFree.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanPopFreeAsan () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C45stdpp9bitvector;definitions7Z_to_bvC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordK47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C45stdpp9bitvector;definitions9bv_eq_decC35stdpp6option=option_eq_decC35stdpp4base:decide_relK47Corelib4Init5Logic2eq01C35stdpp9decidable;bool_decideC35stdpp9decidableEbool_decide_eq_true_1K47Corelib7Numbers7BinNums8positive03C79OSSVerify4zlibDexample_small_fuzzer6images4Asan1M?loaded_segmentsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AsanPopFreeAsanAasan_popfree_headC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanPopFree3PW0I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanPopFree3PW1C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanPopFree3PW2K47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanPopFree3PW3C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanPopFree3PW4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanPopFree3PW5C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanPopFree3PW6C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanPopFree3PW7C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init5Logic3and00K46Stdlib9micromega5Tauto8GFormula04C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS;AsanPopFreeDpopfree_spec_of_codeC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AsanPopFreeAsan3PF0c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AsanPopFreeAsan3PF1c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AsanPopFreeAsan3PF2c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AsanPopFreeAsan3PF3c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AsanPopFreeAsan3PF4c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AsanPopFreeAsan3PF5c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AsanPopFreeAsan3PF6c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit2AS?AsanPopFreeAsan3PF7K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

#[local] Notation ASEGS := Tgt_example_small_fuzzer_asan.M.loaded_segments (only parsing).

Definition asan_popfree_head : Z := 0x3ac94.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Lemma PF0 : fetch_word ASEGS (Z_to_bv 64 asan_popfree_head) = Some PW0.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeAsan ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg0028j2>Tg002^j2;Tg003`j2:Tg004Bj31j15Tg004\j16Tg005Dj27Tg005aj68Tg0069j29Tg006Sj2=Tg0071j3<Tg007Y#0#0#0#0#0R0#2R1#4R2#3R3g008>%00#2g009B'>';R0g00:l,:2R431R5P3P3%53%61,72P0P4E8R4g00<DR0g00<dR2'91=54=102d3<o"). Qed.
Lemma PF1 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 4)) = Some PW1.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeAsan ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00=Dj1@Tg00=bj2;Tg0028j2:Tg002^j25Tg003`j26Tg004Bj31j17Tg004\j18Tg005Dj29Tg005aj6?Tg0069j2>Tg006Sj2=Tg0071j3<Tg007Y#0#0R0#0#0#0R1#2R2#4R3#3R4g008>%01#2g009B%@0';':'5R0g00>?,63R131R5P4P4%74%82,93P0P1E?R1g00<DR0g00<dR3'>1=51=103d3<o"). Qed.
Lemma PF2 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 8)) = Some PW2.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeAsan ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00=Dj1@Tg00=bj2;Tg0028j2:Tg002^j25Tg003`j26Tg004Bj31j17Tg004\j18Tg005Dj29Tg005aj6?Tg0069j2>Tg006Sj2=Tg0071j3<Tg007Y#0#0#0R0#0#0R1#2R2#4R3#3R4g008>%01#2g009B%@0';':'5R0g00?W,63R131R5P4P4%74%82,93P0P1E?R1g00<DR0g00<dR3'>1=51=103d3<o"). Qed.
Lemma PF3 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 12)) = Some PW3.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeAsan ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00@oj1ATg00=Dj1;Tg00=bj2:Tg0028j25Tg002^j26Tg003`j27Tg004Bj31j18Tg004\j19Tg005Dj2@Tg005aj6?Tg0069j2>Tg006Sj2<Tg0071j3=Tg007YR0#0#0#0#0#0R1#2R2#4R3#3R4g008>%01#2g009B%A0#0#0#;':'5'6R0g00AT,73R131R5P4P4%84%92,@3P0P1E?R1g00<DR0g00<dR3'>1<51=103d3=o"). Qed.
Lemma PF4 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 16)) = Some PW4.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeAsan ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00=Dj1@Tg00=bj2;Tg0028j2:Tg002^j25Tg003`j26Tg004Bj31j17Tg004\j18Tg005Dj29Tg005aj6?Tg0069j2>Tg006Sj2=Tg0071j3<Tg007Y#0#0#0#0R0#0R1#2R2#4R3#3R4g008>%01#2g009B%@0';':'5R0g00Bl,63R131R5P4P4%74%82,93P0P1E?R1g00<DR0g00<dR3'>1=51=103d3<o"). Qed.
Lemma PF5 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 20)) = Some PW5.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeAsan ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00@oj1ATg00=Dj1;Tg00=bj2:Tg0028j25Tg002^j26Tg003`j27Tg004Bj31j18Tg004\j19Tg005Dj2@Tg005aj6?Tg0069j2>Tg006Sj2<Tg0071j3=Tg007Y#0R0#0#0#0#0R1#2R2#4R3#3R4g008>%01#2g009B%A0#0#0#;':'5'6R0g00DD,73R131R5P4P4%84%92,@3P0P1E?R1g00<DR0g00<dR3'>1<51=103d3=o"). Qed.
Lemma PF6 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 24)) = Some PW6.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeAsan ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj12Tg0013j14Tg001Vj13Tg00@oj1ATg00=Dj1;Tg00=bj2:Tg0028j25Tg002^j26Tg003`j27Tg004Bj31j18Tg004\j19Tg005Dj2@Tg005aj6?Tg0069j2>Tg006Sj2<Tg0071j3=Tg007YR0#0#0#0#0#0R1#2R2#4R3#3R4g008>%01#2g009B%A0#0#0#0#;':'5'6R0g00E\,73R131R5P4P4%84%92,@3P0P1E?R1g00<DR0g00<dR3'>1<51=103d3=o"). Qed.
Lemma PF7 : fetch_word ASEGS (Z_to_bv 64 (asan_popfree_head + 28)) = Some PW7.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeAsan ()) [] "p;1p;2p;3p;6g0000j10Tg000Uj11Tg0013j18Tg001Vj14Tg00@oj13Tg00=Dj1<Tg00=bj2;Tg0028j27Tg002^j25Tg003`j26Tg004Bj32j19Tg004\j1:Tg005Dj2ATg005aj6@Tg0069j2?Tg006Sj2=Tg0071j3>Tg007YR0#0#0#0#0#0R1#1R2#8R3#4R4g008>%01#1g009B%30#3#0#0#<';'7'5R0g00G4,63R132R5P4P4%94%:2,A3P0P1E@R1g00<DR0g00<dR3'?1=51=203d3>o"). Qed.

Theorem asan_popfree_spec : popfree_spec Tgt_example_small_fuzzer_asan.M.loaded_segments asan_popfree_head.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanPopFreeAsan ()) [] "h02Hah17__arithh24__ffh36__sat0h46__sat1h58__varmaph65__witp;1p;2p;3p;4p;7p;;g0000j10Tg00=Dj12Tg00HLj2?Tg00I4j24Tg00IPj23Tg00Ilj2NTg00JIj3GTg00Jmj1>Tg00KMj1=Tg00Kmj1<Tg00LKj1;Tg00Lij1:Tg00@oj11Tg00MTj25Tg00N7j49Tg00Nbj3MTg000Uj1LTg00OEj3KTg00Ohj7FTg00PLj2@Tg0069j2ATg00Pnj2BTg004Bj3CTg00QZj3DTg00R9j4ETg00=bj26Tg00Rkj27Tg00SFj7ITg00Sjl;JTf1R0g00USR1g00V2R2P2g00VRR3f0R4g00W2FIp=8g008>g009BR5P4g00WRg00Xng00ZJg00[fg00]Bg00^^g00`:g00aVM;Jp=Hg007YR6#0R7#2R8%07#0#0#0R7#0R9#2R:'?g00c2R;/4813;:1N8:R<,4;[[13;8R=g00cPR>AG8:0UW013;<\>^0=g00clR=#>%==g00dXR=#<%;=%:=R>P1P2P2P3P=%16#1#0R6#0#2R2,5=g00e6%16#0#1#0#1#1#1#1#0#1#1#1#0#0Tg0000g0000g00@og0000g0000g0000g00@og0000g0000g0000g00@og00@og0000g00@og0000g00@og00@og007YO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1#2R6,5=R1C9,8>P=%27R7,5=9M=1g00e]15=8%L95K=C9,8>FF1@>3P4f2R>g00<DR3g00<dR9'A1B4>=C39dAD=;0CEb2b5b613261667/4<'7P4b1b3b413251657/4<'7e#Ho"). Qed.

