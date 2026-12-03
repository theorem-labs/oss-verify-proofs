(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeF.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 8 of its 107 lines of code are new or changed and 3 lines of the source are left out. *)


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSlow6.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeW.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeF () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes3fstc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<RefDeflSafeF7lz_measC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<ds_lookaheadC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;cs_avail_inC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2ltK47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z6of_natK47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula08C56Stdlib6ZArith4Znat5Z2Nat2idC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk7lz_fuelK46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op205I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K46Stdlib9micromega=RingMicromega3Op203I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe7hf_bodyI47Corelib4Init9Datatypes6option00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlkAdeflate_huff_loopK47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlkAdeflate_huff_bodyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe:hf_body_eqK47Corelib4Init9Datatypes3nat02C47Corelib4Init9Datatypes3sndI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk8loop_out00I47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9DeflateLz;block_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe7rl_bodyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk@deflate_rle_loopC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z:DeflateBlk@deflate_rle_bodyC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z;DeflateSafe:rl_body_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition lz_meas (s : deflate_state) : Z := ds_lookahead s + cs_avail_in (ds_strm s).

Lemma lz_fuel_meas : forall s, 0 <= lz_meas s -> lz_meas s < Z.of_nat (lz_fuel s).
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflSafeF ()) [] "h04__x1h14__x2h27__arithh34__ffh48__varmaph55__with61Hh71sh81zp;1p;2p;4p;3p;8p;6p;7p10000p4p70R0g001BR1p4p710p8P0p1001`p4p710p8g002=j1<Tg003Yj21Tg0045j17Tg005Vj15Tg0072j1;Tg008Rj20Tg008oj1LTg009Mj24Tg009ij1BTg00:Ij1ATg00:ij2@Tg00;Gj1>Tg00;ej4=Tg00<Cj1RTg00<aj1QTg00=Lj29Tg00=oj1PTg00>Tj3:Tg00?7j26Tg00?Zj43Tg00@Ej2KTg00@gj2DTg00AAj2CTg00Amj3ETg00BGj3FTg00Bfj4GTg00CXj1HTg00D8j18Tg00DXj1ITg00E:j8JTg00E^j2?TP1j6MTg00F<j1NTg00GVj7OTf1R1g00H:R0g00HYR2P2g00I9R3f0R4g00IYFOp=2g00J9g00K]R5%<4'1g00L;R6%71%51#;'0g00LYR7#LR8'0R9f2R:#7R;%5:#;R<'0/44X86g00M>R=#BR>%A=R=P61@6:P1%>6C=R?%R6R@%Q6RAP61967%P7,965:6R7g00Mj16689:67RBC3'21KA3RCP4P:g00NQRDg00O1RE'D1C4:=EDEdAF651CGREb3b4b5X06X161041RD10D8'4^06^16P4P<P;O2b2%H9#8P>P=P?P@PAP0P2P2P3P61665R3g00OQR0P7C3,2A%I2P6P3P0PBC3,2AGJPCPEb3b4b5X06X16115D101:/08,15[^06^16P4P<P;P1O3b2,?9EM%<1%N1#8'4eW6W7o"). Qed.

Section FastFrame.
  Variable ws : Z.
Variable hs : Z.
Variable flush : Z.

  Variable FTI : deflate_state -> Prop.

  Hypothesis Hmeas : forall s, FTI s -> 0 <= lz_meas s.

  Hypothesis Hstep : forall s, FTI s ->
    trip_ok ws hs s flush
    /\ match snd (st_body s flush) with
       | LCont => FTI (fst (st_body s flush)) /\ lz_meas (fst (st_body s flush)) < lz_meas s
       | LBreak => FTI (fst (st_body s flush))
       | LRet _ => True
       end.

  Hypothesis Htail : forall s, FTI s -> tail_ok ws s flush.

End FastFrame.

Section SlowFrame.
  Variable ws : Z.
Variable hs : Z.
Variable flush : Z.
  Variable STI : deflate_state -> Prop.

  Hypothesis Hmeas : forall s, STI s -> 0 <= lz_meas s.
  Hypothesis Hstep : forall s, STI s ->
    strip_ok ws hs s flush
    /\ match snd (st_sbody s flush) with
       | LCont => STI (fst (st_sbody s flush)) /\ lz_meas (fst (st_sbody s flush)) < lz_meas s
       | LBreak => STI (fst (st_sbody s flush))
       | LRet _ => True
       end.

  Hypothesis Htail : forall s, STI s -> stail_ok ws s flush.

End SlowFrame.

Lemma hloop_step : forall f s flush,
  deflate_huff_loop (S f) s flush
  = match snd (hf_body s flush) with
    | LCont => deflate_huff_loop f (fst (hf_body s flush)) flush
    | LBreak => (fst (hf_body s flush), None)
    | LRet bs => (fst (hf_body s flush), Some bs)
    end.
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflSafeF ()) [] "p'0h01pi001ph11fh25flushh31oi011oh41si021sh52s'i032bsi041di051li061xp;2p;1p;3p;4p;6g00P8R0j27Tg00PXj26Tg00R3j19Tg00RUj32Tg00DXj1ATg00T9j2;Tg00Amj35Tg00T[j44Tg00@gj28Tg00U;j2:Tg00V_j2@Tg001Bj6?Tg00X=j1>Tg00X\j3<Tg001`j3=Tg00J9R1f2R2f1R3f0R4C4p=0g00Y9R5=<14p=3A=154p=1g00ZVg00L;1715R61634R7g00[5R8#9R9,71R:P0P1P5P:P4P5P:P4f5R;f3R<723%A8R=9093R>1;84R89092R?n011010003000010103n2001106000120102101P5P:1623R@#3%1@R@=2<3A09@=16<2#1=098n01106000300001010335X06P7P6P0P1P5P0P1P5P:P4P5P:P4f6f4R0723P>P?n011010003000010103n2001106000120102101P5P:%34%14R?=202A09?=%13=098n01106000300001010355:P4P5P:P1P5P3P4C4R?#3f7%1?R?;2;A09?=P1P5P2P3C4#1=098n011060003000010103,8:X35X51P3P4O2n2001100000120104105b01:341@34E?%>2?234P5P:%37%17R7=224A097=A09@8n01106000300001010355:eW2X41W1o"). Qed.

Lemma rloop_step : forall f s flush,
  deflate_rle_loop (S f) s flush
  = match snd (rl_body s flush) with
    | LCont => deflate_rle_loop f (fst (rl_body s flush)) flush
    | LBreak => (fst (rl_body s flush), None)
    | LRet bs => (fst (rl_body s flush), Some bs)
    end.
Proof.
ltac2:(KReplay.run1 (kr_t_RefDeflSafeF ()) [] "p'0h01pi001ph11fh25flushh31oi011oh41si021sh52s'i032bsi041di051li061xp;2p;1p;3p;4p;6g00P8R0j27Tg00\Tj26Tg00R3j19Tg00]oj32Tg00DXj1ATg00T9j2;Tg00Amj35Tg00T[j44Tg00@gj28Tg00_Rj2:Tg00a5j2@Tg001Bj6?Tg00X=j1>Tg00X\j3<Tg001`j3=Tg00J9R1f2R2f1R3f0R4C4p=0g00Y9R5=<14p=3A=154p=1g00ZVg00L;1715R61634R7g00[5R8#9R9,71R:P0P1P5P:P4P5P:P4f5R;f3R<723%A8R=9093R>1;84R89092R?n011010003000010103n2001106000120102101P5P:1623R@#3%1@R@=2<3A09@=16<2#1=098n01106000300001010335X06P7P6P0P1P5P0P1P5P:P4P5P:P4f6f4R0723P>P?n011010003000010103n2001106000120102101P5P:%34%14R?=202A09?=%13=098n01106000300001010355:P4P5P:P1P5P3P4C4R?#3f7%1?R?;2;A09?=P1P5P2P3C4#1=098n011060003000010103,8:X35X51P3P4O2n2001100000120104105b01:341@34E?%>2?234P5P:%37%17R7=224A097=A09@8n01106000300001010355:eW2X41W1o"). Qed.

Section HuffFrame.
  Variable FB : deflate_state -> option Z -> Z -> Z -> Prop.
  Variable flush : Z.
  Variable HTI : deflate_state -> Prop.

  Hypothesis Hmeas : forall s, HTI s -> 0 <= lz_meas s.
  Hypothesis Hstep : forall s, HTI s ->
    hf_trip_ok FB s flush
    /\ match snd (hf_body s flush) with
       | LCont => HTI (fst (hf_body s flush)) /\ lz_meas (fst (hf_body s flush)) < lz_meas s
       | LBreak => HTI (fst (hf_body s flush))
       | LRet _ => HTI (fst (hf_body s flush))
       end.

End HuffFrame.

Section RleFrame.
  Variable FB : deflate_state -> option Z -> Z -> Z -> Prop.
  Variable flush : Z.
  Variable RTI : deflate_state -> Prop.

  Hypothesis Hmeas : forall s, RTI s -> 0 <= lz_meas s.
  Hypothesis Hstep : forall s, RTI s ->
    rl_trip_ok FB s flush
    /\ match snd (rl_body s flush) with
       | LCont => RTI (fst (rl_body s flush)) /\ lz_meas (fst (rl_body s flush)) < lz_meas s
       | LBreak => RTI (fst (rl_body s flush))
       | LRet _ => RTI (fst (rl_body s flush))
       end.

End RleFrame.

