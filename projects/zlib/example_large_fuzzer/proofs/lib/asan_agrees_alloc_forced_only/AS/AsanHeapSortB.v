(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_large_fuzzer_both.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec StoreOk Hoare AgentLib.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlanCore AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanTablesB AsanPlanSoundSums AsanPlanImagesB.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanHeapSortDef AsanHeapSort.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanHeapSortB () := "C47Corelib7Classes?RelationClasses9ReflexiveI47Corelib4Init9Datatypes4list00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanHeapSortB;hs_code_okbC47Corelib4Init5Peano2ltK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3addC45stdpp9bitvector;definitions7Z_to_bvC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib5Lists7ListDef3seqC46Stdlib5Lists4List7forallbC46Stdlib5Lists4List2InC47Corelib4Init5Logic3iffC47Corelib7Classes9MorphismsDiff_impl_subrelationC46Stdlib5Lists4List>forallb_forallI47Corelib4Init5Peano2le00C47Corelib4Init3Nat3addI47Corelib4Init5Logic3and00C46Stdlib5Lists4List6in_seqC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega7Formula01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revI47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6eqb_eqC45stdpp9bitvector;definitions5bv_eqC35stdpp7tactics<f_equal_helpC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic9False_indC47Corelib5Lists7ListDef3nthC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanHeapSortDef8HS_WORDSI47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith4Znat5Nat2Z6inj_leK47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1Z01C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanHeapSortDef4HS_NC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes4bool02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205I47Corelib7Numbers7BinNums1N00I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP7x_hsortC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPlanImagesB5ASEGSC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanTablesB6ASAN_BK47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith6BinInt1Z3powc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanHeapSortBAhs_code_okb_soundC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS<AsanHeapSortBhsort_spec_of_codeI47Corelib4Init9Datatypes:comparison00K47Corelib4Init9Datatypes:comparison02K47Corelib4Init9Datatypes:comparison03c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanHeapSortB@asan_hs_code_allC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2ASAAsanPlanSoundSums4APSXFnode_x_sound_XHeapSortC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPlanImagesB7asan_wxC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPlanImagesB<asan_in_hullC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPlanImagesB<asan_hull_okc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanHeapSortB?asan_hsort_spec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition hs_code_okb (segs : list Segment) (p : Z) : bool :=
  forallb (fun k => match fetch_word segs (Z_to_bv 64 (p + 4 * Z.of_nat k)) with
                    | Some w => Z.eqb (bv_unsigned w) (bv_unsigned (nth k AsanHeapSortDef.HS_WORDS (Z_to_bv 32 0)))
                    | None => false
                    end) (seq 0 AsanHeapSortDef.HS_N).

Lemma hs_code_okb_sound : forall segs p, hs_code_okb segs p = true ->
  forall k, (k < AsanHeapSortDef.HS_N)%nat ->
  fetch_word segs (Z_to_bv 64 (p + 4 * Z.of_nat k)) = Some (nth k AsanHeapSortDef.HS_WORDS (Z_to_bv 32 0)).
Proof.
ltac2:(KReplay.run1 (kr_t_AsanHeapSortB ()) [] "p'0h01Hh11nh21kh32H0h44__x1h54__x2h62b1h72b2h83lenh91mh:5starth;1xi001xh<2Hkh=3Hk0h>7__arithh?4__ffh@8__varmaphA5__withB4cstrhC5cstr0hD1ehE5lemmahF1oi011ohG1phH4segshI1wi021wi031bp;1p;2p;3p;6p;4p;7p;8p;<p;Bp-1p10000p4p710p9g000\j1OTg001<j2uTg002hR0j2<Tg003@j1:Tg003ej1KTg004Cj15Tg004fj1]Tg005DR1j17Tg005dj2CTg006AR2j22Tg006^j24Tg007Dj29Tg008Fj21Tg0090j2?Tg009Mj2ATg009ij3JTg00:Ej3BTg00:\j2aTg00;5j3_Tg00;fj3^Tg00<IR3j2GTg00<cj2DTg00=:R4j2=Tg00=Uj3ZTg00>0R5j2;Tg00>LR6j2@Tg00>hj2>Tg00?Bj6VTg00?kj4RTg00@Rj1ITg00A7j1QTg00AWj2PTg00B5j1STg00BSj4TTg00C1j1tTg00COj1sTg00D:j2rTg00D]j2NTg00E@j4HTg00Ekj1MTg00FMj3pTg00G0j7oTg00GTj2hTg00H6j2gTg00Hbj3fTg00IAj4eTg00J3j4dTg00J^R7j1bTg00K@j2cj1iTg00Kbj33Tg00L<j2`Tg00L\j3jTg00M@j8kTg00M]j6lTg00N9j2mTg00NXj4nTg00O4l<FTg00OYlB\Tg00P?j7[Tg00Pcj8qTg00QGR8f0R9g00QgR:33p=0f2R;f1R<g00RGP9Cnp=8g00T2R=g00TQR>P3P1P5g00Tog00UQR5g00V0R3f3R?P;P<P9M<Fp=YP=P=P=P>P>P>g00VNP1P1P1P2g00VnP5P3P;g00WQR2P<P9MB\p=XP=P>P0P1P6g00Y8R@f5RAf4RBP?P;P<P9M<Fp=WP=P>P0P1P6P@PBP?P;P2P<P9M<Fp=UP<g00YZR@g00Z9R6P6g00ZYR1P9g00[9F[p=EP?P@P6P6P1P;P<P9Gqp=LA3><9p=6g00[Y#O1u<9#01<92P7g00\XR0#:RC#:RD#:#:#:RE#KRF#5RGP8%:E#KRE%]DRD%79'CRH,2B'4,9A11F9RI14F3RJ98G<,1F'?RKg00]=RLn10110000021010200X2=RM1A52RN5J=#0AB=9NROP7PGP8f7RPf6RQ/2H,4E'9PKPLn10110000021010200X2=P<O1#0[^;=RR'aP7PGP812AH,4E,9QPKPLn10110000021010200X2==J=N#0P7PGP8f8RS12PH,4E'9PKPLn10110000021010200X2=P<O1#0\O^;=;_9WEA^=MNP;O2PRP9P;P41A<;9B=91G;<1D;?,<<'=RR[1G<91D<;,<9'=1A;?9B=<[RN1A?B9B=;\RAZ;<9P9n2001000000120000000X1=X:=X8=PN^1=^:=^8=P9P2P5P?1G5?RN1D52R5,<?RR'=%7?RM,;3RO%72RK,23RH,@MRT'=PNPRPOPT1>>3RTP?PM1>>MROCYP?PMPOP5PH1>>KRH9XTKEWEV1<?21@MKRTP?PMPOPKPHDUP;CRPT%I21;3K%IA%7A,;3g00]]R2#Q%O2P>1P>;P<%S>CT%t>%s>R2P>1r>3RTg00^I1N>0R0CH,E2RH%M6ROP2P>P0g00_0R51N>CRCCH,E2POP2P@P6P6P1PHP>P0P5Ap>TCCH,E2FoCLCL1h21P9P;1>8:1g9;#0dAf>3<Ceb?b@bAX4>X5>1;391@<;1;3;123?,@;'=[[^4>^5>P9PK%7PP<P?O4b>bCbBb=CdO4b3O2P7PGP8%7;,CD,2B,4E,9AA8G?J,1F,?IPLn10110000021010200#01CDM,2A,4E,9Q%bGREP7PGP7PGP8P9A8GQJRQ,1F,?IRIPLn10110000021010200#01cGQRQ93E<]0P9%0IP41?<9#016;<[RI16<91?;<#0R7[16?;\71`<9P<n2001000000120000000X9>X1>PI^9>^1>P911F;RIA8GSJ,1FRSP<O316ISPGPE%iGRSPSP?f9=8GJPE\G/>Sg00_WRS%59RI%5<R7P4%5;?3<911?;11?<'6R4[11;<11;9'6%5??3;<[RA%5B?3?;\4Aj;<9P9n2001000000120000000W7W6W1PA^77^6I^1SP9PFPBf:=8GJP<O4b3Gkb0b3W0XIGP9O1A38L:P8PLP8p-0P9g00`5RLg00`Rn0110300020000XD8g00`nP:P9ElPL%MG=3EQ/m9b3W0n10110100021110300P<O1bFb0b0W<X2=W0XG>WHo"). Qed.

Lemma asan_hs_code_all : hs_code_okb ASEGS (AP.x_hsort ASAN_B) = true.
Proof.
ltac2:(KReplay.run1 (kr_t_AsanHeapSortB ()) [] "p;2p;1p;3g00>hj23Tg00aJj12Tg001<j20Tg00Kbj31Tg00QGR0g00QgR1'3g00c0g00dX#2'0=101do"). Qed.

Theorem asan_hsort_spec : AsanHeapSort.hsort_spec ASEGS (AP.x_hsort ASAN_B).
Proof.
ltac2:(KReplay.run1 (kr_t_AsanHeapSortB ()) [] "p'0h01Hh11eh21xi001cp;1p;3p;6p;2p;5g00aJj1@Tg00Kbj3?Tg00M]j6;Tg00N9j28Tg00>0j24Tg003@j11Tg004fj13Tg00f=j10Tg005Dj15Tg005dj26Tg006Aj27Tg00f\j2>Tg00g9j3=Tg00hkj5<Tf0R0#0#0p=:%00#0#0#0p=9%00#0#0#0#0#0#0#0#0#0#0#0#0#0#0#0p=2g00c0R1g00dX#@R2g00j]R3g00kCR4g00kiR53?P3P4P3p-0P0g00`5R4g00`RP4n011000003000000X13g00`nP5P0E;P41840b0W2R4g00V0/42dP4g00\X#1R4#1R0#3R5g00UQ#0#:#9#2#2#2#2#2#5'6,72%34%10#1#1#1#3'>R0'4dg00WQ#5,65,72/40eg00lO9=12D<o"). Qed.

Section AsanNodes.
Variable nx0 : nat.
Variable LIMIT : Z. Variable rz : Z.
Variable SINV : AX2.env -> (word -> option byte) -> Prop.
Variable argH : AX2.env -> word -> bool.
Hypothesis argH_high : forall E (a : word), argH E a = true -> AP.CEIL <= bv_unsigned a.
Hypothesis argH_agree : forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a.
Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.
Variable FS0 : Fs.Fs.

Variable VSEGS : list Segment.
Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.

Theorem asan_node_x_sound_XHeapSort : APS.x_stmt ASEGS VSEGS ASAN_B nx0 LIMIT rz SINV argH FS0 AP.XHeapSort.
Proof. eapply APSX.node_x_sound_XHeapSort; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_hsort_spec. Qed.
End AsanNodes.
