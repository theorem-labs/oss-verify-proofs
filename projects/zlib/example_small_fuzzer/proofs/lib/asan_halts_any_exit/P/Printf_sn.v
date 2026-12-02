(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Printf_lib F_printf_iface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Printf_sn () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec6Prelim7zlengthC46Stdlib5Lists4List:length_appC47Corelib4Init9Datatypes6lengthC47Corelib4Init9Datatypes3appI47Corelib4Init9Datatypes4list00C47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addI47Corelib4Init5Logic2eq00C47Corelib4Init5Logic8iff_reflK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init5Logic8eq_ind_rC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses5mkappI47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad1MC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit4Spec5Monad5mbindI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree5itree00I47Corelib4Init9Datatypes4prod00I:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree3Exc3exc00K47Corelib4Init9Datatypes4prod01K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree3Exc3exc02K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree5itree01K:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree3Exc3exc01C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5ITree4bindI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Nodes4node00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Lemma zlength_app : forall {A} (a b : list A), zlength (a ++ b) = zlength a + zlength b.
Proof.
ltac2:(KReplay.run1 (kr_t_Printf_sn ()) [] "h01xh14__x1h24__x2h31Ah47__arithh54__ffh68__varmaph75__with81ah91bh:4cstrh;5cstr0h<1nh=1yp;1p;2p;<p;4p;3p;7p;6p;Bp200R0g0000R1p4p710p8P0g001IR2p4p710p8P0g001hR3p4p710p8P0g002HR4p4p710p8g002ej16TP3j21Tg003Ej2ATg003\R3j10Tg004<R5j24Tg004Yj1Hj39Tg0053j1@Tg005Qj23Tg005kl<;Tg006Pj17Tg0075j2:Tg007Qj1TTg0081j2STg008Oj1RTg008mj4QTg009Kj1NTg009ij1GTg00:Tj28Tg00;7j1ETg00;\j3BTg00<?j4CTg00<jj7DTg00=Nj2?Tg00>0j2FTg00>\j3ITg00?;j4JTg00?mj4KTP4j3<TP2j3LTg00@Xj6MTP1j25Tg00A6lBOTg00A\l<PTg00BAR1f1R2f0R439p=2g00B_R6P6P6P1P1P1g00C>P3P3P3P5g00C^f5R5f4R7f3R8f2R9P2P4MBOp=>P6P1P1P1P3P3P5P7P8P9P2P4M<Pp==%64%62P61192R31194R:'AR;%04R<1189R=#0R>1182#0'4'2X<6%0;R?%03R@%0:RA'4RB'212BBP1P1%H1RCP4X01RDPC1224#@X=1X01P?PBPDPD131<X06P;PBP3P@131@P:PA131AE>E=PBPB131BM<;%7:g00DAR:/:A%7=1::>g00D_R>#T%6>P11S19P2%R1CQ%N1%G1R>g00EKg00EjR=P=g00FJR=P1g00FjRA,81%EA,815B1RAg00GOPACCg00H6FD1?>=P4P9g00HVR=g00I6R>'31F49=9=>dAI1:2CJb5b6b7X11X211442R:/2:^11^21P41158#01157#0O2b4b;b:CKA<924R7,19AL924EM159715921594'4'2eW9W8X30o"). Qed.

Lemma mbind_eq : forall {St A B} (m : M St A) (f : A -> M St B) s a s',
  m s = ITree.Ret (Ok (a, s')) -> mbind m f s = f a s'.
Proof.
ltac2:(KReplay.run1 (kr_t_Printf_sn ()) [] "p'0h01Ah11Bh21Hh32Sth41ai001ah51fh61ih71mh81ri011rh91sh:2s'p;2p;1p;4p;3p;5p;6p200R0g00IVR1p4p710p8P0g00@XR2p4p710R3p8p201R4P1p4p7210R5p8P4g00JhR6p4p7210p8P4P3p8p202R7P5p8P7P6p4p73110p8g00L>R5p4p710P3p8P1j27Tg00MUj20Tg00N5R1j11TP5j22Tg00ONj46Tg00Onj25Tg00QGj34Tg004Yj33Tg00R^j1<Tg00T7j3;Tg00TTj38Tg00U1j59Tg005Qj2:TP2j6>TP6j6=Tf2R6f1R2'7f4R5/76\6f6R3g00VER8f7R9,03R:#1R;'2P5P6O1P3P9P2f0R<C6,5:948;33f8R;,09R:#1R=,28R>P9P;P6P2C6,5:948=f9R=,09#1R:,28P810;=#1R?P:P<P1f:R1,0=f;R:,0=#1,28P<10;1R=#1%<=548P9A;1:<A81:<O2n10110100020010100X8?D9f5R?f3R:P6O233X6>103;#1,28R8P5P6P2O2R2':P?P:O1P<E>P;P9P3P?P5P:E==382eW2W:X45X95W5W7X17X04X30o"). Qed.

Lemma mbind_mbind_eq : forall {St A B C} (m : M St A) (f : A -> M St B) (g : B -> M St C) s a s',
  m s = ITree.Ret (Ok (a, s')) -> mbind (mbind m f) g s = mbind (f a) g s'.
Proof.
ltac2:(KReplay.run1 (kr_t_Printf_sn ()) [] "p'0h01ri001rh11Ah21Bh31Ch41Hh52Sth61ai011ah71fh81gh91ih:1mh;1sh<2s'p;2p;1p;4p;3p;5p;6p200R0g00IVR1p4p710p8P0g00@XR2p4p710R3p8p201R4P1p4p7210R5p8P4g00JhR6p4p7210R7p8P4P3p8p202R3P5p8P3P7p8P3P6p4p73110R7p8p203R8P5p8P8P7p8P1j29Tg00MUj20Tg00N5R1j11Tg00ONj4<Tg00Onj2:Tg00QGj33Tg004Yj38Tg00R^j17Tg00T7j36Tg00TTj35Tg00U1j54Tg005Qj2=TP2j6@TP6j5?j6;Tg00L>j2>Tg00VER6f0R2'>p=2f3R7f2R5'9f5R9/97\7f6R:/97\7f8R;f9R<,0;R=#1R>#2P9P5O1R?P;P<f1R@P2C<,:=936>38f:R>,0<R=#1RA#2RBP<P>P5P@C<,:=936Af;RA,0;R=#1RC#2P610<ARD#1REPCP610>A#1RFPEP2P1f<RG,0Af=RH,0A#1#2P210>GRI#1%7I536P;A6GH2A5GH2O2n10110000020010101X0FD4P1PI10>H#1#2P210<GRI#1RF%7I536f7RIA6AH2A5AH2O2n10110000020010101X0ERHD4P6PEPCP:P7P5O2PHD438X9B10I>#1RB#2RHP610;>#1REPBP9P5P@O2P1PD%2FP2%7=936CP:A6>G2A5>G2O2n10110000020010101X0ED4'=P:P7O1P2E@P>P;PIP>P<P;P:P9D?f4R9P7E;P>P;PIP?P9P@E;58HeW4W<X6:X;:W8W7W:X38X23X14X50o"). Qed.

Ltac msn E := first [ rewrite (mbind_mbind_eq _ _ _ _ _ _ E) | rewrite (mbind_eq _ _ _ _ _ E) ]; cbv beta.

