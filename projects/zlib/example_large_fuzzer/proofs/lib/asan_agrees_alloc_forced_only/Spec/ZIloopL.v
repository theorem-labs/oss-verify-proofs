(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZApiL ZHarnessL.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZIloopL () := "I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiL3ISLI47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec9ZHarnessL7i_callLC56Stdlib6ZArith6BinInt1Z3eqbc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec7ZIloopL9il_ncallsK47Corelib4Init9Datatypes3nat02K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00K47Corelib4Init9Datatypes4bool01I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec4ZApi4Z_OKK47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z2lec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec7ZIloopL?iloopL_few_stmtK47Corelib7Numbers7BinNums1Z02I47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec6Prelim7zlengthC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiL4NofLI47Corelib4Init5Logic2eq00K47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z2ltI47Corelib5Lists7ListDef6Forall00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiL7il_initC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5ZApiL6ZL_MAXK47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section IloopL.
Variable za : zapiL.

Fixpoint il_ncalls (fuel : nat) (N : Z) (comprc : list Z) (is : ISL za) : nat :=
  match fuel with
  | O => O
  | S f => let '(is', bs, rc) := i_callL za N comprc is true in
           if rc =? Z_OK then S (il_ncalls f N comprc is') else 1%nat
  end.

Lemma il_ncalls_S : forall f N comprc is,
  il_ncalls (S f) N comprc is
  = (let '(is', bs, rc) := i_callL za N comprc is true in if rc =? Z_OK then S (il_ncalls f N comprc is') else 1%nat).
Proof.
ltac2:(KReplay.run1 (kr_t_ZIloopL ()) ["IloopL"] "p'0h01Nh16comprch21fh32isi002bsi013is'i021pi032rci041xp;1p;2p;5p;4g0000j17Tg000Pj16Tg001nR0j22Tg002Nj51Tg0044j25Tg004Qj43Tg0067j10Tg006Vj24Tg0070R1g007OR2%72R3p,2zaR4#6R5P01253P2P1P4f2R4f1R2f0g007mD1P0P5P3P1P2g008MP1g008m,54f7f6f5P2C3#0g00:K#0n0100000020000n2001102000120101100n2001104000120102103,41W3W1W0W2o"). Qed.

Definition iloopL_few_stmt (bound : Z) : Prop :=
  forall (size : Z) (comprc : list Z) (fuel : nat),
    1 <= size <= ZL_MAX -> zlength comprc = NofL size -> Forall (fun b => 0 <= b < 256) comprc ->
    Z.of_nat (il_ncalls fuel (NofL size) comprc (il_init za)) <= bound.

Lemma iloopL_few_mono : forall b1 b2, b1 <= b2 -> iloopL_few_stmt b1 -> iloopL_few_stmt b2.
Proof.
ltac2:(KReplay.run1 (kr_t_ZIloopL ()) ["IloopL"] "h04__x1h14__x2h24__x3h31Hh42H0h52H1h62H2h72H3h82LEh97__arithh:4__ffh;8__varmaph<5__with=1bh>2b1h?2b2h@6comprchA4cstrhB4fuelhC4sizep;2p;1p;3p;4p;7p;8g00:jj20Tg00;Fj1VTg0000j1:Tg00=2j1>Tg00=Pj2@Tg00=kj2TTg00?Nj12Tg00@mj3;Tg00AGj11Tg00Alj2ETg00BHj3DTg00Bij1BTg004Qj43Tg00DKj18Tg00Dkj1UTg0067j1?Tg00EPj27Tg00F9j3=Tg00Fbj2STg00GNj1LTg00Gnj3KTg00HNj29Tg00Hlj4ITg00IJj1HTg00Ihj1GTg00JSj24Tg00K6j1FTg00K[j1JTg00L=j2CTg006Vj2MTg00L_j2NTg00MKj3OTg00Mjj4PTg00N\j4QTg00OGj7ATg00Okj8RTg007OR0f1R1g00POf0R2CQp=6P1g00Q6R3g00QUR4P4g00R5R5P2g00RUFAp=5f3R6P3P4P4P5f2R3P1P2GRp=<1012%V3R7%:0g0070g00S5R8#>/03g00SZ,03'@1T03%265;0g00U;R9/02%18R:#1#1#1#1#1#1#1#>,E2'@X=0=D06f6R;f5R<f4R=P6P3P1P2O6P6%2<P=p,2za#BR>C3#8f9'0P=%2;P<P>C3R<#U%8<,09g00UYR<g00:KR=#?R?#?,70170?170=5=05=0g00VE'S%L<3K%:<P01903P11906CI%H0%G0R<1408R=%F8,40R8'6,5<%J4R4P<140:R:,68,5<P416=:,5<C<C<1C<5P2P3g008MR<g007mR5'M1N23=;<5dAO091CPb:b;b<X00X10X20102310631036[[^00^10^20P2f<f;P;f8#2f7P>C3#8P3f:O5b9bAb4W7W6W5WBW@XC0P7eW3W8X?0X>0o"). Qed.
End IloopL.
