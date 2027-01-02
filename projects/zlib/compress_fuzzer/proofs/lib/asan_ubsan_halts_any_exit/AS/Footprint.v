(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/jsoncons/fuzz_bigint/proofs/lib/Footprint.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 11 of its 40 lines of code are new or changed and 18 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Footprint () := "c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9Footprint7rg_disjc99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9Footprint5rg_hic99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9Footprint5rg_loC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init5Logic2or02K47Corelib4Init5Logic2or01i99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9Footprint6region00I47Corelib4Init5Logic2or00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9Footprint6coversC45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr03K47Corelib4Init5Logic3and01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes3nat00I47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01c99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit2AS9Footprint5rg_wfK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr07I47Corelib4Init5Logic4True00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Record region : Type := Rg { rg_lo : Z; rg_hi : Z }.

Definition rg_wf (r : region) : Prop :=
  0 <= rg_lo r /\ rg_lo r <= rg_hi r /\ rg_hi r <= 2 ^ 64.

Definition covers (r : region) (a : word) (n : nat) : Prop :=
  rg_lo r <= bv_unsigned a /\ bv_unsigned a + Z.of_nat n <= rg_hi r.

Definition rg_disj (r1 r2 : region) : Prop :=
  rg_hi r1 <= rg_lo r2 \/ rg_hi r2 <= rg_lo r1.

Lemma rg_disj_sym : forall r1 r2, rg_disj r1 r2 -> rg_disj r2 r1.
Proof.
ltac2:(KReplay.run1 (kr_t_Footprint ()) [] "h01Hh12H0h22r1h32r2p;2p;1p;3g0000j23Tg001Kj12Tg002dj11Tg004=j20Tg004Yj35Tg0053j34Tg005MR0f1R1f0R2'3g006if2R3#2R4%11'0%21%13R1'0f3R5,33P2%25R3/01f4R1#1,03R3%21%15R5'0R1;52W0P2O11045A4312W0P2O1n200100000021000010000W1X30W2o"). Qed.

Lemma covers_mono : forall r r' a n,
  covers r a n -> rg_lo r' <= rg_lo r -> rg_hi r <= rg_hi r' -> covers r' a n.
Proof.
ltac2:(KReplay.run1 (kr_t_Footprint ()) [] "h04__x1h14__x2h24__x3h37__arithh44__ffh58__varmaph65__with74__x4h84cstrh91Hh:2H1h;2H2h<2Hhh=2Hlh>1ah?1nh@1rhA2r'p;1p;3p;2p;4p;7p;8g007Cj14Tg007hj1WTg008Fj1HTg008ij3?Tg002dj12Tg00:Cj26Tg004=j20Tg00:mj19Tg00;Mj27Tg001Kj11Tg00;jj1ETg00<Oj1@Tg00<nj2=Tg00=Wj3ATg00>@j2VTg00>lj1UTg00?Lj3RTg00?lj1QTg00@Lj2<Tg00@jj4;Tg00AHj1LTg00Afj1KTg00BQj2:Tg00C4j1>Tg00CYj1GTg00D;j2FTg00D]j2ITg00E7j2JTg00Ecj3DTg00F=j3MTg00F\j4NTg00GNj1CTg00Glj3OTg00HOj4PTg00Hjj4BTg00IUj7STg00J9j8TTg00J]R0f1R1g00K;f0R2CBp=3P1g00KbR3g00LAR4P4g00LaR5P2g00MAFSp=5f3R6P3P4P4P5f2R3P1P2GTp=8g005MR7g00MaR8#4R9#4#4#4#4#4#WR:#Hg00NFA?612g00Nef4R;#2R<16:3R='0%91,7=%1;'0f5R=#2,0<f6R<#1%1='0A?<=;[[P2%2<16:;'016:=%9;'7f7R<#1'0%2<f8R>#2'0f9R?#1R@%1>'0%2?16:>R>'0%9<RA,7>/0@%E<R<g00O@R@/0ARAg00O^R>g00PJRB#@RC#@,=01=0C1=0B5A05A0g00Pi'V%U>3RRB%Q>R>P01<03RCP11<06C;%L0RD%K0RE1:08RF%>8,:0R8'3,5E%G4R4PE1:09RG,38,5EP413FG,5EC8C81FE5R5P2P3g00QURHg00R5RI'I1J23=DHIdAM0@1CNR@b4b5b6X00X10X2010231063RI1036[[^00^10^20P2f<RH#2f:,6:R:f;RJ#2P6P=O5b3b8P<PAPBP>P0PCP1P01<0;P6%C0C;C;PDPE%>9,:0R9/38,5EP4PEAO0FGRG/39,5EP413G8,5EC8C8P5P@b4b5b6X00X10X20X701713/0;1736/0;[\I^00^10^20^70P2%1H%1J%9?P:P3P;O6b3b8CPW<W=W;W:P1P2O2n2001000000121000000W9W?W>XA7W@o"). Qed.

Lemma covers_nowrap : forall r a n,
  rg_wf r -> covers r a n -> bv_unsigned a + Z.of_nat n <= 2 ^ 64.
Proof.
ltac2:(KReplay.run1 (kr_t_Footprint ()) [] "h01Hh12H0h22Hah34__x1h44__x2h54__x3h63Hhih72_Hh83_H0h93_H1h:7__arithh;4__ffh<6__sat0h=6__sat1h>8__varmaph?5__with@1ahA4cstrhB1nhC1rp;1p;2p;3p;4p;7p;8g007Cj17Tg007hj1_Tg008Fj1QTg00RUj1GTg002dj13Tg001Kj11Tg004=j20Tg00Snj1?Tg00TLj2HTg00NeR0j2@Tg008ij3<Tg00:Cj24Tg00:mj15Tg00;Mj22Tg00;jj1VTg00Tij2UTg00UQj2CTg00Umj3TTg00<Oj1ATg00<nj2;Tg00=Wj3=Tg00>@j2PTg00>lj1OTg00?Lj3NTg00?lj1LTg00@Lj2>Tg00@jj4KTg00AHj1ITg00Afj1JTg00BQj29Tg00Glj3FTg00C4j1MTg00CYj1ETg00VQj2RTg00W4j3DTg00D;j2STg00D]j2^Tg00E7j2]Tg00Ecj3\Tg00F=j3WTg00F\j4XTg00Hjj4YTg00IUj7ZTg00J9j8[Tg00O@R1f0R2'0p=6g00J]R3f1R4g00K;P2CYp=8P4g00KbR5g00LAR6P6g00LaR7P2g00MAFZp=:f3R8P5P6P6P7f2R5P4P2G[p=Bg005Mg00MaR9#7R:#7#7#7#7#7R;#_R<#Qg00NF%G5P0%38R=#6%18R>,0=%?:R=%?;R;'HR?,0>'@f4R>?<8514<>%58'2/0?[P2f5#3#6f6R@#3%1@RA'010A?'@P0f7RA#3%1ARB'010B?f8RB?<A@14<B%5A'2/0?[P2f9RA#3%1A'0f:RB#1/0?f;R@?<BAP0f<R0#314<@RC'0%5B,2C%10'014<0%5@'2/0?P2f>R@#3f=R0,4<'014<@%50'2f?#1'0%V@%5@#61U=;1C1=%6;1C1?[[%6=R@g00WWR0AT=;4UW2%6?\0^2@g00O^R@g00PJR0#AR;#A,;31;3;1;305=35=3g00Pi'P%O@3N%L@P31>35P41>38CK%I3%J3R@1939193:5F3R:%M9,93R9'8,:@%E6R6P@1R3==D3<R=,89,:@P618:=,:@CBCB1S@7P2P5g00QUR@g00R5R7'^1]25=\@7dAW314CXb;b>b?X33X43X531224/05108?1258/0?[[^33^43^53P2fD#1fB#5fC,4<P>PAO5b:b<b=bAW0W9P4P2O2n2001000000121000000W1W6W8P4P2O2n2001000000121000000W0W7P4P2O2n2001000000121000000W1WBW@WCo"). Qed.

Lemma covers_disj : forall r1 r2 a1 n1 a2 n2,
  rg_disj r1 r2 -> covers r1 a1 n1 -> covers r2 a2 n2 ->
  bv_unsigned a1 + Z.of_nat n1 <= bv_unsigned a2
  \/ bv_unsigned a2 + Z.of_nat n2 <= bv_unsigned a1.
Proof.
ltac2:(KReplay.run1 (kr_t_Footprint ()) [] "h02H0h14__x1h24__x2h34__x3h44__x4h54__x5h61Hh72H1h82H2h92H3h:2H4h;7__arithh<4__ffh=8__varmaph>5__with?4cstrh@5cstr0hA2a1hB2a2hC2n1hD2n2hE2r1hF2r2p;1p;2p;3p;4p;7p;8g007Cj16Tg007hj1[Tg008Fj1MTg0000j2HTg001Kj14Tg002dj13Tg004=j20Tg008ij37Tg00:Cj21Tg00:mj12Tg00;Mj2=Tg006iR0j2?Tg00;jj1DTg00<Oj1ATg00<nj2<Tg00=Wj3@Tg00>@j2VTg00>lj1UTg00?Lj3RTg00?lj1QTg00@Lj2CTg00GNj1LTg00@jj4>Tg00AHj1KTg00Afj1JTg00C4j1BTg00BQj28Tg00CYj1ITg00Glj3GTg00D;j2NTg00D]j2FTg00E7j2OTg00Ecj3PTg00F=j3ETg00F\j4STg0053j3TTg004Yj3ZTg00Hjj4YTg00IUj7XTg00J9j8WTf2R1f1R2'=f0R3'0p=5g00J]R4P2g00K;P3CYp=;P2g00KbR5g00LAR6P6g00LaR7P3g00MAFXp=:f3R8P5P6P6P7P1P2P3GWp=9g005MR5g00MaR9#6R:#6R;#6#6#6#6#[R<#MR=g00NFR>f5R?f4R@'HP0f6R0#4RA%3?'0%4?%30RB'0f7RC?7?@A7C@811<CRD%20'=RE11<?RF'0%2@=5FD'?[[P3%4C/0Bf8RB?70?RFg00NeRGf9RH#3/0DRI%4H,0ERJA7H0?11<HRK%2B;5D10EK'?[REP3f;RD#3/0KRKf:RL,1<RM%2H'=RNf<RO#4'0RPA7OHBRQPGf=RR#3/0MRM%4R,0NRN11<RRS%2O'=RT11<DRD'0%2L=5DS'?RDP3f?RS#311<O'0ROf@RL#4,0TRT11<LRU%2SRVf>RW,1<RX35RY%2R=5XURX%DSRSg00O@RU/0VRV%DWRZ%2W,0URWg00O^R[g00PJR\#AR]#AR^#A,<41<4^1<4]1<4\5@45@45@4g00Pi'V%U[3RR\%Q[R[P4P41C4@P1%L4R]C>P2P41C4?P8P]C>C>R]%K4R^%J4R_%B:,84R`%B9,84Ra';,:_Rb%I6R6P_1849184:5G4R:184;R;';,:_R9P6P_1;;`,:_P61;:a,:_C9R:C9C91N_7R7P3P1g00QURag00R5R;'F1O31=Pa;dAE4U2CSRUb<b=b>X14X24X34X44X5410@1A521@10?0A58@?[R0[[^14^24^34^44^54P3fDR1#3fER;#4fA,1<RafB#2fC,1<R<P@PBPRO8b;b@b?3TW:W9P2P3O2n2001000000121000000W0W8W7P2P3O2n2001000000121000000W0W6P3O1%3C,0APGPIPJPEP3PGPMPNPDP3PSPVPZPWP\P[P]P^P_P9P6P_PbP6P:C9C9P7PUb<b=b>X14X24X34X44X54A532810?8P0[[^14^24^34^44^54P3%3;%41P<%2LPaP8PHPRO8b;b@b?9ZYXX:TX9OP2P3O2n2001000000121000000X0QX8PX7KP2P3O2n2001000000121000000X0FW6P3O1n200100000021100011000W0XD>XB=WCWAXF5WEo"). Qed.

Definition stack_rg (sp : word) (below above : Z) : region :=
  Rg (bv_unsigned sp - below) (bv_unsigned sp + above).

Definition seg_rg (lo hi : Z) : region := Rg lo hi.

Definition heap_rg (base : word) (cur : Z) : region :=
  Rg (bv_unsigned base) (bv_unsigned base + cur).

Definition layout_wf (rs : list region) : Prop :=
  Forall rg_wf rs /\
  forall i j, (i < j)%nat -> (j < length rs)%nat ->
              rg_disj (nth i rs (Rg 0 0)) (nth j rs (Rg 0 0)).
