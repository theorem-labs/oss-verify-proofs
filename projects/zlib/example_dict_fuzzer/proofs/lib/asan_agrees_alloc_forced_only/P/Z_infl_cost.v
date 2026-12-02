(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_infl_cost () := "C56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01C46Stdlib9micromega5Tauto8BFormulaK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P;Z_infl_cost5acostK46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05K47Corelib7Numbers7BinNums1Z01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5TABLEI47Corelib4Init9Datatypes4bool00K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7LENLENSC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState8CODELENSI46Stdlib9micromega:ZMicromega;ZArithProof00K47Corelib4Init9Datatypes4bool01c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P;Z_infl_cost5lcostC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_sC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7is_modec99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1P;Z_infl_cost;acost_rangeC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z;InflateArms8dispatchI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState4ares00C56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr03C47Corelib4Init9Datatypes7nat_indK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula08I47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2iw00K47Corelib4Init9Datatypes3nat01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState8ivar_refK46Stdlib9micromega:ZMicromega;ZArithProof01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition acost (m : Z) : Z := if m =? TABLE then 3 else if m =? LENLENS then 3 else if m =? CODELENS then 2 else 0.

Lemma acost_range : forall m, 0 <= acost m <= 3.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_infl_cost ()) [] "p'0h07__arithh14__ffh28__varmaph35__with41bi001bh51mp;2p;1p;3p;4p;7g0000j24Tg000Mj1ITg0012j18Tg001Pj1;Tg0025j20Tg002Qj21Tg002lj1?Tg003Lj1=Tg003lj1<Tg004Jj1:Tg004hj19Tg005Sj26Tg0066j2HTg006Xj2GTg0072j2FTg007^j3@Tg0088j3ATg008Wj4BTg009Ij1>Tg00:kj4CTg00;Vj7DTg00<:j7ETg00<^R0f0R1'0p=2g00=<R2f1R3g00=ZP1CCp=5P3g00>AR4g00>`R5P5g00?@R6P1g00?`FDp=3f2R7P4P5P5P6P3P1FEp=7g00@@,41g00AcR5P5P5P2P1g00BCR4#I#8R8P5P2g00BhR9,47P8P5P2g00DMR:,47R;%;4#8R4P0n0100000020000n0100000020000n0100000020000R<#210<8'1P1g00F3R<#?R=%=<R<%<2R>%:2R?%92R@1620RA1628RB'5,3@RC15BB,3@371H@6R6P1P7g00F_RD,G51F17=@5DdAA203CBRDb1b2b3%28R71088'1P1b0RE1439P5P5P5P2P1P8P5P2f3/4:P4P0n0100000020000n0100000020000R:#210:8'1P1PEP;P5P5P5P2P1P4P0n0100000020000R5#21058'1P1P=P<P>P?1624R5,5A,3@155B,3@57@P6PDb1b2b3%241048'1P1b0P=P<P>P?15AA,3@=7@CP6PDb1b2b31000/17P1b0n0110000020000b4n0110000020000b4n0110000020001b4%>1R1#21018'1eX52o"). Qed.

Fixpoint lcost (flush : Z) (k : nat) (w : iw) : Z :=
  match k with
  | O => 0
  | S k' => acost (is_mode (w_s w))
            + match dispatch ivar_ref flush w with
              | ARun _ w' => lcost flush k' w'
              | ALeave _ => 0
              | ARet _ _ => 0
              end
  end.

Lemma lcost_nonneg : forall flush k w, 0 <= lcost flush k w.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_infl_cost ()) [] "p'0h07__arithh14__p1h24__x1h34__ffh48__varmaph55__with61kh71wi001wh82w0i012w0h94__x2h:1ai021ah;1Hh<2H0h=2IHh>5flushh?2rci032rci042w'i051xp;3p;1p;2p;4p;7p;6p;8g00G?j31Tg002lj1LTg003Lj1FTg003lj1^Tg004Jj1TTg004hj1STg005Sj2KTg0066j2ETg006Xj2DTg0072j2CTg007^j3]Tg0088j3VTg008Wj4UTg0025j22Tg00Haj16Tg00JBj15Tg00Kgj1RTg009Ij14Tg000Mj1QTg0012j1JTg002Qj28Tg00MOj3ITg00O4R0j1HTg00PXj2:Tg00Q5j1;Tg00QTj29Tg00R=j3>Tg00Rfj2GTg00SRj3MTg00T2j2@Tg00TPj4NTg001Pj1OTg00Tnj2=Tg00UQj1PTg00V3j3BTg00VVj4\Tg00:kj4[Tg00;Vj7WTg00W7j6XTg00<:j7YTg00W[j8ZTg00<^R1f0R2'2p=0g00=<R3f1R4g00=ZP2C[p=3P4g00>AR5g00>`R6P6g00?@R7P2g00?`FWp=7P4P5P6P6P7P2EXp=?f2R8P5P6P6P7P4P2FYp=Af3R9P5P6P6P7P8P4P2GZp=<g00X?R5g00X^R:A1942#0]7R;X65g00F3R<#LR=%F<R>%^3R?%T3R@%S3RA1K31RB/3B'71EA7R7P2P8g00AcRCg00F_RD'D1C28=]CDdAV314CURDb3b4b51211P2b0g00Z@RC=182#0eX7:%62#5RE#R%4ERE#0g00BCRF#Q#JRG,2E'8g00Z_f5RE;I4%H6P0P6%69#5#4P0P6P3P2f9f7R0;12P1P1n1011050003201021041010120103101':#0P2P0P2O1f:RHf8RI;12#0p-0RJ%;CRK#;,93193K193C5>35>3g00\E'G=M<=P>P31@38P4P?CNP@PA%OF,=3R?,3B,7A%P6R<PA1=3FRF,3B,7ARCf4RK,?A5AAP<AB3F?,3B,7AC<C<P7PDb3b4b5X23X93W1%04R?18?91:89#0[[^23^93^1JP2%6I#5#4RI/2Gf<?1H8PIP4P0O5b0b<X8:X:6P4P2O2P=P>1@34P@PA1?A99AACP<AB3FB,3B,7AC<P7PDb3b4b5X23X1JRD%02/841:41#0[^23^1JRJP2%6E#5#4RE/2GPEPKO3b0X8:P2O1PDPJP2%60#5#4R0/2GP0f6O3b0X8:X?3P4P2O2n1011020003201021001010020103100b:b;%;8=1K2#0eX7:X=;X65P2C\W6X>3o"). Qed.

Lemma lcost_S : forall flush k w, lcost flush (S k) w = acost (is_mode (w_s w)) + match dispatch ivar_ref flush w with ARun _ w' => lcost flush k w' | ALeave _ => 0 | ARet _ _ => 0 end.
Proof.
ltac2:(KReplay.run1 (kr_t_Z_infl_cost ()) [] "p'0h05flushh11kh21wi001ai012rci022w'i032w0i041xp;1p;3p;2g00Haj16Tg00JBj15Tg009Ij10Tg00MOj31Tg00G?j34Tg00PXj22Tg006Xj23Tg00=<R0g00X?g00X^f0R1#6#5#0g00O4g00>`P0g00Z_f2;11f4f3;41g00<^R1P1n1011040003201001021010320101103'2,30W2W1W0o"). Qed.

Definition LCOST_MAX : Z := 63.
Definition lcost_bound_stmt : Prop :=
  forall flush k w, WINV w -> ATY (w_s w) -> ir_have (w_r w) <= 1 -> ir_left (w_r w) <= 1 -> lcost flush k w <= LCOST_MAX.

