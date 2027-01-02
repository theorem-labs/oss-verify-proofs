
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType Fs State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import RzMustExit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Canon.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_CanonExit () := "C46Stdlib5Lists4List2InC47Corelib4Init5Logic6eq_indC4ELinuxProcessSemantics?LinuxProcessSem3Run9is_prefixC47Corelib4Init9Datatypes8list_indC4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib4Init5Logic6eq_symC46Stdlib5Lists4List8nil_consC47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic7f_equalC47Corelib4Init9Datatypes3appC46Stdlib5Lists4List8map_consI47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02I47Corelib4Init5Logic2eq00K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02I47Corelib4Init5Logic5False00I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2or00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon3evwC47Corelib5Lists7ListDef3mapI47Corelib4Init5Logic2ex00C46Stdlib5Lists4List:in_map_iffK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02C45stdpp9bitvector;definitions7Z_to_bvK4ELinuxProcessSemantics?LinuxProcessSem5State5event02I45stdpp9bitvector;definitions2bv00K47Corelib4Init5Logic2ex01I4ELinuxProcessSemantics?LinuxProcessSem5State5event00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4prod00C47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec9CanonExit:evw_writesC46Stdlib5Lists4List:in_app_iffC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon4evwsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon9ct_eventsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon9ct_chunksC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon7ct_codeK4ELinuxProcessSemantics?LinuxProcessSem5State5event03c99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec9CanonExit;evws_writesI99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon6ctrace00K47Corelib7Numbers7BinNums1Z02C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec6Prelim7zlengthC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon4mkCTK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon7cfg_lenC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon:payload_ofC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon;harness_msgC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon9cfg_callsC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon;call_chunksK99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon6ctrace01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon:file_traceK47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon;msg_too_bigC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon=msg_short_hdrC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon?msg_cfg_overrunC47Corelib4Init9Datatypes6lengthC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3eqbC47Corelib4Init9Datatypes4negbC47Corelib5Lists7ListDef3nthC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon9msg_usageK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon:open_classC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon?msg_cannot_openC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon>msg_read_errorC45stdpp9bitvector;definitions;bv_unsignedc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec9CanonExit?file_trace_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon9ctrace_ofK47Corelib4Init9Datatypes3nat01I99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon6oclass00K99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon6oclass01C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon6canonTK4ELinuxProcessSemantics?LinuxProcessSem5State5event04C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec5Canon:canonT_iffc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec9CanonExit<is_prefix_Inc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec9CanonExit?ct_events_casesC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic3notC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib:RzMustExit7no_killI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01c99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec9CanonExit>ctrace_of_codeC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltK46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC47Corelib4Init5Logic8eq_ind_rC4ELinuxProcessSemanticsEEquivalenceDefinition<HaltsAllowed=in_byte_codesC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib:RzMustExit8exits_inK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula05C5ELinuxProcessSemanticsEEquivalenceDefinition<HaltsAllowed7AnyExit5codesC46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4bool01C4ELinuxProcessSemantics?LinuxProcessSem3Run;init_configI99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit2AS8ShapeAlg8realizes00c99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec9CanonExit>canonT_no_killc99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec9CanonExit?canonT_exits_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit3Lib:RzMustExitErealizes_must_exit_inI4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00I47Corelib7Numbers7BinNums1N00I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType8PhdrInfo00I4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9EntryDraw00I4ELinuxProcessSemantics?LinuxProcessSem5State9ProcInput00".
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma is_prefix_In {A : Type} : forall (l1 l2 : list A) (x : A), is_prefix l1 l2 -> In x l1 -> In x l2.
Proof.
ltac2:(KReplay.run1 (kr_t_CanonExit ()) [] "p'0h02Hph12l2h21xh33Hinh42l1h51Hh61bh71Ah82IHh91ai001ai011lp;1p;3p;2p;6p;5p200R0g0000R1p4p710R2p8P0g000GR3p4p710R4p8P0g000cR5p4p710p8P0g001YR6p4p710p8p1002;p4p70R7P2p8P7P4p8P7p1002ip4p710p8P7P0p8P7p1003Ep4p710p8P7p1003bp4p710p8P7p1004@p4p7210p8P7p1004]p4p710p8P7p1005:p4p7210p8g005WR7j14TP5j31TP1j30Tg0067j15Tg006Wj32Tg0077j33Tg007Qj2:Tg007kj39TP3j66Tg008Ej38TP6j57Tf0R6#4f1R3%43R1f2R5#4R4f3R2f4R8?153f5R9?032f6R:?052[[]2]1W4%52=123%589083g008_R;A0:28P6n010000000W3W0X25X11%42A1953A0:32f7R1?052[[^28]1%48A2:82=1:3A21989013P7f8R7f9R<A2<1:;16f:R=?083]0P2A27:9%57517P;%5=90=8P6n010000000W0f;R;#4f<R>A2>=<A2>3631g009<f=R??3;5A1?=3f>R@A2@25707P6f?R2?3?8f@RAP@fARB?1@9fBRCA2C3:70>[X6AA1A?8g009WA3B2;A0B;@A2CA:90C>P<A3CA>fCRAPBfDR<A2<C7706X2AA3ABBA0AB11:AB39P?P6E6W5P6O1A0C>2A3AB?A0A?1P2P1P?P5P6O438W3P6O1n200100000021000010000W0P9P6E6W5P3P6O2n2001000000120000000W0W1X6=P3P6O2n10110100020020100101P3O1W3W0X29W1W8X44X93P6D7W4X70o"). Qed.

Lemma evw_writes : forall fd bs e, In e (evw fd bs) -> exists f b, e = WriteEv f b.
Proof.
ltac2:(KReplay.run1 (kr_t_CanonExit ()) [] "p'0h01bh11fh21xi001xh31Hh41Ah51Bh61eh71lh81yh92H0h:2_Hh;2bsh<2fdp;1p;2p;3p;4p;5p;6g005Wj1=Tg00:1j2ATg0000j34Tg00;@j49Tg0077j38Tg009<R0j26Tg00;\R1j21Tg00<6j5>Tg00<Uj15Tg00=:j1:Tg00=Xj20Tg00>>j22Tg00?4j1<Tg007Qj2@Tg00?Wj4;Tg000Gj6?Tg00@1R2f1R3f0R438p=3g00@gR5?434p=7%=5f2R6/A39424g005:R7p4p710R8P7p4p7210R7P3\3R9%=6R:P0f3R;f4R<P;P6P3C9744f5R=P<P4O1=8=6f6R>?44;'6X2='1[R?P;P4O1=8<3A4=46'6X2<,1<P=P<P;P6C994<3R@[P=P4O1=8>;f7RA?44<'6X2>,1>\@P<P;P6P3P4D>P3n2001000000120000000X86W7W1W5W4P?^86^7:^19^57^48P4P5P2g00AE#5#5#5R8#5#5#5#:R7/0=%:8R8/04R9'2R:X05P;P6P3O613:;174<'6X25,15P1P5107>/29/3<174='6X25%<7R1%<8R:1234R6,3>X0:'1X11'1P4f8R?,07/29/3>174A'6P0f9R0,071083'2/3A173?f:R?/36X0:,1:X11,11P4f;R9,07108;'2/30P2f<R0,07108<'217=013;6X0:,1:X11,11[X6217<9P1f?,07108A'2/36X0:,1:X11f=,07R1P:f>,07R7108>'21274'3X0:108=R81218,@2C;C;W:P?P4E?W3P3P4O2n2001000000121000000W3X05P3P4O2n2001000000121100000b3b9W3X62W;X<5o"). Qed.

Lemma evws_writes : forall cs e, In e (evws cs) -> exists f b, e = WriteEv f b.
Proof.
ltac2:(KReplay.run1 (kr_t_CanonExit ()) [] "p'0h01Hh11eh22IHh31bh41fh52csh61Ah71ah81li001lh92l'h:2H0h;1ch<2c'h=3cs'i011pp;1p;2p;3p;4p;5g005WR0j18Tg00Ajj2ETg00<Uj14Tg00=:j1@Tg00?4j1=Tg00>>j2CTg0077j37Tg00;\j23Tg0067j1ATg006Wj32Tg00BJj35Tg00Bgj36Tg00CDj4?Tg004]j3>Tg0000j30Tg009WR1j29Tg00D^j4DTg00:1j2;Tg00E=j1<Tg001Yj5BTg00@1R2f1R3f0R4#<30p=1A0234p=:g00@gR5%85R6'ER7#8R8P71143g00AE#4#4#4R9#4#4#4#@#=R:%@9#=R9f3R;1C34R<572X39'3X4:'3R=[^12R>X58%A7R?,14R@g008_f4RA=72<X39,39X4:,3:P4n010000000W0X12f2RB927;,14P0P7f6R0=273,1;A720<X39,39X4:,3:]0^2>P;P=\@^12f5R@=27?,1BA5560A6560P;P4C?W0W2A27B3R?,14P=[^12f9R==27?,10g003Ep4p710R?%84RC%83RDg009<A>;B390;4A0A3;A0A3B'9[REA0;4BA0;43'9A>A;B90A3RF[A0@BAA0@B;'9\FP;PBP3P4CDP3n2001000000120000000X7BW9W8W6PE^7B^9D^8C^6?P4P2f;R?9556A656?';RCA27A;#<R;f8RDP3O51:DC1:D;'9P1f<R19556A6561';,:=A27@A,1=A721<X39,39X4:,3:P4f:R:f=R99556A6569';':f>R99556A6569P?P4C?W0P4O1A270@,1:P@P?P4O2W0P4O1n200100000021000010000b0b:W0W2X=8X<7P3P4O2n10110000020021101100PBP4O2W0X12X2>X58X;7P4DBW5o"). Qed.

Lemma ct_events_cases : forall fs ct e, In e (ct_events fs ct) ->
  (exists f b, e = WriteEv f b) \/ e = ExitEv (Z_to_bv 64 (ct_code ct)) fs.
Proof.
ltac2:(KReplay.run1 (kr_t_CanonExit ()) [] "h01bh11fh21Hh32H0h41Ah51ah61lh72l'h82cth91eh:2fsp;2p;1p;3p;4g00FMj2HTg005Wj1>Tg004]j3=Tg0000j33Tg009WR0j25Tg00D^j4DTg00Gbj19Tg00E=j1:Tg00<Uj18Tg00=:j1<Tg00I7j14Tg00=Xj26Tg00JJj27Tg0067j1GTg006Wj3;Tg00?4j1?Tg00>>j2FTg00;\j21Tg00K@j3CTg007kj3BTg002ij4ATg008Ej3@Tg0077j3ETg00@1R1f1R2f0R333p=2AE123p=0g002;g00L[f2R4/H2,23g003Ep4p710R5%>3R6%>2R7g009<f3R8A=842733f4R9?328A3924'5[R:A3834A3832'5A=9849392R;[f5R<?349A3<48'5\;P8P4P2P3CDP2n2001000000120000000X54W7W6W4P:^54^77^66^45P3P1%98#:R5g00AE#8#8#8R6#8#8#8#<R7%48'6/79%G1R:5;1R;P4P2O51245124;'5P0%99#:,28%49,67/7<=;1:,28%?7R8%<6#?R6f6R;1F23R2'0X06'1X18'1%4<,67/7;R4,09'5P3%9<#:,29f7R5/02X06,16X18,18%4;,67/75R=,0<%9;?C<33BW2P3O1A;14:,29P010=<12<:f8R</02X06,16X18,18%45,67/7<R=,0;'5P310=;f9R=/02X06,16X18,18%4<,67/7=R0,05P1P0P5P3CA3@W2P3O112;:g008_f:R;/02X06,16X18,18%4=,67/7;,0<'5P3n010000000W3P3O1n200100000021000010000W3P3O1n200100000021000011000b2b3W2X91W8W:o"). Qed.

Lemma file_trace_code : forall data,
  ct_code (file_trace data) = 0 \/ ct_code (file_trace data) = 2 \/ ct_code (file_trace data) = AEF_EXIT.
Proof.
  intros data. unfold file_trace. cbv zeta.
  destruct (67108864 <=? zlength data); [right; left; reflexivity|].
  destruct (zlength data <? 6); [right; left; reflexivity|].
  destruct (zlength data <? 6 + cfg_len data); [right; left; reflexivity|].
  destruct (harness_exit (payload_of data)); [right; right; reflexivity|left; reflexivity].
Qed.

Lemma ctrace_of_code : forall argv fs ok,
  ct_code (ctrace_of argv fs ok) = 0 \/ ct_code (ctrace_of argv fs ok) = 2 \/ ct_code (ctrace_of argv fs ok) = AEF_EXIT.
Proof.
  intros argv fs ok. unfold ctrace_of. cbv zeta.
  destruct (negb (Z.of_nat (length argv) =? 2)); [right; left; reflexivity|].
  destruct (if ok then open_class (nth 1 argv []) fs else OCFail) as [| |data];
    [right; left; reflexivity|right; left; reflexivity|apply file_trace_code].
Qed.

Theorem canonT_no_kill : forall argv fs, no_kill (canonT argv fs).
Proof.
ltac2:(KReplay.run1 (kr_t_CanonExit ()) [] "p'0h01bi001bh12okh21fh32H0h44argvh52fsi012fsh62trh71Eh81Hh93Htrh:3Hinh;2Hph<1ei021eh=2f'h>1oh?3sigi033sigi042chi054codei061xp;1p;3p;2p;6p;4g005Wj1;Tg00<Uj16Tg00=:j1>Tg00?4j1=Tg010Gj3<j2DTg011Yj21Tg0000j3@Tg00kkj32Tg00FMj24Tg00;\R0j20Tg012Oj3BTg013ej6ATg015Aj4JTg00>>j2:Tg00I7j19Tg00=Xj28Tg00JJj27Tg009WR1j2ITg000Gj6?Tg016`j2HTg017?j1ETg017Xj1FTg000cj3CTg0077j3GTg00@1R2f1R3f0R43Cp=5AG234p=3g00@g#;#;R5g002;R6%;2R7g00AE#6#6#6R8#6#6#6#>R9#=R:f4R;f3R<f2R=3<11=3=@2<R>g009<A<=34g00\aR?A2;<4,4<,5=X1?'0[R@A2<=4,4=,53X1?,0?A<<=3RA[f5RB?2;4,4;,5<X1?,0?\AAB=34P3n2001000000120000000X67X56X45P@^67^56^45P4f7R5f6R7PBP=O4f8R@?254,45,57X1?,0?P0P?f9RA?2@4,4@,55X1?g008_R5P4f:RCf;RD?2C4'4,5AP2PCf<RE?2D3,4DRF11A@R@P4P7EAA@2@FPEf=R@?2E=RF11CARAP4CJ%>8#=R811EDR71:34RG'3X08'0X2:,0:%9F,89/7E,3A'IP111@ERE/3GX08,08X2:,0:11DCf>RD?2@<#9,89/7@'3P5P411D@/3GX08,08X2:,0:P0P:f?R@/1D/3GX08,08X2:P5P4fAR<f@RC'1/3GX08,08P0P8fB/1<1:=4'3X08P5P4fDR=fC'11:;4'3P2fE/1=P2p-0P4P5P5P5g018on01102000420104100201041002010510120103101X<2R=g019KR<1:B3P4E?P51H54R0b3W7X08P3P4O2n2001000000120106000W3X=:P3P4O2n2001000000120106000W3P4O1A2@D;#9,89/7D,37P2PEP=P<A2C@B#9,89/7@P4E?P5P0b3W7P4O1n200100000021000010000b>b8W;X1?P3P4O2n2001000000121106000b9b8W:%E>eW9X26W?W61D34#FeW5W4o"). Qed.

Theorem canonT_exits_in : forall argv fs, exits_in AnyExit.codes (canonT argv fs).
Proof.
  intros argv fs tr code f HT Hin.
  apply canonT_iff in HT. destruct HT as (ok & Hp).
  pose proof (is_prefix_In _ _ _ Hp Hin) as Hin'.
  destruct (ct_events_cases fs _ _ Hin') as [(f' & b & E)|E]; [discriminate E|].
  injection E as -> _.
  unfold AnyExit.codes. apply in_byte_codes.
  destruct (ctrace_of_code argv fs ok) as [->|[->| ->]]; cbv [AEF_EXIT]; lia.
Qed.

Corollary realizes_canonT_halts : forall segs pc ph sp brk0 mbase rnd lim inp argv fs,
  realizes (run_segments segs inp sp mbase)
    (init_config (run_segments segs inp sp mbase) pc ph sp brk0 mbase rnd lim inp) (canonT argv fs) ->
  must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes (mkImage segs pc ph) lim (mkEntry sp brk0 mbase rnd) inp.
Proof.
  intros segs pc ph sp brk0 mbase rnd lim inp argv fs H.
  exact (realizes_must_exit_in segs AnyExit.codes pc ph sp brk0 mbase rnd lim inp _ H
           (canonT_no_kill argv fs) (canonT_exits_in argv fs)).
Qed.
