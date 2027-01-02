(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.X1W.Spec Require Import AsanHandoff.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require HexScanFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg ABase ABytes ACanary ALayout ARep AHeapP AQConst ARepQ ARepInit_kit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.X1W.AsanW Require Import ARepInit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ARepInit_B () := KReplay.lz_vm "##dYC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only2AS:MainExport:mfact_find!t8t5AsanW4AImg5asegs!uBw=MainFactsAsan>!sU$mem_factsK!v[~ort5!v[$01!t5~port4zexp01K47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes3nat!t7/!sE7!vO~!vO-3!t4~!t4,4!t4~!t4,2!xk@!wT35Logic2eq01I!wO;4bool00K!sFA!sf3!t$,0C46Stdlib5Lists4List7existsbI!}-~!}-,0!#5r~ort9!#5r$eqb!t7~port8!t7%ok!#7%y<ARepInit_kit9img_chunk!xj=list02!x4t3Lib5Cells4cell00K!t0~!t0$1C45stdpp9bitvector;definitions7Z_to_bv!|l>N!}2B1!vdB1!|pB2C!sF<andbC5!|t&6ZArith6BinInt1Z3le!sC>add!sC<6of_natC!wB}:cells_size!#4H73and!#3a94True00I!s]<0K!s]=1!uJ~8!uJ%wf!t2x7InitMem:rw_bytes_b!uB~;!uB%!t7$I!#7m&9micromega:ZM!s1';!yR%!tM$!w\4!{Q30K!sr56VarMap1t!x^/!|U60I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'!#:Z+!su35eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#Bp=!u'%1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#4]<2le!sB<>pow_pos_nonneg!sj>t!#6&<pow!sC<:pow!t'&!y'<:comparison00!sp<7!sL%e!x_E3!sIE7!~{x4Step8rw_!~}$!#=2~cell04!#6H~m?!u>'_recast!uE~!uE%2!#CC~!#CC&E!#8k$eq_of_unsigned'!#?%+!#HZ$7ListDef3mapI!#A7?2bv00!#AZ@;bv!t8+!{j<3na!#8NB3!sD@2!{[E5!sIE4!sIE2!#6MH1!#36<mul!sC=sub!xvz5ABase4al_V!t0~se<al_space_beg!t8t4Spec8AsanCtrl<K_SPACE_SIZE!uL~!uL%ptr_array!uL~Ctrl6a_nresC:!#3xrX1W!uJ%:!~r+A3ST0!uF~!uF'secC!#HG68eq_ind_r!sD86!sD%!xHz4ARep9ainstance".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Lemma zscanN_fastE_p04 : forall s fuel base n, zscanN s fuel base n = HexScanFast.gscanN (HexScanFast.byte_zero s) fuel base n.
Proof. intros s fuel. induction fuel as [|f IH]; intros base n; cbn [zscanN HexScanFast.gscanN]; [reflexivity|]. rewrite !IH. reflexivity. Qed.

Section CANSEC1. Context {rc : runConstT}.
Section B.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok asegs V m) asan_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) asan_pure_facts.
  Let L := mkALayout (LV V) w U.

  Lemma arelro_init : arelro m.
  Proof. intros i Hi. unfold ARELRO_LO, ARELRO_HI in Hi. mimg V m HM 0xcc000 0xd1000 IMG. apply IMG. lia. Qed.

  (* [comment removed for export] *)
  Lemma flags85_init : rw_cells asegs m 0xd5e8d [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 876168) 8 (ZLit 72340172838010881)) F.
    assert (F' : rw_cells asegs m 876168 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1);
                                          C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) by recast F.
    do 5 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Lemma cflags34_init : rw_cells asegs m 0x16a18a [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 1483144) 8 (ZLit 128849084416)) F.
    assert (F' : rw_cells asegs m 1483144 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 30);
                                          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F.
    do 2 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Theorem arep_rt_init : arep_rt L m.
  Proof.
    unfold arep_rt.
    aimg V m HM 0xcfe10 [C8 (Z_to_bv 64 0x1680e0)] I1.
    aimg V m HM 0xcfe20 [C8 (Z_to_bv 64 0x16a168); C8 (Z_to_bv 64 0xd5e38); C8 (Z_to_bv 64 0xd8638);
                          C8 (Z_to_bv 64 0xd9328); C8 (Z_to_bv 64 0xd9330); C8 (Z_to_bv 64 0xd9320)] I2.
    aimg V m HM 0xcfe50 [C8 (Z_to_bv 64 0xd1ce8)] I3.
    aimg V m HM 0xd0998 [C8 (Z_to_bv 64 0xd9319)] I4.
    aimg V m HM 0xd0a88 [C8 (Z_to_bv 64 0x10)] I5.   (* [comment removed for export] *)
    aimg V m HM 0xd1ce0 [C8 (Z_to_bv 64 0xc6168); C8 (Z_to_bv 64 0xc656c)] I6.
    aimg V m HM 0xd9328 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I7.
    aimg V m HM 0x15a8a0 [C1 (Z_to_bv 8 0)] I8.
    aimg V m HM 0x15a8a2 [C1 (Z_to_bv 8 0)] I9.
    aimg V m HM 0x16a100 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I10.
    aimg V m HM 0x65b808 [C4 (Z_to_bv 64 0)] I11.
    mf V m HM (MCell (ZLit 876024) 8 (ZLit 1099511627776)) F1.
    mf V m HM (MCell (ZLit 876032) 2 (ZLit 16)) F2.
    mf V m HM (MCell (ZLit 876034) 2 (ZLit 2048)) F3.
    mf V m HM (MCell (ZLit 876036) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 876088) 4 (ZLit 4294967295)) F5.
    mf V m HM (MCell (ZLit 876092) 4 (ZLit 256)) F6.
    mf V m HM (MCell (ZLit 876096) 4 (ZLit 1024)) F7.
    mf V m HM (MCell (ZLit 876100) 4 (ZLit 16)) F8.
    mf V m HM (MCell (ZLit 876104) 4 (ZLit 2048)) F9.
    mf V m HM (MCell (ZLit 876132) 4 (ZLit 4096)) F10.
    mf V m HM (MCell (ZLit 876136) 8 (ZLit 816043786240)) F11.
    assert (F11' : rw_cells asegs m 876136 [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)]) by recast F11.
    mf V m HM (MCell (ZLit 886328) 8 (ZLit 2147450880)) F12.
    mf V m HM (MCell (ZLit 884380) 1 (ZLit 1)) F13.
    mf V m HM (MCell (ZLit 884384) 1 (ZLit 1)) F14.
    mf V m HM (MCell (ZLit 884388) 4 (ZLit 0)) F15.
    mf V m HM (MCell (ZLit 889624) 1 (ZLit 1)) F16.
    mf V m HM (MCell (ZLit 889625) 1 (ZLit 1)) F17.
    mf V m HM (MCell (ZLit 889632) 8 (ZLit 140737488355327)) F18.
    mf V m HM (MCell (ZLit 889660) 4 (ZLit 30)) F19.
    mf V m HM (MCell (ZLit 1419425) 1 (ZLit 1)) F20.
    mf V m HM (MCell (ZLit 1474784) 8 (ZLit 4096)) F21.
    mf V m HM (MCell (ZLit 1483144) 8 (ZLit 128849084416)) F22.
    mf V m HM (MCell (ZLit 1483232) 8 (ZLit 18446744073709551615)) F23.
    mf V m HM (MCell (ZLit 6666144) 8 (ZLit 6802336)) F24.
    mf V m HM (MCell (ZLit 6802336) 8 (ZMul (ZLit 4096) (ZV 228))) F25.
    mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 8)) 4 (ZLit 0)) F26.
    mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 152)) 8 (ZMul (ZLit 4096) (ZV 227))) F27.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|]. split; [exact I6|].
    split; [apply rw_cells_cons; [exact F1| apply rw_cells_cons; [exact F2| apply rw_cells_cons; [exact F3| exact F4]]]|].
    split; [apply rw_cells_cons; [exact F5| apply rw_cells_cons; [exact F6| apply rw_cells_cons; [exact F7| apply rw_cells_cons; [exact F8| exact F9]]]]|].
    split; [apply rw_cells_cons; [exact F10| exact F11']|].
    split; [exact flags85_init|].
    split; [exact F12|]. split; [exact F13|]. split; [exact F14|]. split; [exact F15|].
    split; [apply rw_cells_cons; [exact F16| exact F17]|].
    split; [apply rw_cells_cons; [exact F18| exact I7]|].
    split; [exact F19|].
    split; [apply rw_cells_cons; [exact I8| apply rw_cells_cons; [exact F20| exact I9]]|].
    split; [exact F21|]. split; [exact I10|]. split; [exact F22|]. split; [exact cflags34_init|]. split; [exact F23|].
    split; [exact F24|]. split; [exact F25|]. split; [exact I11|]. split; [exact F26| exact F27].
  Qed.

  Theorem arep_rt2_init : arep_rt2 m.
  Proof.
    unfold arep_rt2.
    mf V m HM (MCell (ZLit 1483368) 8 (ZLit 16843009)) F1.
    assert (F1' : rw_cells asegs m 1483368 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0);
                                           C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F1.
    do 4 apply rw_cells_tl in F1'. apply rw_cells_hd in F1'.
    mf V m HM (MCell (ZLit 1483256) 8 (ZLit 0)) F2.
    aimg V m HM 0xd1ba0 [C8 (Z_to_bv 64 0xc606c)] I1.
    split; [exact F1'|]. split; [exact F2| exact I1].
  Qed.

  Theorem arep_rt3_init : arep_rt3 m.
  Proof.
    unfold arep_rt3.
    aimg V m HM 0xd1bd0 [C8 (Z_to_bv 64 0xc5ab4); C8 (Z_to_bv 64 0xc29a4)] I1.
    aimg V m HM 0xd1bb0 [C8 (Z_to_bv 64 0xcb86c)] I2.
    aimg V m HM 0xd1bb8 [C8 (Z_to_bv 64 0xc2770)] I3.
    aimg V m HM 0xd1c90 [C8 (Z_to_bv 64 0xc69f4)] I4.
    aimg V m HM 0xd1ba0 [C8 (Z_to_bv 64 0xc606c)] I5.
    mf V m HM (MCell (ZLit 1483192) 8 (ZLit 4294967296)) F1.
    mf V m HM (MCell (ZLit 1483360) 8 (ZLit 72340172838076673)) F2.
    mf V m HM (MCell (ZLit 886336) 4 (ZLit 1)) F3.
    mf V m HM (MCell (ZLit 876184) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 1474776) 4 (ZLit 0)) F5.
    (* [comment removed for export] *)
    aimg V m HM 0xcfe10 [C8 (Z_to_bv 64 0x1680e0); C8 (Z_to_bv 64 0xd1d20)] I6.
    aimg V m HM 0xd1d20 [C8 (Z_to_bv 64 0x1a093)] I7.
    mf V m HM (MCell (ZLit 1474784) 8 (ZLit 4096)) F6.
    mf V m HM (MCell (ZLit 1483328) 8 (ZLit 1103823372544)) F7.
    mf V m HM (MCell (ZLit 1483352) 8 (ZLit 72339073309605888)) F8.
    (* [comment removed for export] *)
    mf V m HM (MCell (ZLit 6798008) 8 (ZLit 4096)) F10.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|].
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|].
    split; [exact I6|]. split; [exact I7|]. split; [exact F6|]. split; [exact F7|]. split; [exact F8|]. split; [apply premap_canary_any| exact F10].   (* [comment removed for export] *)
  Qed.

  Theorem ainstance_init : ainstance L (ST0 V) m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ARepInit_B ()) [] "#$#bp%1p%2p%3p'2g0000S10g001ZS11p,1Vp,1mg003<S12g004mS13g006TS14g008:S15g008XS16Q!s%$g009=S17Q!s%<!sO%7!s+/g009bS18O1O1S19O1!s$%S1:!s1'!s7';!s71O1g00:GS1<Q!s%7g00:fS1=!sf,>!s1,?g00;ES1@Q1@g00<kS1AQ14Q15!tr'!s%A!t|&BO1S1CO1S1DO1S1EO1S1F!tp/S1GO1S1HO1S1Ig00>QS1JQ!u$:!s%~!s%~!s%~!s%~!s%~!s%~!s%C?O1!s$~!s$~!s$~!s$~!s$ES1KO1O2Q1AQ14g00@7Q!~p%LO1Q!~h&KO1S1MO1O2O2S1N!#456G!sv,OO1S1P!sT$3S1Qp,2HMg00@US1Rg00@oS1Sg00AOS1TO2S1Ug00AoS1VQ!s>$BIS1Wg00BeS1Xg00DLS1YQ1QO1Q12O3Q1TO3dO7g00F5S1ZQ!#8Y+Q1QO4Q10!s902Q13!u#47!#66<7Q!#7}&S1[!s/'\O1S1]O1S1^O1S1_!v_/Q1?Q1@Q!v59!s%G!t[2OO1!s$MS1`!w/'a!w/$Q1UQ!vh$Q1WQ1XQ1YQ1a!vY2Q!vT2a!vTM7Q!ux%b!tS/!ux$IO3S1c!tR<c!tRBc!tRJ!tX+]!v%3!tT$AQ1IQ!#:^YM!sx3!s$'S1dO1S1e!s:-!w8$f!ud<f!udBfO4g00G]S1g!uf0!zb87Q1\!ta5hg00IKS1ig00IkS1jg00KMS1kg00LoS1lg00MUS1mQ1FO1S1ng00N3S1oO2O1S1pQ1iQ1jQ1pg00NQS1qQ1jO1O3O3S1r!uO9!s%%Sf0g00O1S1sQ!s%-g00OQS1tg00OoS1uf1Q1hO2Q1ug00PLS1vQ!u&$PiS1wg00QIS1xQ1r!vm%S1yf0O2O2!sv+i201fi211ai221wi231vi241ni251ci263lo'i273hi'n011200009301211221232!s1%4!s9=412521126127!sA'!s-3pB0120!x;-g00RoS1zg00SJS1{g00SfS1|Q1{Q1{O2g00TAS1}Q1z!s9%Q1}Q1}O4S1~!xd$T]S20!uo$e!w$+g00VAS21Q11!vD%WiS22!v<%!tF&Q1qg00YPS23O1g00Z<S24Q!s3'\S25g00[:S26!s8$[XS27Q!s3&\6S28g00\ZS29!s;']ES2:g00]dS2;Q2;g00^DS2<g00^dS2=Q26g00_OS2>Q26Q1oO2S2?g00`2S2@Q!s<&hO2S2A!uO$`YS2BO7g00a9Q!t6&Q2<O2S2Cg00a[f0f2!ui/bMf0f!xb$!vw&c9!t8%f1O3O4S2Di284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:g00cXS2EQ1o!th$f0i2;7__arith!sI$;g00d4S2F!|z'!#GM$2G!s6$FO1S2HO2S2Ig00d\S2JQ1oQ2GO2S2KQ!t#%2HO2Q!s?$g00e8S2LQ2G!s<$S2MO2pB1000S2N!s/'O!s^'!sl$PQ!yI$eUS2Q!s^%f1O3pB0000i2<2Ha!z0$<S2RQ!sS$!sd'!t%+pB1!sF$Sf1Q1Rg00f9g00f_!t2'O2Q2KeO1S2TQ2NQ1q!y;$Q!yC&Q25!w_&!y4%Q28!wr,:Q!xx$Q2<Q!xn'g@S2UQ26Q2A!xa'5Q1DO1S2VO2O3Q2@g00gcS2W!sL$!sI$!ua%XQ1nO3S2YO4Q2BO7Q2CQ2D!x9%!x,%!w|%!uX$vQ1hQ2VO2!u`$f0!wt%i2=6__sat1!s6$=i2>!s6%!sF%>!s<%!sg$y!s_$eO;g00hFS2!#6o%mQ1hQ1r!#9TO!#6~-7Q1[O1S2[!#7$2!s$%Q1<Q1=O1!sp$oO1O3S2\!#8e:2\!#8e@2\O4Q!#8`=6!#QZ,!s/$!td9S2]!#8'$g00iiQ1lQ1mQ1CO1S2^!}}$O1Q!#8='S2_!#8;AQ!#860Q1tQ1uf1Q2]O2Q1uQ1vQ2]Q1wQ1xQ2!#AP$2S2`!#7u1!#7I~!#7I2Q1~Q20!t[$!#6a+Q!#6\$2]Q22!tv%!#6W+!|0]Q2?Q!#5c'2]O2S2a!{UGo!sS$!{M'Q2IQ2OQ2RQ2SQ!}meQ!}h&a!}h-8!#@C$!t{$!}GJ2]!s`,!}L0!}+%!}832`!}8'Q!}3,2]Q2_!}3M!#H#,S2bO1Q1>!sM'7!s%~!s%~!s%%!#9\%cO1S2d!uX,eO1!s$QS2f!sKE!s$CS2g!~X%h!#4W;h!#4WAhO4g00kK!xU+b!#3x'm8S2!#3{$nQ2g!#3s2j!#EM%!sI+15Q!uJ$!sN2kf0!}|'kO1eg00nZ!}o$kO1S2l!s1$jO1S2mQ1R!|3$6O1Q1i!{U&2eO1S2n!s7&!s/9q!sZ$O3!s$&2Q1V!so'g010TS2og0110Q2^O1S2pQ26g011S!s6&qQ2lO4Q2oQ!sA$Q2qQ2mO4O3dO3Q1Rg012=Q1x!tu$O2O9!{{/bQ2k!{{M!#N&1!#9g4r!x6<r!x6BrO4!u2$6!#3v2g012\!uh%3:Q26f2O2f!#44'O4S2s!#49Mg013XS2t!#>`+1HO2S2ug014;!sG%4^S2v!sA$8O2S2wQ!s4&!#C&%2S2xO3O3!sf'PO2S2yO3g015AS2z!#5J&!s+%!t8%uQ2wO3Q!tF0LO2Q!sp%S2{Q2yO3S2|!#5fAi2?4__x1pB012?i2@4__x2!s4$@!v]'V!s+$vg015hS2}Q1Hg016ES2~f0f1!#;Q$PO2Q1vQ1vQ!sG$f0O2!s0$L!sG%S30!uN%31O3pB112?!s+$@f0p,1VQ1MO1S32!s2%KO1S33O2S34!#9:%!tQ'!t'%Q2~g016bS35p,1LQ1dO2Q!s2'eO2!t`8Q33!ta'Q3!sI$S3!w2&37O3e!t2%g018DS38p,1LO1Q37O3S39eQ39Q1z!{M-1v!#V=66Q!#jD2S3:!sO$E!xU$3;!#QP&k!#3%%!t8'!#3&0O4Q1|!t<1!sn&!t?+!#kp'O2S3<!s}31v!t$+g019nS3=!v5$!t20S3>!t572HO2!sv4H!sc5?!trD7Q1B!u{%@!tz'!t#2g01;Z!ux9S3A!t/D6Q2c!w-'B!t/;=Dg01>jS3Cp,1V!sL%!#6N$!sN1@TQ!sI3!#V6+O4S3D!ugG!s+28!tm'EO!y-0O2Q2_O4S3F!s{G!sr$!#<K+!si2G!si@!tH+2Q2kO4S3H!sR7!v]$!sw'IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2g01B:S3PQ26Q37Q26!sy-!{J4f0!#;G13QO4i2A1zpB012Af:!zj+f0O6Q1zQ3>Q3OQ!t-:!{S6f0Q!{G7!t-%Q2FQ!#Rb%7Q3@O1S3RO1S3SO2Q!#RW'!s4%!#Rp$LQ2G!s7$S3T!#RR'3U!s/%!#Qo&Q!sK%!#R?+!#R9$!#R6/!se,!#R6$Q2TQ3UQ!#:37Q!#9kOQ2{!#8C&`!#Fy$!#8s'|Q!#Qd%XQ1mQ3R!z~'!#8T?!#8L$!#8D7Q30!t3$!s1$1!uJ$!#7h0Q!#7L&!#Ga5!sk,!tx%S3V!s4$7!sn$S3WO3g01BX!xW$V!xW43Q!x3'f:Q3Wf0O6i2B1H!t+$B!y'B!t4$!y+6e!z,5?Q3Nf8!s1$AQ3Mf7!s1$DQ3Lf!sG%FQ3Kf5!s1$GQ3Jf4!s1$HQ3If2f1O4!s$1i2C3ESB!tt$Ci2D2F!w,%Di2E3F8'!s3$Ei2F2F!wL%Fi2G2I7!s2$Gi2H2F6!s2$Hi2I2I5!s2$Ii2J2F!w1%Ji2K2F3!s2$Ki2L2F2!s2$Li2M2F!#VN$Mg01C4p,1L!#5,'p,1mO3eo").
Qed.

  (* [comment removed for export] *)
  Theorem aquar_glob_const_init : aquar_glob_const m.
  Proof.
    unfold aquar_glob_const, AQ_MAX, AQ_MUTEX.
    mf V m HM (MCell (ZLit 873200) 8 (ZLit 268435456)) F1.
    mf V m HM (MCell (ZLit 873208) 8 (ZLit 241591905)) F2.
    mf V m HM (MCell (ZLit 873216) 8 (ZLit 1048576)) F3.
    mf V m HM (MCell (ZLit 873288) 1 (ZLit 0)) F4.
    mf V m HM (MCell (ZLit 873289) 1 (ZLit 0)) F5.
    aimg V m HM 0xd534a [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I6.
    split.
    - apply rw_cells_cons; [exact F1|]. apply rw_cells_cons; [exact F2| exact F3].
    - apply rw_cells_cons; [exact F4|]. apply rw_cells_cons; [exact F5| exact I6].
  Qed.

  Theorem aqcache_glob_init : aqcache L m AQ_GCACHE [] [] 0.
  Proof.
    unfold aqcache, AQ_GCACHE. aimg V m HM 0xd5350 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] IG.
    split; [exact IG| exact Logic.I].
  Qed.

  (* [comment removed for export] *)
  Lemma aia_scan : zscanN Tgt_zlib_uncompress_fuzzer_asan_seg_bytes_003 64 (Z.to_N (AIA_BASE - SEG3)) (Z.to_N AIA_SIZE) = true.   (* [comment removed for export] *)
  Proof. rewrite zscanN_fastE_p04. apply HexScanFast.zscanN_of_I; [vm_cast_no_check (eq_refl true) | vm_compute; reflexivity]. Qed.   (* [comment removed for export] *)

  Theorem aintal_init : aintal false m.
  Proof.
    unfold aintal, AIA_FLAG.
    aimg V m HM 0x1680c8 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I1.
    split; [exact I1|]. split; [| intros; discriminate].
    mimg V m HM 0xd9840 (0xd9840 + 0x81030) IMG. mwr V m HM (ZLit 835584) 5961784 W.
    (* [comment removed for export] *)
    assert (EQN : Z.of_N (Z.to_N AIA_SIZE) = AIA_SIZE) by (apply Z2N.id; unfold AIA_SIZE; lia).
    pose proof (img_zero_stk (Z.to_N (AIA_BASE - SEG3)) (Z.to_N AIA_SIZE) m AIA_BASE aia_scan) as K. rewrite EQN in K.
    apply K.
    - unfold AIA_BASE, SEG3. reflexivity.
    - unfold AIA_BASE, AIA_SIZE. lia.
    - intros i Hi. apply IMG. unfold AIA_BASE, AIA_SIZE in Hi. lia.
    - eapply wr_at_sub; [exact W| unfold AIA_BASE; lia| unfold AIA_BASE; lia| unfold AIA_BASE, AIA_SIZE; lia].
  Qed.
End B.
End CANSEC1.
(* [comment removed for export] *)
