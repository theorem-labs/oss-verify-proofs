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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Spec Require Import AsanHandoff.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require HexScanFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg ABase ABytes ACanary ALayout ARep AHeapP AQConst ARepQ ARepInit_kit ARepInit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ARepInit_B () := KReplay.lz_vm "##eWC:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW2AS:MainExport:mfact_find!t=y5AsanW4AImg5asegs!uL|=MainFactsAsan>!sZ$mem_factsK!vj~!vj'5!vj$01!t:~!t:+4zexp01K47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes3nat!t7/!sE7!vT~!vT33!t9~!t924!t9~!t922!xz@!wc35Logic2eq01I!w^;4bool00K!sFA!sf3!t$,0C46Stdlib5Lists4List7existsbI!}G~!}G20!#6G~!#6G&9!#6G$eqb!t<~!t<+8!t<%ok!#7[~<ARepInit_kit9img_chunk!x~=list02I9!tar3Lib5Cells4cell00K!t0~!t0$1C45stdpp9bitvector;definitions7Z_to_bv!}$>N!}FB1!vdB1!}+B2C!sF<andbC5!}0&6ZArith6BinInt1Z3le!sC>add!sC<6of_natC!wB}:cells_size!#4\73and!#3u94True00I!s]<0K!s]=1!uJ~8!uJ%wf!t2x7InitMem:rw_bytes_b!uB~;!uB%!t7$I!#8%&9micromega:ZM!s1';!yR%!tM$!w\4!{Q30K!sr56VarMap1t!x^/!|U60I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'!#:n+!su35eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#C;=!u'%1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#4]<2le!sB<>pow_pos_nonneg!sj>t!#6&<pow!sC<:pow!t'&!y'<:comparison00!sp<7!sL%e!x_E3!sIE7!~{x4Step8rw_!~}$!#=2~cell04!#6H~m?!u>'_recast!uE~!uE%2!#CH~!#CH/E!#8p$eq_of_unsigned'!#?-+!#Hs$7ListDef3mapI!#A<?2bv00!#A_@;bv!t8+!{o<3na!#8SB3!sD@2!{`E5!sIE4!sIE2!#6RH1!#3;<mul!sC=sub!x{~W5ABase4al_V!t5~!t5&<al_space_beg!}ht4Spec8AsanCtrl<K_SPACE_SIZE!uQ~!uQ-ptr_array!uQ~Ctrl6a_nres!uK~W:!#3&'A3ST0!uG~!uG'secC!#H\68eq_ind_r!sD86!sD%!#c+~4ARep9ainstance".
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
  Lemma flags85_init : rw_cells asegs m 0xd5e4d [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 876104) 8 (ZLit 72340172838010881)) F.
    assert (F' : rw_cells asegs m 876104 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1);
                                          C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) by recast F.
    do 5 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Lemma cflags34_init : rw_cells asegs m 0x16a14a [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 1483080) 8 (ZLit 128849084416)) F.
    assert (F' : rw_cells asegs m 1483080 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 30);
                                          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F.
    do 2 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Theorem arep_rt_init : arep_rt L m.
  Proof.
    unfold arep_rt.
    aimg V m HM 0xcfdf8 [C8 (Z_to_bv 64 0x1680a0)] I1.
    aimg V m HM 0xcfe08 [C8 (Z_to_bv 64 0x16a128); C8 (Z_to_bv 64 0xd5df8); C8 (Z_to_bv 64 0xd85f8);
                          C8 (Z_to_bv 64 0xd92e8); C8 (Z_to_bv 64 0xd92f0); C8 (Z_to_bv 64 0xd92e0)] I2.
    aimg V m HM 0xcfe38 [C8 (Z_to_bv 64 0xd1cd0)] I3.
    aimg V m HM 0xd0980 [C8 (Z_to_bv 64 0xd92d9)] I4.
    aimg V m HM 0xd0a70 [C8 (Z_to_bv 64 0x10)] I5.   (* [comment removed for export] *)
    aimg V m HM 0xd1cc8 [C8 (Z_to_bv 64 0xc6150); C8 (Z_to_bv 64 0xc6554)] I6.
    aimg V m HM 0xd92e8 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I7.
    aimg V m HM 0x15a860 [C1 (Z_to_bv 8 0)] I8.
    aimg V m HM 0x15a862 [C1 (Z_to_bv 8 0)] I9.
    aimg V m HM 0x16a0c0 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I10.
    aimg V m HM 0x65b7c8 [C4 (Z_to_bv 64 0)] I11.
    mf V m HM (MCell (ZLit 875960) 8 (ZLit 1099511627776)) F1.
    mf V m HM (MCell (ZLit 875968) 2 (ZLit 16)) F2.
    mf V m HM (MCell (ZLit 875970) 2 (ZLit 2048)) F3.
    mf V m HM (MCell (ZLit 875972) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 876024) 4 (ZLit 4294967295)) F5.
    mf V m HM (MCell (ZLit 876028) 4 (ZLit 256)) F6.
    mf V m HM (MCell (ZLit 876032) 4 (ZLit 1024)) F7.
    mf V m HM (MCell (ZLit 876036) 4 (ZLit 16)) F8.
    mf V m HM (MCell (ZLit 876040) 4 (ZLit 2048)) F9.
    mf V m HM (MCell (ZLit 876068) 4 (ZLit 4096)) F10.
    mf V m HM (MCell (ZLit 876072) 8 (ZLit 816043786240)) F11.
    assert (F11' : rw_cells asegs m 876072 [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)]) by recast F11.
    mf V m HM (MCell (ZLit 886264) 8 (ZLit 2147450880)) F12.
    mf V m HM (MCell (ZLit 884316) 1 (ZLit 1)) F13.
    mf V m HM (MCell (ZLit 884320) 1 (ZLit 1)) F14.
    mf V m HM (MCell (ZLit 884324) 4 (ZLit 0)) F15.
    mf V m HM (MCell (ZLit 889560) 1 (ZLit 1)) F16.
    mf V m HM (MCell (ZLit 889561) 1 (ZLit 1)) F17.
    mf V m HM (MCell (ZLit 889568) 8 (ZLit 140737488355327)) F18.
    mf V m HM (MCell (ZLit 889596) 4 (ZLit 30)) F19.
    mf V m HM (MCell (ZLit 1419361) 1 (ZLit 1)) F20.
    mf V m HM (MCell (ZLit 1474720) 8 (ZLit 4096)) F21.
    mf V m HM (MCell (ZLit 1483080) 8 (ZLit 128849084416)) F22.
    mf V m HM (MCell (ZLit 1483168) 8 (ZLit 18446744073709551615)) F23.
    mf V m HM (MCell (ZLit 6666080) 8 (ZLit 6802272)) F24.
    mf V m HM (MCell (ZLit 6802272) 8 (ZMul (ZLit 4096) (ZV 228))) F25.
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
    mf V m HM (MCell (ZLit 1483304) 8 (ZLit 16843009)) F1.
    assert (F1' : rw_cells asegs m 1483304 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0);
                                           C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F1.
    do 4 apply rw_cells_tl in F1'. apply rw_cells_hd in F1'.
    mf V m HM (MCell (ZLit 1483192) 8 (ZLit 0)) F2.
    aimg V m HM 0xd1b88 [C8 (Z_to_bv 64 0xc6054)] I1.
    split; [exact F1'|]. split; [exact F2| exact I1].
  Qed.

  Theorem arep_rt3_init : arep_rt3 m.
  Proof.
    unfold arep_rt3.
    aimg V m HM 0xd1bb8 [C8 (Z_to_bv 64 0xc5a9c); C8 (Z_to_bv 64 0xc298c)] I1.
    aimg V m HM 0xd1b98 [C8 (Z_to_bv 64 0xcb854)] I2.
    aimg V m HM 0xd1ba0 [C8 (Z_to_bv 64 0xc2758)] I3.
    aimg V m HM 0xd1c78 [C8 (Z_to_bv 64 0xc69dc)] I4.
    aimg V m HM 0xd1b88 [C8 (Z_to_bv 64 0xc6054)] I5.
    mf V m HM (MCell (ZLit 1483128) 8 (ZLit 4294967296)) F1.
    mf V m HM (MCell (ZLit 1483296) 8 (ZLit 72340172838076673)) F2.
    mf V m HM (MCell (ZLit 886272) 4 (ZLit 1)) F3.
    mf V m HM (MCell (ZLit 876120) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 1474712) 4 (ZLit 0)) F5.
    (* [comment removed for export] *)
    aimg V m HM 0xcfdf8 [C8 (Z_to_bv 64 0x1680a0); C8 (Z_to_bv 64 0xd1d08)] I6.
    aimg V m HM 0xd1d08 [C8 (Z_to_bv 64 0x1a093)] I7.
    mf V m HM (MCell (ZLit 1474720) 8 (ZLit 4096)) F6.
    mf V m HM (MCell (ZLit 1483264) 8 (ZLit 1103823372544)) F7.
    mf V m HM (MCell (ZLit 1483288) 8 (ZLit 72339073309605888)) F8.
    (* [comment removed for export] *)
    mf V m HM (MCell (ZLit 6797944) 8 (ZLit 4096)) F10.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|].
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|].
    split; [exact I6|]. split; [exact I7|]. split; [exact F6|]. split; [exact F7|]. split; [exact F8|]. split; [apply premap_canary_any| exact F10].   (* [comment removed for export] *)
  Qed.

  Theorem ainstance_init : ainstance L (ST0 V) m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ARepInit_B ()) [] "#$#bp%1p%2p%3p'2g0000S10g001_S11p,1Vp,1mg003FS12g005<S13g006hS14g008SS15g0091S16Q!s%$g009VS17Q!s%&6Q!s2,!s8+6!sA-6Q17g00:;S18O1O1S19O1!s$%S1:!s1'!s5%;O1S1<!s:/O1O1g00:`S1=Q!s%7g00;?S1>!sk,?!s1,@g00;^S1AQ1Ag00=IS1BQ14Q15!tu'!s%A!u#&CO1S1DO1S1EO1S1FO1S1G!tp/S1HO1S1IO1S1Jg00?4S1KQ!u$:!s%~!s%~!s%~!s%~!s%~!s%~!s%C@O1!s$~!s$~!s$~!s$~!s$ES1LO1O2Q1BQ14g00@_Q!~p%MO1Q!~h&LO1S1NO1O2O2S1O!#456H!sv,PO1S1Q!sT$3S1Rp,2HMg00A=S1Sg00AWS1Tg00B7S1UO2S1Vg00BWS1WQ!s>$C1S1Xg00CMS1Yg00E9S1ZQ1RO1Q12O3Q1UO3dO7g00FgS1[Q!#8\+Q1RO4Q10!s902Q13!u#4!#89-;O1S1\O1S1]O1S1^!v;/Q1@Q1AQ!ui9!s%G7!s51PO1!s$MS1_!vc'`!vc$Q1VQ!vD$Q1XQ1YQ1ZQ1`!v52Q!v02`!v0M7Q!ux%a!tS/!ux$JO3S1b!tR<b!tRBb!tRJ!tX+\!v%3!tT$BQ1JQ!#::YN!sx3!s$'S1cO1S1d!s:-!w8$e!ud<e!udBeO4g00HTS1f!uf05!y,=!uu2!#?@%S1g!u&;hg00JGS1ig00JgS1jg00LIS1kg00MkS1lg00NQS1mQ1GO1S1ng00NoS1oO2O1S1pQ1iQ1jQ1pg00OMS1qQ1jO1O3O3S1r!up9!s%%Tf0g00OmS1sQ!s%-g00PMS1tg00PkS1uf1Q1hO2Q1ug00QHS1vQ!u&$QeS1wg00RES1xQ1r!w6%S1yf0O2O2!sv+i201fi211ai221wi231vi241ni251ci263lo'i273hi'n011200009301211221232!s1%4!s9=412521126127!sA'!s-3pB0120!x\-g00SkS1zg00TFS1{g00TbS1|Q1{Q1{O2g00U=S1}Q1z!s9%Q1}Q1}O4S1~!y,$UYS20!uo$e!w$+g00W=S21Q11!vD%XeS22!v<%!tF&Q1qg00ZLS23O1g00[8S24Q!s3'XS25g00\6S26!s8$\TS27Q!s3&]2S28g00]VS29!s;'^AS2:g00^`S2;Q2;g00_@S2<g00_`S2=Q26g00`KS2>Q26Q1oO2S2?g00`nS2@Q!s<&hO2S2A!uO$aUS2BO7g00b5Q!t6&Q2<O2S2Cg00bWf0f2!ui/cIf0f!xb$!vw&d5!t8%f1O3O4S2Di284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:g00dTS2EQ1o!th$f0i2;7__arith!sI$;g00e0S2F!}C'!#GJ$2G!s6$GO1S2HO2S2Ig00eXS2JQ1oQ2GO2S2KQ!t#%2HO2Q!s?$g00f4S2LQ2G!s<$S2MO2pB1000S2N!s/'O!s^'!sl$PQ!yI$fQS2Q!s^%f1O3pB0000i2<2Ha!z0$<S2RQ!sS$!sd'!t%+pB1!sF$Sf1Q1Sg00g5g00g[!t2'O2Q2KeO1S2TQ2NQ1q!y;$Q!yC&Q25!w_&!y4%Q28!wr,:Q!xx$Q2<Q!xn'h<S2UQ26Q2A!xa'5Q1EO1S2VO2O3Q2@g00h_S2W!sL$!sI$!ua%XQ1nO3S2YO4Q2BO7Q2CQ2D!x9%!x,%!w|%!uX$vQ1hQ2VO2!u`$f0!wt%i2=6__sat1!s6$=i2>!s6%!sF%>!s<%!sg$y!s_$eO;g00iBS2Z!#78$mQ1hQ1r!#9uO!#>\1gO1S2[!#7-8Q1=Q1>O1!sp$oO1O3S2\!#9-:2\!#9-@2\O4Q!#9%=6!#Q]07Q!td9S2]!#8'$g00jeQ1lQ1mQ1DO1S2^!}}$O1Q!#8='S2_!#8;AQ!#860Q1tQ1uf1Q2]O2Q1uQ1vQ2]Q1wQ1xQ2_!tQ$2S2`!#7u1!#7I~!#7I2Q1~Q20!t[$!#6a+Q!#6\$2]Q22!tv%!#6W+!|0]Q2?Q!#5c'2]O2S2a!{UGo!sS$!{M'Q2IQ2OQ2RQ2SQ!}meQ!}h&a!}h-8!#@d$!t{$!}GJ2]!s`,!}L0!}+%!}832`!}8'Q!}3,2]Q2_!}3M!#HH,S2bO1Q1?!sM'7!s%~!s%~!s%%!#9\%cO1S2!#E>'S2eO1!s$QS2f!sKE!s$CS2g!~X%h!#4W;h!#4WAhO4g00lG!xU+b!#3x'n4S2iQ1lQ1nQ2g!#3s2j!#EM%!sI+15Q!uJ$!sN2kf0!}|'kO1eg00oV!}o$kO1S2l!s1$jO1S2mQ1S!|3$6O1Q1i!{U&2eO1S2n!s7&!s/9q!sZ$O3!s$&2Q1W!so'g011US2og0121Q2^O1S2pQ26g012T!s6&qQ2lO4Q2oQ!sA$Q2qQ2mO4O3dO3Q1Sg013>Q1x!tu$O2O9!{{/bQ2k!{{M!#NK1!#9g4r!x6<r!x6BrO4!u2$6!#3v2g013]!uh%4;Q26f2O2f!#44'O4S2s!#49Mg014YS2t!#>`+1IO2S2ug015<!sG%5_S2v!sA$8O2S2wQ!s4&!#C&%2S2xO3O3!sf'QO2S2yO3g016BS2z!#5J&!s+%!t8%uQ2wO3Q!tF0MO2Q!sp%S2{Q2yO3S2|!#5fAi2?4__x1pB012?i2@4__x2!s4$@!v]'W!s+$vg016iS2}Q1Ig017FS2~f0f1!#;Q$QO2Q1vQ1vQ!sG$f0O2!s0$M!sG%S30!uN%31O3pB112?!s+$@f0p,1VQ1NO1S32!s2%LO1S33O2S34!#9:%!tQ'!t'%Q2~g017cS35p,1LQ1cO2Q!s2'dO2!t`8Q33!ta'Q3!sI$S3!w2&37O3e!t2%g019JS38p,1LO1Q37O3S39eQ39Q1z!{M-1v!#V^66Q!#jA2S3:!sO$F!xU$3;!#QP&k!#3%%!t8'!#3&0O4Q1|!t<1!sn&!t?+!#kp'O2S3<!s}31v!t$+g01;9S3=!v5$!t20S3>!t572HO2!sv4I!sc5?!trD7Q1C!u{%!#dE&!t#3g01<e!ux9S3A!t/D6Q2c!w-'B!t/;>Tg01@:S3Cp,1V!sL%!#6N$!sN1AeQ!sI3!#V6+O4S3D!ugG!s+28!tm'EO!y-0O2Q2_O4S3F!s{G!sr$2d!si:G!si@!tH+2Q2kO4S3H!sR7!v]$!sw'IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2g01CKS3PQ26Q37Q26!sy-!{J4f0!#;G13QO4i2A1zpB012Af:!zj+f0O6Q1zQ3>Q3OQ!t-:!{S6f0Q!{G7!t-%Q2FQ!#Rb%7Q3@O1S3RO1S3SO2Q!#RW'!s4%!#Rp$LQ2G!s7$S3T!#RR'3U!s/%!#Qo&Q!sK%!#R?+!#R9$!#R6/!se,!#R6$Q2TQ3UQ!#:37Q!#9kOQ2{!#8C&_!#Fy$!#8s'|Q!#Qd%XQ1mQ3R!z~'!#8T?!#8L$!#8D7Q30!t3$!s1$1!uJ$!#7h0Q!#7L&!#Ga5!sk,!tx%S3V!s4$7!sn$S3WO3g01Ci!xW$V!xW43Q!x3'f:Q3Wf0O6i2B1H!t+$B!y'B!t4$!y+6e!z,5?Q3Nf8!s1$AQ3Mf7!s1$DQ3Lf!sG%FQ3Kf5!s1$GQ3Jf4!s1$HQ3If2f1O4!s$1i2C3ESB!tt$Ci2D2F!w,%Di2E3F8'!s3$Ei2F2F!wL%Fi2G2I7!s2$Gi2H2F6!s2$Hi2I2I5!s2$Ii2J2F!w1%Ji2K2F3!s2$Ki2L2F2!s2$Li2M2F!#VN$Mg01DEp,1L!#5,'p,1mO3eo").
Qed.

  (* [comment removed for export] *)
  Theorem aquar_glob_const_init : aquar_glob_const m.
  Proof.
    unfold aquar_glob_const, AQ_MAX, AQ_MUTEX.
    mf V m HM (MCell (ZLit 873136) 8 (ZLit 268435456)) F1.
    mf V m HM (MCell (ZLit 873144) 8 (ZLit 241591905)) F2.
    mf V m HM (MCell (ZLit 873152) 8 (ZLit 1048576)) F3.
    mf V m HM (MCell (ZLit 873224) 1 (ZLit 0)) F4.
    mf V m HM (MCell (ZLit 873225) 1 (ZLit 0)) F5.
    aimg V m HM 0xd530a [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I6.
    split.
    - apply rw_cells_cons; [exact F1|]. apply rw_cells_cons; [exact F2| exact F3].
    - apply rw_cells_cons; [exact F4|]. apply rw_cells_cons; [exact F5| exact I6].
  Qed.

  Theorem aqcache_glob_init : aqcache L m AQ_GCACHE [] [] 0.
  Proof.
    unfold aqcache, AQ_GCACHE. aimg V m HM 0xd5310 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] IG.
    split; [exact IG| exact Logic.I].
  Qed.

  (* [comment removed for export] *)
  Lemma aia_scan : zscanN TgtO_zlib_uncompress_fuzzer_asan_seg_bytes_003 64 (Z.to_N (AIA_BASE - SEG3)) (Z.to_N AIA_SIZE) = true.   (* [comment removed for export] *)
  Proof. rewrite zscanN_fastE_p04. apply HexScanFast.zscanN_of_I; [vm_cast_no_check (eq_refl true) | vm_compute; reflexivity]. Qed.   (* [comment removed for export] *)

  Theorem aintal_init : aintal false m.
  Proof.
    unfold aintal, AIA_FLAG.
    aimg V m HM 0x168088 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I1.
    split; [exact I1|]. split; [| intros; discriminate].
    mimg V m HM 0xd9800 (0xd9800 + 0x81030) IMG. mwr V m HM (ZLit 835584) 5961720 W.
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
