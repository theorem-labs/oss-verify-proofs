(* reloc-zl14c 3f9bfc7659b410b5c867cfe5bbc5c158 *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.AsanCtrl OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.AsanEmbed OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.X2W.Spec.AsanHandoff.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require HexScanFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AS Require Import MainExport MainFactsAsan.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ABase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ABytes OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ACanary OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ALayout OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARep OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AHeapP OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.AQConst OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARepQ OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW.ARepInit_kit OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.X2W.AsanW.ARepInit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ARepInit_B () := KReplay.lz_vm "##euC:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW2AS:MainExport:mfact_find!t>z5AsanW4AImg5asegs!uN}=MainFactsAsan>!sZ$mem_factsK!vm~!vm+5!vm$01!t;~!t;,4zexp01K47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes3nat!t7/!sE7!vU~!vU43!t:~!t:34!t:~!t:32!x}@!wf35Logic2eq01I!wa;4bool00K!sFA!sf3!t$,0C46Stdlib5Lists4List7existsbI!}L~!}L30!#6P~!#6P'9!#6P$eqb!t=~!t=,8!t=%ok!#7e~W<ARepInit_kit9img_chunk!y&=list02I9!tbs3Lib5Cells4cell00K!t1~!t1%1C45stdpp9bitvector;definitions7Z_to_bv!}->N!}LB1!vfB1!}2B2C!sF<andbC5!}6&6ZArith6BinInt1Z3le!sC>add!sC<6of_natC!wC~:cells_size!#4c73and!#3|94True00I!s]<0K!s]=1!uK~s8!uK%wf!t3y7InitMem:rw_bytes_b!uD~s;!uD%!t8$I!#83&9micromega:ZM!s1';!yV%!tN$!w_4!{U30K!sr56VarMap1t!xa/!|Y60I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'!#:x+!su35eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#CH=!u'%1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#4a<2le!sB<>pow_pos_nonneg!sj>t!#6-<pow!sC<:pow!t'&!y'<:comparison00!sp<7!sL%e!x_E3!sIE7!~|y4Step8rw_!~~$!#=8~!#=8$4!#6L~em?!u@'_recast!uG~!uG&2!#CS~!#CS0E!#8v$eq_of_unsigned'!#?7+!#I&$7ListDef3mapI!#AE?2bv00!#Ah@;bv!t8+!{t<3na!#8XB3!sD@2!{eE5!sIE4!sIE2!#6WH1!#3@<mul!sC=sub!x|~nW5ABase4al_V!t6~!t6'<al_space_beg!}mu4Spec8AsanCtrl<K_SPACE_SIZE!uS~!uS/ptr_array!uS~!uS$6a_nre!#_4u3X2!uL&:!#3/'A3ST0!uH~!uH+secC!#Hj68eq_ind_r!sD86!sD%!#cH~W4ARep9ainstance".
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
  Lemma flags85_init : rw_cells asegs m 0xd61cd [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 877000) 8 (ZLit 72340172838010881)) F.
    assert (F' : rw_cells asegs m 877000 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1);
                                          C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) by recast F.
    do 5 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Lemma cflags34_init : rw_cells asegs m 0x16a4ca [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 1483976) 8 (ZLit 128849084416)) F.
    assert (F' : rw_cells asegs m 1483976 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 30);
                                          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F.
    do 2 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Theorem arep_rt_init : arep_rt L m.
  Proof.
    unfold arep_rt.
    aimg V m HM 0xd0158 [C8 (Z_to_bv 64 0x168420)] I1.
    aimg V m HM 0xd0168 [C8 (Z_to_bv 64 0x16a4a8); C8 (Z_to_bv 64 0xd6178); C8 (Z_to_bv 64 0xd8978);
                          C8 (Z_to_bv 64 0xd9668); C8 (Z_to_bv 64 0xd9670); C8 (Z_to_bv 64 0xd9660)] I2.
    aimg V m HM 0xd0198 [C8 (Z_to_bv 64 0xd2030)] I3.
    aimg V m HM 0xd0ce0 [C8 (Z_to_bv 64 0xd9659)] I4.
    aimg V m HM 0xd0dd0 [C8 (Z_to_bv 64 0x10)] I5.   (* [comment removed for export] *)
    aimg V m HM 0xd2028 [C8 (Z_to_bv 64 0xc64b0); C8 (Z_to_bv 64 0xc68b4)] I6.
    aimg V m HM 0xd9668 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I7.
    aimg V m HM 0x15abe0 [C1 (Z_to_bv 8 0)] I8.
    aimg V m HM 0x15abe2 [C1 (Z_to_bv 8 0)] I9.
    aimg V m HM 0x16a440 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I10.
    aimg V m HM 0x65bb48 [C4 (Z_to_bv 64 0)] I11.
    mf V m HM (MCell (ZLit 876856) 8 (ZLit 1099511627776)) F1.
    mf V m HM (MCell (ZLit 876864) 2 (ZLit 16)) F2.
    mf V m HM (MCell (ZLit 876866) 2 (ZLit 2048)) F3.
    mf V m HM (MCell (ZLit 876868) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 876920) 4 (ZLit 4294967295)) F5.
    mf V m HM (MCell (ZLit 876924) 4 (ZLit 256)) F6.
    mf V m HM (MCell (ZLit 876928) 4 (ZLit 1024)) F7.
    mf V m HM (MCell (ZLit 876932) 4 (ZLit 16)) F8.
    mf V m HM (MCell (ZLit 876936) 4 (ZLit 2048)) F9.
    mf V m HM (MCell (ZLit 876964) 4 (ZLit 4096)) F10.
    mf V m HM (MCell (ZLit 876968) 8 (ZLit 816043786240)) F11.
    assert (F11' : rw_cells asegs m 876968 [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)]) by recast F11.
    mf V m HM (MCell (ZLit 887160) 8 (ZLit 2147450880)) F12.
    mf V m HM (MCell (ZLit 885212) 1 (ZLit 1)) F13.
    mf V m HM (MCell (ZLit 885216) 1 (ZLit 1)) F14.
    mf V m HM (MCell (ZLit 885220) 4 (ZLit 0)) F15.
    mf V m HM (MCell (ZLit 890456) 1 (ZLit 1)) F16.
    mf V m HM (MCell (ZLit 890457) 1 (ZLit 1)) F17.
    mf V m HM (MCell (ZLit 890464) 8 (ZLit 140737488355327)) F18.
    mf V m HM (MCell (ZLit 890492) 4 (ZLit 30)) F19.
    mf V m HM (MCell (ZLit 1420257) 1 (ZLit 1)) F20.
    mf V m HM (MCell (ZLit 1475616) 8 (ZLit 4096)) F21.
    mf V m HM (MCell (ZLit 1483976) 8 (ZLit 128849084416)) F22.
    mf V m HM (MCell (ZLit 1484064) 8 (ZLit 18446744073709551615)) F23.
    mf V m HM (MCell (ZLit 6666976) 8 (ZLit 6803168)) F24.
    mf V m HM (MCell (ZLit 6803168) 8 (ZMul (ZLit 4096) (ZV 228))) F25.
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
    mf V m HM (MCell (ZLit 1484200) 8 (ZLit 16843009)) F1.
    assert (F1' : rw_cells asegs m 1484200 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0);
                                           C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F1.
    do 4 apply rw_cells_tl in F1'. apply rw_cells_hd in F1'.
    mf V m HM (MCell (ZLit 1484088) 8 (ZLit 0)) F2.
    aimg V m HM 0xd1ee8 [C8 (Z_to_bv 64 0xc63b4)] I1.
    split; [exact F1'|]. split; [exact F2| exact I1].
  Qed.

  Theorem arep_rt3_init : arep_rt3 m.
  Proof.
    unfold arep_rt3.
    aimg V m HM 0xd1f18 [C8 (Z_to_bv 64 0xc5dfc); C8 (Z_to_bv 64 0xc2cec)] I1.
    aimg V m HM 0xd1ef8 [C8 (Z_to_bv 64 0xcbbb4)] I2.
    aimg V m HM 0xd1f00 [C8 (Z_to_bv 64 0xc2ab8)] I3.
    aimg V m HM 0xd1fd8 [C8 (Z_to_bv 64 0xc6d3c)] I4.
    aimg V m HM 0xd1ee8 [C8 (Z_to_bv 64 0xc63b4)] I5.
    mf V m HM (MCell (ZLit 1484024) 8 (ZLit 4294967296)) F1.
    mf V m HM (MCell (ZLit 1484192) 8 (ZLit 72340172838076673)) F2.
    mf V m HM (MCell (ZLit 887168) 4 (ZLit 1)) F3.
    mf V m HM (MCell (ZLit 877016) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 1475608) 4 (ZLit 0)) F5.
    (* [comment removed for export] *)
    aimg V m HM 0xd0158 [C8 (Z_to_bv 64 0x168420); C8 (Z_to_bv 64 0xd2068)] I6.
    aimg V m HM 0xd2068 [C8 (Z_to_bv 64 0x1a078)] I7.
    mf V m HM (MCell (ZLit 1475616) 8 (ZLit 4096)) F6.
    mf V m HM (MCell (ZLit 1484160) 8 (ZLit 1103823372544)) F7.
    mf V m HM (MCell (ZLit 1484184) 8 (ZLit 72339073309605888)) F8.
    (* [comment removed for export] *)
    mf V m HM (MCell (ZLit 6798840) 8 (ZLit 4096)) F10.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|].
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|].
    split; [exact I6|]. split; [exact I7|]. split; [exact F6|]. split; [exact F7|]. split; [exact F8|]. split; [apply premap_canary_any| exact F10].   (* [comment removed for export] *)
  Qed.

  Theorem ainstance_init : ainstance L (ST0 V) m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ARepInit_B ()) [] "#$#Sp%1p%2p%3p'2g0000S10g001`S11p,1Vp,1mg003HS12g005?S13g006lS14g008XS15g0096S16Q!s%$g009[S17Q!s%&!s=%!s22!s+3g00:@S18O1O1S19O1!s$,S1:!s/';O1S1<O1S1=!sH/O1O1g00:eS1>Q!s%7g00;DS1?!sy,@!s1,Ag00;cS1BQ1Bg00=OS1CQ14Q15!t~'!s%A!u&&DO1S1EO1S1FO1S1GO1S1H!tp/S1IO1S1JO1S1Kg00?;S1LQ!u$:!s%~!s%~!s%~!s%~!s%~!s%~!s%CAO1!s$~!s$~!s$~!s$~!s$ES1MO1O2Q1CQ14g00@gQ!~p%NO1Q!~h&MO1S1OO1O2O2S1P!#456I!sv,QO1S1R!sT$3S1Sp,2HMg00AES1Tg00A_S1Ug00B?S1VO2S1Wg00B_S1XQ!s>$C9S1Yg00CUS1Zg00EBS1[Q1SO1Q12O3Q1VO3dO7g00G1S1\Q!#8_+Q1SO4Q10!s902Q13!u#4!#8B-<O1S1]O1S1^O1S1_!v;/Q1AQ1BQ!ui9!s%G7!s51QO1!s$MS1`!vc'a!vc$Q1WQ!vD$Q1YQ1ZQ1[Q1a!v52Q!v02a!v0M7Q!ux%b!tS/!ux$KO3S1c!tR<c!tRBc!tRJ!tX+]!v%3!tT$CQ1KQ!#::YO!sx3!s$'S1dO1S1e!s:-!w8$f!ud<f!udBfO4g00H_S1g!uf05!y,:7Q1;!tf7hg00JSS1ig00K3S1jg00LVS1kg00N9S1lg00N_S1mQ1HO1S1ng00O=S1oO2O1S1pQ1iQ1jQ1pg00O[S1qQ1jO1O3O3S1r!uT9!s%%Uf0g00P;S1sQ!s%-g00P[S1tg00Q9S1uf1Q1hO2Q1ug00QVS1vQ!u&$R3S1wg00RSS1xQ1r!vr%S1yf0O2O2!sv+i201fi211ai221wi231vi241ni251ci263lo'i273hi'n011200009301211221232!s1%4!s9=412521126127!sA'!s-3pB0120!x@-g00T:S1zg00TUS1{g00U1S1|Q1{Q1{O2g00ULS1}Q1z!s9%Q1}Q1}O4S1~!xi$UhS20!uo$e!w$+g00WMS21Q11!vD%Y6S22!v<%!tF&Q1qg00Z^S23O1g00[JS24Q!s3'jS25g00\HS26!s8$\fS27Q!s3&]DS28g00]hS29!s;'^SS2:g00_2S2;Q2;g00_RS2<g00`2S2=Q26g00`]S2>Q26Q1oO2S2?g00a@S2@Q!s<&hO2S2A!uO$agS2BO7g00bGQ!t6&Q2<O2S2Cg00bif0f2!ui/c[f0f!xb$!vw&dG!t8%f1O3O4S2Di284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:g00dfS2EQ1o!th$f0i2;7__arith!sI$;g00eBS2F!}#'!#G-$2G!s6$HO1S2HO2S2Ig00ejS2JQ1oQ2GO2S2KQ!t#%2HO2Q!s?$g00fFS2LQ2G!s<$S2MO2pB1000S2N!s/'O!s^'!sl$PQ!yI$fcS2Q!s^%f1O3pB0000i2<2Ha!z0$<S2RQ!sS$!sd'!t%+pB1!sF$Sf1Q1Tg00gGg00gm!t2'O2Q2KeO1S2TQ2NQ1q!y;$Q!yC&Q25!w_&!y4%Q28!wr,:Q!xx$Q2<Q!xn'hNS2UQ26Q2A!xa'5Q1FO1S2VO2O3Q2@g00i1S2W!sL$!sI$!ua%XQ1nO3S2YO4Q2BO7Q2CQ2D!x9%!x,%!w|%!uX$vQ1hQ2VO2!u`$f0!wt%i2=6__sat1!s6$=i2>!s6%!sF%>!s<%!sg$y!s_$eO;g00iTS2Z!#6t$mQ1hQ1r!#9YO!#;6'!#OS':O1S2[!#7,4!s$%Q1>Q1?O1!su$oO1O3S2\!#8o:2\!#8o@2\O4Q!#8j=!tk/!tn'!ti;S2]!#85$g00k8Q1lQ1mQ1EO1S2^!~/$O1Q!#8G'S2_!#8EAQ!#8@0Q1tQ1uf1Q2]O2Q1uQ1vQ2]Q1wQ1xQ2!#A_$2S2`!#8#1!#7S~!#7S2Q1~Q20!t[$!#6k+Q!#6f$2]Q22!tv%!#6a+!|:]Q2?Q!#5m'2]O2S2a!{_Go!sS$!{W'Q2IQ2OQ2RQ2SQ!}weQ!}r&a!}r-8!#@R$!t{$!}QJ2]!s`,!}V0!}6%!}B32`!}B'Q!}=,2]Q2_!}=M!#H6,S2bO1Q1@!sM'7!s%~!s%~!s%%!#9f%cO1S2d!uX,eO1!s$QS2f!sKE!s$CS2g!~X%h!#4\;h!#4\AhO4g00l[!xU+b!#3x'nIS2iQ1lQ1nQ2g!#3s2j!#EW%!sI+15Q!uJ$!sN2kf0!}|'kO1eg00ol!}o$kO1S2!s1%jO1S2mQ1T!|3$6O1Q1i!{U&2eO1S2n!s7&!s/9q!sZ$O3!s$&2Q1X!so'g011lS2og012HQ2^O1S2pQ26g012k!s6&qQ2lO4Q2oQ!sA$Q2qQ2mO4O3dO3Q1Tg013UQ1x!tu$O2O9!{{/bQ2k!{{M!#N91!#9l4r!x6<r!x6BrO4!u2$6!#3v2g0144!uh%4RQ26f2O2f!#44'O4S2s!#49Mg0150S2t!#>j+1JO2S2ug015S!sG%66S2v!sA$8O2S2wQ!s4&!#C4%2S2xO3O3!sf'RO2S2yO3g016YS2z!#5J&!s+%!t8%uQ2wO3Q!tF0NO2Q!sp%S2{Q2yO3S2|!#5fAi2?4__x1pB012?i2@4__x2!s4$@!v]'X!s+$vg017@S2}Q1Jg017]S2~f0f1!#;Q$RO2Q1vQ1vQ!sG$f0O2!s0$N!sG%S30!uN%31O3pB112?!s+$@f0p,1VQ1OO1S32!s2%MO1S33O2S34!#9:%!tQ'!t'%Q2~g018:S35p,1LQ1dO2Q!s2'eO2!t`8Q33!ta'Q3!sI$S3!w2&37O3e!t2%g019bS38p,1LO1Q37O3S39eQ39Q1z!{M-1v!#VL66Q!#j/2S3:!sO$G!xU$3;!#QZ&k!#3%%!t8'!#3&0O4Q1|!t<1!sn&!t?+!#ka+2S3<!s}31v!t$+g01;RS3=!v5$!t20S3>!t572HO2!sv4J!sc5?!trD7Q1D!u{%!#lU&!t#3g01=?!ux9S3A!t/D6Q2c!w-'B!t/;>og01@VS3Cp,1V!sL%!#6N$!sN1BAQ!sI3!#V@+O4S3D!ugG!s+28!tm'EO!y-0O2Q2_O4S3F!s{G!sr$!#<K+!si2G!si@!tH+2Q2kO4S3H!sR7!v]$!sw'IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2g01ChS3PQ26Q37Q26!sy-!{J4f0!#;G13QO4i2A1zpB012Af:!zj+f0O6Q1zQ3>Q3OQ!t-:!{S6f0Q!{G7!t-%Q2FQ!#Rl%7Q3@O1S3RO1S3SO2Q!#Ra'!s4%!#Rz$LQ2G!s7$S3T!#R\'3U!s/%!#Qy&Q!sK%!#RI+!#RC$!#R@/!se,!#R@$Q2TQ3UQ!#:37Q!#9kOQ2{!#8C&`!#Fy$!#8s'|Q!#Qn%XQ1mQ3R!z~'!#8T?!#8L$!#8D7Q30!t3$!s1$1!uJ$!#7h0Q!#7L&!#Ga5!sk,!tx%S3V!s4$7!sn$S3WO3g01DF!xW$V!xW43Q!x3'f:Q3Wf0O6i2B1H!t+$B!y'B!t4$!y+6e!z,5?Q3Nf8!s1$AQ3Mf7!s1$DQ3Lf!sG%FQ3Kf5!s1$GQ3Jf4!s1$HQ3If2f1O4!s$1i2C3ESB!tt$Ci2D2F!w,%Di2E3F8'!s3$Ei2F2F!wL%Fi2G2I7!s2$Gi2H2F6!s2$Hi2I2I5!s2$Ii2J2F!w1%Ji2K2F3!s2$Ki2L2F2!s2$Li2M2F!#VX$Mg01Dbp,1L!#5,'p,1mO3eo").
Qed.

  (* [comment removed for export] *)
  Theorem aquar_glob_const_init : aquar_glob_const m.
  Proof.
    unfold aquar_glob_const, AQ_MAX, AQ_MUTEX.
    mf V m HM (MCell (ZLit 874032) 8 (ZLit 268435456)) F1.
    mf V m HM (MCell (ZLit 874040) 8 (ZLit 241591905)) F2.
    mf V m HM (MCell (ZLit 874048) 8 (ZLit 1048576)) F3.
    mf V m HM (MCell (ZLit 874120) 1 (ZLit 0)) F4.
    mf V m HM (MCell (ZLit 874121) 1 (ZLit 0)) F5.
    aimg V m HM 0xd568a [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I6.
    split.
    - apply rw_cells_cons; [exact F1|]. apply rw_cells_cons; [exact F2| exact F3].
    - apply rw_cells_cons; [exact F4|]. apply rw_cells_cons; [exact F5| exact I6].
  Qed.

  Theorem aqcache_glob_init : aqcache L m AQ_GCACHE [] [] 0.
  Proof.
    unfold aqcache, AQ_GCACHE. aimg V m HM 0xd5690 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] IG.
    split; [exact IG| exact Logic.I].
  Qed.

  (* [comment removed for export] *)
  Lemma aia_scan : zscanN TgtO_zlib_uncompress3_fuzzer_asan_seg_bytes_003 64 (Z.to_N (AIA_BASE - SEG3)) (Z.to_N AIA_SIZE) = true.   (* [comment removed for export] *)
  Proof. rewrite zscanN_fastE_p04. apply HexScanFast.zscanN_of_I; [vm_cast_no_check (eq_refl true) | vm_compute; reflexivity]. Qed.   (* [comment removed for export] *)

  Theorem aintal_init : aintal false m.
  Proof.
    unfold aintal, AIA_FLAG.
    aimg V m HM 0x168408 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I1.
    split; [exact I1|]. split; [| intros; discriminate].
    mimg V m HM 0xd9b80 (0xd9b80 + 0x81030) IMG. mwr V m HM (ZLit 835584) 5962616 W.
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
