(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X1W.Spec Require Import AsanHandoffBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require HexScanFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MainExport MainFactsBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABase ABytes ACanary ALayout ARep AHeapP AQConst ARepQ ARepInit_kit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X1W.BothW Require Import ARepInit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ARepInit_B () := KReplay.lz_vm "##fcC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS:MainExport:mfact_find!t>z5BothW4BImg5bsegs!uN}=MainFactsBoth>both_mem_factsK!vm~!vm+5!vm$01!t;~!t;,4zexp01K47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes3nat!t7/!sE7!vU~!vU43!t:~!t:34!t:~!t:32!x}@!wf35Logic2eq01I!wa;4bool00K!sFA!sf3!t$,0C46Stdlib5Lists4List7existsbI!}L~!}L30!#6P~!#6P'9!#6P$eqb!t=~!t=,8!t=%ok!#7e~W<ARepInit_kit9img_chunk!y&=list02!xLz3Lib5Cells4cell00K!t6~!t6-1C45stdpp9bitvector;definitions7Z_to_bv!}8>N!}VB1!vpB1!}<B2C!sF<andbC5!}@&6ZArith6BinInt1Z3le!sC>add!sC<6of_natC!wH~!wH$:cells_size!#4r73and!#4394True00I!s]<0K!s]=1!uP~!uP%8!uP%wf!t8~7InitMem:rw_bytes_b!uN~!uN%;!uN%!t=$I!#8Q&9micromega:ZM!s1';!yj%!tS$!wn4!{i30K!sr56VarMap1t!xp/!|m60I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'!#;>+!su35eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#Cf=!u'%1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#4u<2le!sB<>pow_pos_nonneg!sj>t!#6B<pow!sC<:pow!t'&!y'<:comparison00!sp<7!sL%e!x_E3!sIE7!#3%}4Step8rw_cells!#=V~!#=V,4!#6`~!#6`%?!uJ'_recast!uQ~!uQ/2!#D,~!#D,0E!#97$eq_of_unsigned'!#?_+!#I\$7ListDef3mapI!#Am?2bv00!#B8@;bv!t8+!|0<3na!#8lB3!sD@2!{yE5!sIE4!sIE2!#6kH1!#3T<mul!sC=sub!x|~hW5ABase4al_V!t6~!t6'<al_space_beg!t>z4Spec8AsanCtrl<K_SPACE_SIZE!uX~!uX/ptr_array!uX~!uX,6a_nresC:!#4JxX1W!uV%:!#3>'A3ST0!uR~!uR1secC!#II68eq_ind_r!sD86!sD%!x`~hW4ARep9ainstance".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Lemma zscanN_fastE_p04 : forall s fuel base n, zscanN s fuel base n = HexScanFast.gscanN (HexScanFast.byte_zero s) fuel base n.
Proof. intros s fuel. induction fuel as [|f IH]; intros base n; cbn [zscanN HexScanFast.gscanN]; [reflexivity|]. rewrite !IH. reflexivity. Qed.

Section CANSEC1. Context {rc : runConstT}.
Section B.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Let L := mkALayout (LV V) w U.

  Lemma arelro_init : arelro m.
  Proof. intros i Hi. unfold ARELRO_LO, ARELRO_HI in Hi. mimg V m HM 0xcd000 0xd3000 IMG. apply IMG. lia. Qed.

  (* [comment removed for export] *)
  Lemma flags85_init : rw_cells bsegs m 0xd738d [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 881544) 8 (ZLit 72340172838010881)) F.
    assert (F' : rw_cells bsegs m 881544 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1);
                                          C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) by recast F.
    do 5 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Lemma cflags34_init : rw_cells bsegs m 0x16b68a [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 1488520) 8 (ZLit 128849084416)) F.
    assert (F' : rw_cells bsegs m 1488520 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 30);
                                          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F.
    do 2 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Theorem arep_rt_init : arep_rt L m.
  Proof.
    unfold arep_rt.
    aimg V m HM 0xd1310 [C8 (Z_to_bv 64 0x1695e0)] I1.
    aimg V m HM 0xd1320 [C8 (Z_to_bv 64 0x16b668); C8 (Z_to_bv 64 0xd7338); C8 (Z_to_bv 64 0xd9b38);
                          C8 (Z_to_bv 64 0xda828); C8 (Z_to_bv 64 0xda830); C8 (Z_to_bv 64 0xda820)] I2.
    aimg V m HM 0xd1350 [C8 (Z_to_bv 64 0xd31e8)] I3.
    aimg V m HM 0xd1e98 [C8 (Z_to_bv 64 0xda819)] I4.
    aimg V m HM 0xd1f88 [C8 (Z_to_bv 64 0x10)] I5.   (* [comment removed for export] *)
    aimg V m HM 0xd31e0 [C8 (Z_to_bv 64 0xc7668); C8 (Z_to_bv 64 0xc7a6c)] I6.
    aimg V m HM 0xda828 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I7.
    aimg V m HM 0x15bda0 [C1 (Z_to_bv 8 0)] I8.
    aimg V m HM 0x15bda2 [C1 (Z_to_bv 8 0)] I9.
    aimg V m HM 0x16b600 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I10.
    aimg V m HM 0x65cd08 [C4 (Z_to_bv 64 0)] I11.
    mf V m HM (MCell (ZLit 881400) 8 (ZLit 1099511627776)) F1.
    mf V m HM (MCell (ZLit 881408) 2 (ZLit 16)) F2.
    mf V m HM (MCell (ZLit 881410) 2 (ZLit 2048)) F3.
    mf V m HM (MCell (ZLit 881412) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 881464) 4 (ZLit 4294967295)) F5.
    mf V m HM (MCell (ZLit 881468) 4 (ZLit 256)) F6.
    mf V m HM (MCell (ZLit 881472) 4 (ZLit 1024)) F7.
    mf V m HM (MCell (ZLit 881476) 4 (ZLit 16)) F8.
    mf V m HM (MCell (ZLit 881480) 4 (ZLit 2048)) F9.
    mf V m HM (MCell (ZLit 881508) 4 (ZLit 4096)) F10.
    mf V m HM (MCell (ZLit 881512) 8 (ZLit 816043786240)) F11.
    assert (F11' : rw_cells bsegs m 881512 [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)]) by recast F11.
    mf V m HM (MCell (ZLit 891704) 8 (ZLit 2147450880)) F12.
    mf V m HM (MCell (ZLit 889756) 1 (ZLit 1)) F13.
    mf V m HM (MCell (ZLit 889760) 1 (ZLit 1)) F14.
    mf V m HM (MCell (ZLit 889764) 4 (ZLit 0)) F15.
    mf V m HM (MCell (ZLit 895000) 1 (ZLit 1)) F16.
    mf V m HM (MCell (ZLit 895001) 1 (ZLit 1)) F17.
    mf V m HM (MCell (ZLit 895008) 8 (ZLit 140737488355327)) F18.
    mf V m HM (MCell (ZLit 895036) 4 (ZLit 30)) F19.
    mf V m HM (MCell (ZLit 1424801) 1 (ZLit 1)) F20.
    mf V m HM (MCell (ZLit 1480160) 8 (ZLit 4096)) F21.
    mf V m HM (MCell (ZLit 1488520) 8 (ZLit 128849084416)) F22.
    mf V m HM (MCell (ZLit 1488608) 8 (ZLit 18446744073709551615)) F23.
    mf V m HM (MCell (ZLit 6671520) 8 (ZLit 6807712)) F24.
    mf V m HM (MCell (ZLit 6807712) 8 (ZMul (ZLit 4096) (ZV 228))) F25.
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
    mf V m HM (MCell (ZLit 1488744) 8 (ZLit 16843009)) F1.
    assert (F1' : rw_cells bsegs m 1488744 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0);
                                           C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F1.
    do 4 apply rw_cells_tl in F1'. apply rw_cells_hd in F1'.
    mf V m HM (MCell (ZLit 1488632) 8 (ZLit 0)) F2.
    aimg V m HM 0xd30a0 [C8 (Z_to_bv 64 0xc756c)] I1.
    split; [exact F1'|]. split; [exact F2| exact I1].
  Qed.

  Theorem arep_rt3_init : arep_rt3 m.
  Proof.
    unfold arep_rt3.
    aimg V m HM 0xd30d0 [C8 (Z_to_bv 64 0xc6fb4); C8 (Z_to_bv 64 0xc3ea4)] I1.
    aimg V m HM 0xd30b0 [C8 (Z_to_bv 64 0xccd6c)] I2.
    aimg V m HM 0xd30b8 [C8 (Z_to_bv 64 0xc3c70)] I3.
    aimg V m HM 0xd3190 [C8 (Z_to_bv 64 0xc7ef4)] I4.
    aimg V m HM 0xd30a0 [C8 (Z_to_bv 64 0xc756c)] I5.
    mf V m HM (MCell (ZLit 1488568) 8 (ZLit 4294967296)) F1.
    mf V m HM (MCell (ZLit 1488736) 8 (ZLit 72340172838076673)) F2.
    mf V m HM (MCell (ZLit 891712) 4 (ZLit 1)) F3.
    mf V m HM (MCell (ZLit 881560) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 1480152) 4 (ZLit 0)) F5.
    (* [comment removed for export] *)
    aimg V m HM 0xd1310 [C8 (Z_to_bv 64 0x1695e0); C8 (Z_to_bv 64 0xd3220)] I6.
    aimg V m HM 0xd3220 [C8 (Z_to_bv 64 0x1a093)] I7.
    mf V m HM (MCell (ZLit 1480160) 8 (ZLit 4096)) F6.
    mf V m HM (MCell (ZLit 1488704) 8 (ZLit 1103823372544)) F7.
    mf V m HM (MCell (ZLit 1488728) 8 (ZLit 72339073309605888)) F8.
    (* [comment removed for export] *)
    mf V m HM (MCell (ZLit 6803384) 8 (ZLit 4096)) F10.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|].
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|].
    split; [exact I6|]. split; [exact I7|]. split; [exact F6|]. split; [exact F7|]. split; [exact F8|]. split; [apply premap_canary_any| exact F10].   (* [comment removed for export] *)
  Qed.

  Theorem ainstance_init : ainstance L (ST0 V) m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ARepInit_B ()) [] "#$#]p%1p%2p%3p'2g0000S10g001`S11p,1Vp,1mg003HS12g005?S13g006lS14g008XS15g0096S16Q!s%$g009[S17Q!s%0!sC%!s//7!s8-7g00:@S18O1O1S19O1!s$'S1:!s,%;O1S1<!s;'=!sH,!s$%g00:eS1>Q!s%7g00;DS1?!s{,@!s1,Ag00;cS1BQ1Bg00=OS1CQ14Q15!t{'!s%A!u&&DO1S1EO1S1FO1S1GO1S1H!tp/S1IO1S1JO1S1Kg00?;S1LQ!u$:!s%~!s%~!s%~!s%~!s%~!s%~!s%CAO1!s$~!s$~!s$~!s$~!s$ES1MO1O2Q1CQ14g00@gQ!~p%NO1Q!~h&MO1S1OO1O2O2S1P!#456I!sv,QO1S1R!sT$3S1Sp,2HMg00AES1Tg00A_S1Ug00B?S1VO2S1Wg00B_S1XQ!s>$C9S1Yg00CUS1Zg00EBS1[Q1SO1Q12O3Q1VO3dO7g00G1S1\Q!#8_+Q1SO4Q10!s902Q13!u#47!u317Q!#7i$S1]O1S1^O1S1_O1S1`!vH/Q1AQ1BQ!uv9!s%G!tD2QO1!s$MS1a!vp'b!vp$Q1WQ!vQ$Q1YQ1ZQ1[Q1b!vB2Q!v=2b!v=M7Q!ux%c!tS/!ux$KO3S1d!tR<d!tRBd!tRJ!tX+^!v%3!tT$CQ1KQ!#:GYO!sx3!s$'S1eO1S1f!s:-!w8$g!ud<g!udBgO4g00H_S1h!uf0!zK87Q1]!ta5ig00JSS1jg00K3S1kg00L[S1lg00NCS1mg00NiS1nQ1HO1S1og00OGS1pO2O1S1qQ1jQ1kQ1qg00OeS1rQ1kO1O3O3S1s!uO9!s%%Uf0g00PES1tQ!s%-g00PeS1ug00QCS1vf1Q1iO2Q1vg00Q`S1wQ!u&$R=S1xg00R]S1yQ1s!vm%S1zf0O2O2!sv+i201fi211ai221wi231vi241ni251ci263lo'i273hi'n011200009301211221232!s1%4!s9=412521126127!sA'!s-3pB0120!x;-g00TIS1{g00TdS1|g00U@S1}Q1|Q1|O2g00U[S1~Q1{!s9%Q1~Q1~O4S20!xd$V7S21!uo$e!w$+g00WaS22Q11!vD%YOS23!v<%!tF&Q1rg00[<S24O1g00[hS25Q!s3&\HS26g00\fS27!s8$]DS28Q!s3'bS29g00^FS2:!s;'_1S2;g00_PS2<Q2<g00`0S2=g00`PS2>Q27g00a;S2?Q27Q1pO2S2@g00a^S2AQ!s<&iO2S2B!uO$bES2CO7g00beQ!t6&Q2=O2S2Dg00cGf0f2!ui/d9f0f!xb$!vw&de!t8%f1O3O4S2Ei284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:g00eDS2FQ1p!th$f0i2;7__arith!sI$;g00e`S2G!|z'!#G6$2H!s6$HO1S2IO2S2Jg00fHS2KQ1pQ2HO2S2LQ!t#%2IO2Q!s?$g00fdS2MQ2H!s<$S2NO2pB1000S2O!s/'P!s^'!sl$QQ!yI$gAS2R!s^%f1O3pB0000i2<2Ha!z0$<S2SQ!sS$!sd'!t%+pB1!sF$Tf1Q1Tg00geg00h!tx+O2Q2LeO1S2UQ2OQ1r!y;$Q!yC&Q26!w_&!y4%Q29!wr,;Q!xx$Q2=Q!xn'hlS2VQ27Q2B!xa'5Q1FO1S2WO2O3Q2Ag00iOS2X!sL$!sI$!ua%YQ1oO3S2ZO4Q2CO7Q2DQ2E!x9%!x,%!w|%!uX$wQ1iQ2WO2!u`$f0!wt%i2=6__sat1!s6$=i2>!s6%!sF%>!s<%!sg$z!s_$eO;g00j2S2[!#6o$mQ1iQ1s!#9TO!#;4-7Q1;!#6{2!s$'Q1>Q1?O1!sm$pO1O3S2\!#8b:2\!#8b@2\O4Q!#8]=!#Q=4!s;+:!to;O1S2]!#87$g00k[Q1mQ1nQ1EO1S2^!~1$O1Q!#8I'S2_!#8GAQ!#8B0Q1uQ1vf1Q2]O2Q1vQ1wQ2]Q1xQ1yQ2_!tQ$2S2`!#8%1!#7U~!#7U2Q20Q21!t[$!#6m+Q!#6h$2]Q23!tv%!#6c+!|<]Q2@Q!#5o'2]O2S2a!{aGp!sS$!{Y'Q2JQ2PQ2SQ2TQ!}yeQ!}t&a!}t-8!#@O$!t{$!}SJ2]!s`,!}X0!}8%!}D32`!}D'Q!}?,2]Q2_!}?M!#H3,S2bO1Q1@!sM'7!s%~!s%~!s%%!#9h%cO1S2d!uX,eO1!s$QS2f!sKE!s$CS2g!~X%h!#4f;h!#4fAhO4g00mC!xU+b!#3x'o6S2iQ1mQ1oQ2g!#3s2j!#EY%!sI+15Q!uJ$!sN2kf0!}|'kO1eg010^!}o$kO1S2l!s1$jO1S2mQ1T!|3$7O1Q1j!{U&2eO1S2n!s7&!s/9r!sZ$O3!s$&2Q1X!so'g012^S2og013:Q2^O1S2pQ27g013]!s6&qQ2lO4Q2oQ!sA$Q2qQ2mO4O3dO3Q1Tg014GQ1y!tu$O2O9!{{/bQ2k!{{M!#N61!#9v4r!x6<r!x6BrO4!u2$7!#3v2g014f!uh%5DQ27f2O2f!#44'O4S2s!#49Mg015bS2t!#>l+1JO2S2ug016E!sG%6hS2v!sA$8O2S2wQ!s4&!#C6%2S2xO3O3!sf'RO2S2yO3g017KS2z!#5J&!s+%!t8%uQ2wO3Q!tF0NO2Q!sp%S2{Q2yO3S2|!#5fAi2?4__x1pB012?i2@4__x2!s4$@!v]'X!s+$wg0182S2}Q1Jg018OS2~f0f1!#;Q$RO2Q1wQ1wQ!sG$f0O2!s0$N!sG%S30!uN%31O3pB112?!s+$@f0p,1VQ1OO1S32!s2%MO1S33O2S34!#9:%!tQ'!t'%Q2~g018lS35p,1LQ1eO2Q!s2'fO2!t`8Q33!ta'Q3!sI$S36!tb&7O3e!t2%g01:TS38p,1LO1Q37O3S39eQ39Q1{!{M-1w!#VI66Q!#j92S3:!sO$G!xU$3;!#Q\&l!#3%%!t8'!#3&0O4Q1}!t<1!sn&!t?+!#kk+2S3<!s}31w!t$+g01<DS3=!v5$!t20S3>!t572IO2!sv4J!sc5?!trD7Q1D!u{%!#l_&!t#3g01>6!ux9S3A!t/D6Q2!#3G%S3B!t/;?fg01ARS3Cp,1V!sL%!#6N$!sN1CBQ!sI3!#VB+O4S3D!ugG!s+28!tm'EO!y-0O2Q2_O4S3F!s{G!sr$!#<K+!si2G!si@!tH+2Q2kO4S3H!sR7!v]$!sw'IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2g01DnS3PQ27Q37Q27!sy-!{J4f0!#;G13QO4i2A1zpB012Af:!zj+f0O6Q1{Q3>Q3OQ!t-:!{S6f0Q!{G7!t-%Q2GQ!#Rn%7Q3@O1S3RO1S3SO2Q!#Rc'!s4%!#Q&$MQ2H!s7$S3T!#R^'3U!s/%!#Q{&R!sK%!#RK+!#RE$!#RB/!se,!#RB$Q2UQ3UQ!#:37Q!#9kOQ2{!#8C&a!#Fy$!#8s'|Q!#Qp%YQ1nQ3R!z~'!#8T?!#8L$!#8D7Q30!t3$!s1$1!uJ$!#7h0Q!#7L&!#Ga5!sk,6!sk$S3V!s4$7!sn$S3WO3g01EL!xW$V!xW43Q!x3'f:Q3Wf0O6i2B1H!t+$B!y'B!t4$!y+6e!z,5?Q3Nf8!s1$AQ3Mf7!s1$DQ3Lf!sG%FQ3Kf5!s1$GQ3Jf4!s1$HQ3If2f1O4!s$1i2C3ESB!tt$Ci2D2F!w,%Di2E3F8'!s3$Ei2F2F!wL%Fi2G2I7!s2$Gi2H2F6!s2$Hi2I2I5!s2$Ii2J2F!w1%Ji2K2F3!s2$Ki2L2F2!s2$Li2M2F!#VZ$Mg01Ehp,1L!#5,'p,1mO3eo").
Qed.

  (* [comment removed for export] *)
  Theorem aquar_glob_const_init : aquar_glob_const m.
  Proof.
    unfold aquar_glob_const, AQ_MAX, AQ_MUTEX.
    mf V m HM (MCell (ZLit 878576) 8 (ZLit 268435456)) F1.
    mf V m HM (MCell (ZLit 878584) 8 (ZLit 241591905)) F2.
    mf V m HM (MCell (ZLit 878592) 8 (ZLit 1048576)) F3.
    mf V m HM (MCell (ZLit 878664) 1 (ZLit 0)) F4.
    mf V m HM (MCell (ZLit 878665) 1 (ZLit 0)) F5.
    aimg V m HM 0xd684a [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I6.
    split.
    - apply rw_cells_cons; [exact F1|]. apply rw_cells_cons; [exact F2| exact F3].
    - apply rw_cells_cons; [exact F4|]. apply rw_cells_cons; [exact F5| exact I6].
  Qed.

  Theorem aqcache_glob_init : aqcache L m AQ_GCACHE [] [] 0.
  Proof.
    unfold aqcache, AQ_GCACHE. aimg V m HM 0xd6850 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] IG.
    split; [exact IG| exact Logic.I].
  Qed.

  (* [comment removed for export] *)
  Lemma aia_scan : zscanN Tgt_zlib_uncompress_fuzzer_both_seg_bytes_003 64 (Z.to_N (AIA_BASE - SEG3)) (Z.to_N AIA_SIZE) = true.   (* [comment removed for export] *)
  Proof. rewrite zscanN_fastE_p04. apply HexScanFast.zscanN_of_I; [vm_cast_no_check (eq_refl true) | vm_compute; reflexivity]. Qed.   (* [comment removed for export] *)

  Theorem aintal_init : aintal false m.
  Proof.
    unfold aintal, AIA_FLAG.
    aimg V m HM 0x1695c8 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I1.
    split; [exact I1|]. split; [| intros; discriminate].
    mimg V m HM 0xdad40 (0xdad40 + 0x81030) IMG. mwr V m HM (ZLit 839680) 5963064 W.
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
