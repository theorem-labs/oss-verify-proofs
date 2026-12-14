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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.Spec Require Import AsanHandoffBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require HexScanFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.AS Require Import MainExport MainFactsBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg ABase ABytes ACanary ALayout ARep AHeapP AQConst ARepQ ARepInit_kit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.BothW Require Import ARepInit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ARepInit_B () := KReplay.lz_vm "##g`C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW2AS:MainExport:mfact_find!tC~W5BothW4BImg5bsegs!uX~W2AS=MainFactsBoth>both_mem_factsK!v|~!v|15!v|$01!t@~!t@24zexp01K47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes3nat!t7/!sE7!vZ~!vZ93!t?~!t?84!t?~!t?82!y4@!wu35Logic2eq01I!wp;4bool00K!sFA!sf3!t$,0C46Stdlib5Lists4List7existsbI!}e~!}e80!#6}~!#6}09!#6}$eqb!tB~!tB28!tB%ok!#8?~!#8?$<ARepInit_kit9img_chunk!y>=list02I9!tgx3Lib5Cells4cell00K!t6~!t6-1C45stdpp9bitvector;definitions7Z_to_bv!}L>N!}jB1!vpB1!}PB2C!sF<andbC5!}T&6ZArith6BinInt1Z3le!sC>add!sC<6of_natC!wH~!wH$:cells_size!#5-73and!#4G94True00I!s]<0K!s]=1!uP~!uP%8!uP%wf!t8~7InitMem:rw_bytes_b!uN~!uN%;!uN%!t=$I!#8e&9micromega:ZM!s1';!yj%!tS$!wn4!{i30K!sr56VarMap1t!xp/!|m60I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'!#;R+!su35eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#D1=!u'%1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fin!#4u<2le!sB<>pow_pos_nonneg!sj>t!#6B<pow!sC<:pow!t'&!y'<:comparison00!sp<7!sL%e!x_E3!sIE7!#3%}4Step8rw_cells!#=V~!#=V,4!#6`~!#6`%?!uJ'_recast!uQ~!uQ/2!#D2~!#D25E!#9<$eq_of_unsigned'!#?d+!#Iu$7ListDef3mapI!#Ar?2bv00!#B=@;bv!t8+!|5<3na!#8qB3!sD@2!{~E5!sIE4!sIE2!#6pH1!#3Y<mul!sC=sub!y%~!y%&5ABase4al_V!t;~!t;0<al_space_beg!~-z4Spec8AsanCtrl<K_SPACE_SIZE!u]~!u]4ptr_array!u]~!u],6a_nre!#`^z3X2!uV&:!#3M'A3ST0!uR~!uR1secC!#I]68eq_ind_r!sD86!sD%!#e%~!#e%%ARep9ainstance".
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
  Lemma flags85_init : rw_cells bsegs m 0xd73cd [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 881608) 8 (ZLit 72340172838010881)) F.
    assert (F' : rw_cells bsegs m 881608 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1);
                                          C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) by recast F.
    do 5 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Lemma cflags34_init : rw_cells bsegs m 0x16b6ca [C1 (Z_to_bv 8 1)].
  Proof.
    mf V m HM (MCell (ZLit 1488584) 8 (ZLit 128849084416)) F.
    assert (F' : rw_cells bsegs m 1488584 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 30);
                                          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F.
    do 2 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Theorem arep_rt_init : arep_rt L m.
  Proof.
    unfold arep_rt.
    aimg V m HM 0xd1380 [C8 (Z_to_bv 64 0x169620)] I1.
    aimg V m HM 0xd1390 [C8 (Z_to_bv 64 0x16b6a8); C8 (Z_to_bv 64 0xd7378); C8 (Z_to_bv 64 0xd9b78);
                          C8 (Z_to_bv 64 0xda868); C8 (Z_to_bv 64 0xda870); C8 (Z_to_bv 64 0xda860)] I2.
    aimg V m HM 0xd13c0 [C8 (Z_to_bv 64 0xd3258)] I3.
    aimg V m HM 0xd1f08 [C8 (Z_to_bv 64 0xda859)] I4.
    aimg V m HM 0xd1ff8 [C8 (Z_to_bv 64 0x10)] I5.   (* [comment removed for export] *)
    aimg V m HM 0xd3250 [C8 (Z_to_bv 64 0xc76dc); C8 (Z_to_bv 64 0xc7ae0)] I6.
    aimg V m HM 0xda868 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I7.
    aimg V m HM 0x15bde0 [C1 (Z_to_bv 8 0)] I8.
    aimg V m HM 0x15bde2 [C1 (Z_to_bv 8 0)] I9.
    aimg V m HM 0x16b640 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I10.
    aimg V m HM 0x65cd48 [C4 (Z_to_bv 64 0)] I11.
    mf V m HM (MCell (ZLit 881464) 8 (ZLit 1099511627776)) F1.
    mf V m HM (MCell (ZLit 881472) 2 (ZLit 16)) F2.
    mf V m HM (MCell (ZLit 881474) 2 (ZLit 2048)) F3.
    mf V m HM (MCell (ZLit 881476) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 881528) 4 (ZLit 4294967295)) F5.
    mf V m HM (MCell (ZLit 881532) 4 (ZLit 256)) F6.
    mf V m HM (MCell (ZLit 881536) 4 (ZLit 1024)) F7.
    mf V m HM (MCell (ZLit 881540) 4 (ZLit 16)) F8.
    mf V m HM (MCell (ZLit 881544) 4 (ZLit 2048)) F9.
    mf V m HM (MCell (ZLit 881572) 4 (ZLit 4096)) F10.
    mf V m HM (MCell (ZLit 881576) 8 (ZLit 816043786240)) F11.
    assert (F11' : rw_cells bsegs m 881576 [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)]) by recast F11.
    mf V m HM (MCell (ZLit 891768) 8 (ZLit 2147450880)) F12.
    mf V m HM (MCell (ZLit 889820) 1 (ZLit 1)) F13.
    mf V m HM (MCell (ZLit 889824) 1 (ZLit 1)) F14.
    mf V m HM (MCell (ZLit 889828) 4 (ZLit 0)) F15.
    mf V m HM (MCell (ZLit 895064) 1 (ZLit 1)) F16.
    mf V m HM (MCell (ZLit 895065) 1 (ZLit 1)) F17.
    mf V m HM (MCell (ZLit 895072) 8 (ZLit 140737488355327)) F18.
    mf V m HM (MCell (ZLit 895100) 4 (ZLit 30)) F19.
    mf V m HM (MCell (ZLit 1424865) 1 (ZLit 1)) F20.
    mf V m HM (MCell (ZLit 1480224) 8 (ZLit 4096)) F21.
    mf V m HM (MCell (ZLit 1488584) 8 (ZLit 128849084416)) F22.
    mf V m HM (MCell (ZLit 1488672) 8 (ZLit 18446744073709551615)) F23.
    mf V m HM (MCell (ZLit 6671584) 8 (ZLit 6807776)) F24.
    mf V m HM (MCell (ZLit 6807776) 8 (ZMul (ZLit 4096) (ZV 228))) F25.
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
    mf V m HM (MCell (ZLit 1488808) 8 (ZLit 16843009)) F1.
    assert (F1' : rw_cells bsegs m 1488808 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0);
                                           C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F1.
    do 4 apply rw_cells_tl in F1'. apply rw_cells_hd in F1'.
    mf V m HM (MCell (ZLit 1488696) 8 (ZLit 0)) F2.
    aimg V m HM 0xd3110 [C8 (Z_to_bv 64 0xc75e0)] I1.
    split; [exact F1'|]. split; [exact F2| exact I1].
  Qed.

  Theorem arep_rt3_init : arep_rt3 m.
  Proof.
    unfold arep_rt3.
    aimg V m HM 0xd3140 [C8 (Z_to_bv 64 0xc7028); C8 (Z_to_bv 64 0xc3f18)] I1.
    aimg V m HM 0xd3120 [C8 (Z_to_bv 64 0xccde0)] I2.
    aimg V m HM 0xd3128 [C8 (Z_to_bv 64 0xc3ce4)] I3.
    aimg V m HM 0xd3200 [C8 (Z_to_bv 64 0xc7f68)] I4.
    aimg V m HM 0xd3110 [C8 (Z_to_bv 64 0xc75e0)] I5.
    mf V m HM (MCell (ZLit 1488632) 8 (ZLit 4294967296)) F1.
    mf V m HM (MCell (ZLit 1488800) 8 (ZLit 72340172838076673)) F2.
    mf V m HM (MCell (ZLit 891776) 4 (ZLit 1)) F3.
    mf V m HM (MCell (ZLit 881624) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit 1480216) 4 (ZLit 0)) F5.
    (* [comment removed for export] *)
    aimg V m HM 0xd1380 [C8 (Z_to_bv 64 0x169620); C8 (Z_to_bv 64 0xd3290)] I6.
    aimg V m HM 0xd3290 [C8 (Z_to_bv 64 0x1a093)] I7.
    mf V m HM (MCell (ZLit 1480224) 8 (ZLit 4096)) F6.
    mf V m HM (MCell (ZLit 1488768) 8 (ZLit 1103823372544)) F7.
    mf V m HM (MCell (ZLit 1488792) 8 (ZLit 72339073309605888)) F8.
    (* [comment removed for export] *)
    mf V m HM (MCell (ZLit 6803448) 8 (ZLit 4096)) F10.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|].
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|].
    split; [exact I6|]. split; [exact I7|]. split; [exact F6|]. split; [exact F7|]. split; [exact F8|]. split; [apply premap_canary_any| exact F10].   (* [comment removed for export] *)
  Qed.

  Theorem ainstance_init : ainstance L (ST0 V) m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ARepInit_B ()) [] "#$#Xp%1p%2p%3p'2g0000S10g001eS11p,1Vp,1mg003RS12g005NS13g007@S14g0091S15g009OS16Q!s%$g00:4S17Q!s%&!s=%7!s+-6!sA-!s+&g00:YS18O1O1S19O1!s$'S1:!s,%;!s,%<O1S1=O1S1>!sK,!s$%g00;>S1?Q!s%7g00;]S1@!s~,A!s1,Bg00<<S1CQ1Cg00=mS1DQ14Q15!t~'!s%A!u,&EO1S1FO1S1GO1S1HO1S1I!tp/S1JO1S1KO1S1Lg00?^S1MQ!u$:!s%~!s%~!s%~!s%~!s%~!s%~!s%CBO1!s$~!s$~!s$~!s$~!s$ES1NO1O2Q1DQ14g00AOQ!~p%OO1Q!~h&NO1S1PO1O2O2S1Q!#456J!sv,RO1S1S!sT$3S1Tp,2HMg00AmS1Ug00BGS1Vg00BgS1WO2S1Xg00CGS1YQ!s>$CaS1Zg00D=S1[g00EoS1\Q1TO1Q12O3Q1WO3dO7g00GcS1]Q!#8b+Q1TO4Q10!s902Q13!u#4!#8B-=O1S1^O1S1_O1S1`!v;/Q1BQ1CQ!ui9!s%G7!s51RO1!s$MS1a!vc'b!vc$Q1XQ!vD$Q1ZQ1[Q1\Q1b!v52Q!v02b!v0M7Q!ux%c!tS/!ux$LO3S1d!tR<d!tRBd!tRJ!tX+^!v%3!tT$DQ1LQ!#::YP!sx3!s$'S1eO1S1f!s:-!w8$g!ud<g!udBgO4g00IVS1h!uf05!y,:7Q1<!tf7ig00KOS1jg00KoS1kg00MWS1lg00O?S1mg00OeS1nQ1IO1S1og00PCS1pO2O1S1qQ1jQ1kQ1qg00PaS1rQ1kO1O3O3S1s!uT9!s%%Vf0g00QAS1tQ!s%-g00QaS1ug00R?S1vf1Q1iO2Q1vg00R\S1wQ!u&$S9S1xg00SYS1yQ1s!vr%S1zf0O2O2!sv+i201fi211ai221wi231vi241ni251ci263lo'i273hi'n011200009301211221232!s1%4!s9=412521126127!sA'!s-3pB0120!x@-g00UES1{g00U`S1|g00V<S1}Q1|Q1|O2g00VWS1~Q1{!s9%Q1~Q1~O4S20!xi$W3S21!uo$e!w$+g00X]S22Q11!vD%ZKS23!v<%!tF&Q1rg00\8S24O1g00\dS25Q!s3&]DS26g00]bS27!s8$^@S28Q!s3'^S29g00_BS2:!s;'_mS2;g00`LS2<Q2<g00`lS2=g00aLS2>Q27g00b7S2?Q27Q1pO2S2@g00bZS2AQ!s<&iO2S2B!uO$cAS2CO7g00caQ!t6&Q2=O2S2Dg00dCf0f2!ui/e5f0f!xb$!vw&ea!t8%f1O3O4S2Ei284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:g00f@S2FQ1p!th$f0i2;7__arith!sI$;g00f\S2G!}#'!#G-$2H!s6$IO1S2IO2S2Jg00gDS2KQ1pQ2HO2S2LQ!t#%2IO2Q!s?$g00g`S2MQ2H!s<$S2NO2pB1000S2O!s/'P!s^'!sl$QQ!yI$h=S2R!s^%f1O3pB0000i2<2Ha!z0$<S2SQ!sS$!sd'!t%+pB1!sF$Tf1Q1Ug00hag00iG!t2'O2Q2LeO1S2UQ2OQ1r!y;$Q!yC&Q26!w_&!y4%Q29!wr,;Q!xx$Q2=Q!xn'ihS2VQ27Q2B!xa'5Q1GO1S2WO2O3Q2Ag00jKS2X!sL$!sI$!ua%YQ1oO3S2ZO4Q2CO7Q2DQ2E!x9%!x,%!w|%!uX$wQ1iQ2WO2!u`$f0!wt%i2=6__sat1!s6$=i2>!s6%!sF%>!s<%!sg$z!s_$eO;g00jnS2[!#6t$mQ1iQ1s!#9YO!#;6'!s%%;!#6}4!s$%Q1?Q1@O1!sm$pO1O3S2\!#8g:2\!#8g@2\O4Q!#8b=!tc2!s;/:!to;O1S2]!#87$g00lWQ1mQ1nQ1FO1S2^!~1$O1Q!#8I'S2_!#8GAQ!#8B0Q1uQ1vf1Q2]O2Q1vQ1wQ2]Q1xQ1yQ2_!tQ$2S2`!#8%1!#7U~!#7U2Q20Q21!t[$!#6m+Q!#6h$2]Q23!tv%!#6c+!|<]Q2@Q!#5o'2]O2S2a!{aGp!sS$!{Y'Q2JQ2PQ2SQ2TQ!}yeQ!}t&a!}t-8!#@T$!t{$!}SJ2]!s`,!}X0!}8%!}D32`!}D'Q!}?,2]Q2_!}?M!#H8,S2bO1Q1A!sM'7!s%~!s%~!s%%!#9h%cO1S2d!uX,eO1!s$QS2f!sKE!s$CS2g!~X%h!#4f;h!#4fAhO4g00n?!xU+b!#3x&102S2iQ1mQ1oQ2g!#3s2j!#EY%!sI+15Q!uJ$!sN2kf0!}|'kO1eg011Z!}o$kO1S2l!s1$jO1S2mQ1U!|3$7O1Q1j!{U&2eO1S2n!s7&!s/9r!sZ$O3!s$&2Q1Y!so'g013_S2og014;Q2^O1S2pQ27g014^!s6&qQ2lO4Q2oQ!sA$Q2qQ2mO4O3dO3Q1Ug015HQ1y!tu$O2O9!{{/bQ2k!{{M!#N;1!#9v4r!x6<r!x6BrO4!u2$7!#3v2g015g!uh%6EQ27f2O2f!#44'O4S2s!#49Mg016cS2t!#>l+1KO2S2ug017F!sG%7iS2v!sA$8O2S2wQ!s4&!#C6%2S2xO3O3!sf'SO2S2yO3g018LS2z!#5J&!s+%!t8%uQ2wO3Q!tF0OO2Q!sp%S2{Q2yO3S2|!#5fAi2?4__x1pB012?i2@4__x2!s4$@!v]'Y!s+$wg0193S2}Q1Kg019PS2~f0f1!#;Q$SO2Q1wQ1wQ!sG$f0O2!s0$O!sG%S30!uN%31O3pB112?!s+$@f0p,1VQ1PO1S32!s2%NO1S33O2S34!#9:%!tQ'!t'%Q2~g019mS35p,1LQ1eO2Q!s2'fO2!t`8Q33!ta'Q3!sI$S36!tb&7O3e!t2%g01;ZS38p,1LO1Q37O3S39eQ39Q1{!{M-1w!#VN66Q!#j12S3:!sO$H!xU$3;!#Q\&l!#3%%!t8'!#3&0O4Q1}!t<1!sn&!t?+!#kf+2S3<!s}31w!t$+g01=OS3=!v5$!t20S3>!t572IO2!sv4K!sc5?!trD7Q1E!u{%!#lb&!t#3g01?A!ux9S3A!t/D6Q2!#3G%S3B!t/;A6g01BbS3Cp,1V!sL%!#6N$!sN1DRQ!sI3!#VB+O4S3D!ugG!s+28!tm'EO!y-0O2Q2_O4S3F!s{G!sr$!#<K+!si2G!si@!tH+2Q2kO4S3H!sR7!v]$!sw'IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2g01F>S3PQ27Q37Q27!sy-!{J4f0!#;G13QO4i2A1zpB012Af:!zj+f0O6Q1{Q3>Q3OQ!t-:!{S6f0Q!{G7!t-%Q2GQ!#Rn%7Q3@O1S3RO1S3SO2Q!#Rc'!s4%!#R|$MQ2H!s7$S3T!#R^'3U!s/%!#Q{&R!sK%!#RK+!#RE$!#RB/!se,!#RB$Q2UQ3UQ!#:37Q!#9kOQ2{!#8C&a!#Fy$!#8s'|Q!#Qp%YQ1nQ3R!z~'!#8T?!#8L$!#8D7Q30!t3$!s1$1!uJ$!#7h0Q!#7L&!#Ga5!sk,6!sk$S3V!s4$7!sn$S3WO3g01F\!xW$V!xW43Q!x3'f:Q3Wf0O6i2B1H!t+$B!y'B!t4$!y+6e!z,5?Q3Nf8!s1$AQ3Mf7!s1$DQ3Lf!sG%FQ3Kf5!s1$GQ3Jf4!s1$HQ3If2f1O4!s$1i2C3ESB!tt$Ci2D2F!w,%Di2E3F8'!s3$Ei2F2F!wL%Fi2G2I7!s2$Gi2H2F6!s2$Hi2I2I5!s2$Ii2J2F!w1%Ji2K2F3!s2$Ki2L2F2!s2$Li2M2F!#VZ$Mg01G!u_$!#5,'p,1mO3eo").
Qed.

  (* [comment removed for export] *)
  Theorem aquar_glob_const_init : aquar_glob_const m.
  Proof.
    unfold aquar_glob_const, AQ_MAX, AQ_MUTEX.
    mf V m HM (MCell (ZLit 878640) 8 (ZLit 268435456)) F1.
    mf V m HM (MCell (ZLit 878648) 8 (ZLit 241591905)) F2.
    mf V m HM (MCell (ZLit 878656) 8 (ZLit 1048576)) F3.
    mf V m HM (MCell (ZLit 878728) 1 (ZLit 0)) F4.
    mf V m HM (MCell (ZLit 878729) 1 (ZLit 0)) F5.
    aimg V m HM 0xd688a [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I6.
    split.
    - apply rw_cells_cons; [exact F1|]. apply rw_cells_cons; [exact F2| exact F3].
    - apply rw_cells_cons; [exact F4|]. apply rw_cells_cons; [exact F5| exact I6].
  Qed.

  Theorem aqcache_glob_init : aqcache L m AQ_GCACHE [] [] 0.
  Proof.
    unfold aqcache, AQ_GCACHE. aimg V m HM 0xd6890 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] IG.
    split; [exact IG| exact Logic.I].
  Qed.

  (* [comment removed for export] *)
  Lemma aia_scan : zscanN TgtO_zlib_uncompress_fuzzer_both_seg_bytes_003 64 (Z.to_N (AIA_BASE - SEG3)) (Z.to_N AIA_SIZE) = true.   (* [comment removed for export] *)
  Proof. rewrite zscanN_fastE_p04. apply HexScanFast.zscanN_of_I; [vm_cast_no_check (eq_refl true) | vm_compute; reflexivity]. Qed.   (* [comment removed for export] *)

  Theorem aintal_init : aintal false m.
  Proof.
    unfold aintal, AIA_FLAG.
    aimg V m HM 0x169608 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I1.
    split; [exact I1|]. split; [| intros; discriminate].
    mimg V m HM 0xdad80 (0xdad80 + 0x81030) IMG. mwr V m HM (ZLit 839680) 5963128 W.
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
