(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/MallocP/RF_am_H.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed. *)
(* reloc-zl14g5 f4f77e7345b681cd6356cfd085ca0820 *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free MallocTree MallocModel_B F_ntf_B MallocKit_B MallocKit_B3 F_am_A F_am_K F_am_C F_am_F F_am_G F_am_H.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require KStepLite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B3 RF_mm_syscalls RF_ntf_A RF_am_A RF_am_K RF_am_C RF_am_F RF_am_G.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RF_am_H () := KReplay.lz_vm "#$VBC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t;~;!t;-I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!w'n4Spec!w0&6mstate00!x4o7!t&%P:R!s/%Rep5rmrep!u^25Logic2eq00I!x%=Z!tkq!ut/Gc_avail_meta_area_count!t>{3ctx!zc>Z01!xV{8brk!xXv!t1/5c_brkK!u7~!u7%1!y\83and!{+~!{+%;rregions_wf!t9~cRep9!|?$_ctx!t7~cRep=!t7%globals!v_~!v_%!t;$area!t9~!t9$<!uN&roup!t:~!t:/shadow!t:o3Lib4Exec3evt!t#s5Image5psegsI!#:q9?!s<2>Riscv!sE+=machine_!#3bu3Lib6MState2MS!ustFrame3mkRC!#???7Z_to_bv!#7]?2!yv~cRep:RSSP_GUARD!t8~cRep6RMLOCKK!#?wB!uhp6Common8PropExec7seg_rom!|XtStep8rw_cel!#5A~!vh$4RCTX!t2~cRep?rctx_head!uIu3Lib3Arr6u64arrC56Stdlib6ZArith6BinInt1Z3add!x{p!uT%9!u[+7actives!t3~ep6usage!v_x5u8arr!u4~ep:unmap_seq!vD~Rep8bounces!t4~Rep>ctx_tail!{;&!#Cu66eq_ind!#4V;4list02I!#9+rCells4cell00K!t'~1!w$~ep2wz!#5T~Rep4rsec!t2o!#J&-;c_init_done!t2{8c_secret!xT~!#<4p!u4/>c_mmap!#R+$e!#4'~ep2pw!u={@c_free!#TM$head!t7{<!#U_-!t3{B!#Vl/!#Vg~cBc!#Wy%!sK$shift!wj~!#Y4+!wj~!t71tail!wn~!wn-areas!#9^A1!#3'~4!}t~ep2b8!vf{5c_seq!v9~05!w^<3nat!#fL-!sE7!#<R~ep5zeros!#G]<sub!sC=po!#6R{4conc!{6=prod!#_I-!#jh5!#U<s8StepFast;sf_evt_stepK!#l^C1!#Th@D!#Th%_obligation_1K!#l%?5Instr5instr06!sRHmsize04!vo=bool0!tFB!#mI&4tree02!sSO1!#TYC!sH3!#k<+1C!#[<X:fetch_wordI!unA0!v6B2!tPZ8is_ecallI!{/A0I!x^M0!#r5ADecodeC:d!s-$_any!{n|?sf_install_load!{OA6bv_add!#tDH4sextI!#:m@0!t>A:bv_extract!#vp?!yuL6BvBase@le_bytes_to!ys$K!y3Y>!#bs&result01!xsA3Sem4core00K!sOJ1!w2I9bv!#TE$t!y@~f!y8$8_direc!#Cl{5oconc!u=|=sf_addr_ztobv!#;^;6of_nat!#Uh78eq_trans!z{A;bv_unsigne!#]Mp!#cJ19b_addsex!xjt4StepD!u:'_!#;+&!#_mq!we07sf_refl!#<+M5!sRG;branch_cond02C!#4D;negb!}%I6bv_eqb!v$|8sf_cong!~`B3Sem2w!#A_|<sf_!vZ&pc!{u<ind_r!{K~c6!z5$i!}$A9bv_!zj%!#pR?3!vpE5alu64!zCHaluop!#IXq!us28alu!uu$!{|N8!zW~!zW%T!}-T1!#4Os!v<$ev!#`/t3Lib7RelSpec;!~H%!#4F$!#;<y!$,K+3!#:2;2lt!#O-<eqb!}T83no!s\=7eqb_neq!sG<>pow_pos_nonneg!ti>e!$/R74True00!s^<:pow!t&&I4!sJ&9micromega:ZM!s1';!s_%!w8$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3P!#Nj$!u>L!sR76VarMap1t02I!sD?!vN75Tauto8GFormula08I!uLC7!sQ'0C!su;5eKin!#Nh=uni!t\?4kind!u`8!t|34K!t|L1!wL>5PExpr03!sIE2!sIE1!tbD3Op205!spE7K!v`A!v@G7!t\I!v<F4!x]<8B!t<&!sH6!{--CZ!sT$Checker_sound!sXA=!sX0!sR6!{B&4f!z,5!#4#$5Fals!$2E|<!#G;'lit!wTF5!wTI3!~C@!#?J~c5!#INw4StepF!#J`6!#D]~ec7!#Ah%!#AgM:!#<,77f_equal!#~Y;sym!#:|;9add_asso!#R,o!$@;8map_entry!uiN3!#DR{:sf!#S%$MR!#P9~_btgt".
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma ram_disp_untried : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (st : mstate),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkUntried ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 4095) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25154) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25118) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1z (kr_t_RF_am_H ()) [] "#%@tp%1p%2p%3p%4p%5p%6p'2g0000p,4CE__O1g001]!s4/3DS10g003gS11g004ES12Q!s%1g004jS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%sg005OQ!th$6;S1:!t_$!tW&;O1S1<Q19O2Q10Q11Q!t^%=O1S1>!sc%6`S1?!sD'!u'&@O1pB1000S1Ag007Bg008cS1B!v6&p,4RN__f0f1O4g00:HS1Cg00:bS1Dg00;@S1Eg00=0S1Ff1O1!vg$>LS1GO3Q!sQ$>jS1Hg00@MS1IQ1Ff2!sL&AkS1JO3f2Q!t=43f4!t=$CNS1Kg00CiS1L!sJ&f4O2Q!s<$ETS1M!sY'4f5O3!s>%G=S1N!s>'5!sT'HjS1O!sT6JUS1P!s7$2g00LAS1Q!s4%!s$'g00MmS1Rg00OFS1Sg00PbS1TQ1CQ1Tf0g00QiS1Ug00SCS1Vf:fUfTfSfRfQfPg00T]S1WQ18g00UCS1XQ!yl4Q17O1!s$/S1YO2S1ZQ!s_$Q1GO2S1[Q1[!s7'XQ1:!s%C!y2&\!t%1!s;%]O1S1^O2S1_fLfKfJfIfH!t'-2!sk'2!s+-!sw&`O1S1a!s2%b!s,%cO1S1dO2S1eQ!ub+aO2S1f!s6+WKO2S1gfFfEfDfCfBfAf@f?f>f=f<f;OOf9!tO12!tO4!s++!sD2!}>$hO1S1i!uW'j!s,%kO1S1l!s2%m!s,%n!u~+2S1of8g00Y1Q19O1S1pf7g00YSS1qQ1SO1O7O3i203ms'pB0120Q1UQ1Vf9!xO,fOQ1ZfNfM!vf,fGfFQ1fQ1g!ua9f:OOf8!uc4!w:/2Q1lO1S1r!uF's!u+/tf7Q1pf6Q!tu-f0Q!|2,6!{\$Q!|,,7f8!{W$Q!|$,8!sJ&O!sJ5P!s2$2Q1Q!s/%!s$'!sz18f9!sz39!sz3!sJ,P!s2$!sz$!s/$!sx'RQ1SQ!|\,!w#&>fYfXfWfVfUfTQ1ZQ!{d&_fPfO!w4%Q1e!w'&!w;+!w51OOf=Q1of<Q1pf;!vJ/!x:0=!t7,fSQ1Z!xE'!xB,!t5&!t38f>OOf<Q1tf;Q1pf:!wY3!vL+:f;!#3y&[7S1uQ1Sf<g00\US1vg00^9S1w!sS';O2O4!sS%_hS1x!sS'aCS1yQ1vQ!#3L2;O1S1z!yA%{O1S1|!y@%}g00a`S1~f;O1!sy$Q!st&Q!so9!z=%\O1S20!z1+1S2!z8%22g00cES23!sv+g00diS24!s{?b!sp,O2S25g00fCS26!tc,!sfA!{}%a!sl-!sp&7g00gkS28!sp'u!uRD20O1S29!sp3:g00iQS2;!sp%!{X0!{E+=!{E3<f=!{E+<!sE%Q!s/%!{EABf]f\f[fZfYfX!{E0!#3^'!{E,!#3b3!z@%OOfAQ1of@Q1pf?!{E<A!t7,fWQ1Z!{P'!{M,!t5&!t38fBOOf@Q1tf?Q1pf>!t511000f0!w<&>!w9$w!vJ-!z-/?Q1}Q1~f>!zE1?Q22Q23!s=,!xw%?Q25Q26!s=67Q28!s='u!s:&:Q2;!s:%!w}0!t/$@!tF&?!tF1@!tF&?!t/1@!tF&!s=5!tF$?!tF-@!tF&?!tF,!yC1A!yC3@fA!yC+@!sE%Q!s/%!yCAFfaf`f_f^f]f\!yC0!#5x,!yC'!#4k3!x>%OOfEQ1ofDQ1pfC!yC<E!t7,f[Q1Z!yN'!yK,!t5&!t38fFOOfDQ1tfCQ1pfB!yC9!wF$B!w]&A!w]1C!w]&B!wF1C!w]&!s=5!w]$B!w]-C!w]&B!w]2!t,$D!t,&C!sn1D!t,&!s=5!t,$C!t,-D!t,&C!t,'!xb1E!xb3DfE!xb+D!sE%Q!s/%!xbAJfefdfcfbfaf`!xb0!#3=,!xb'!~04!w]%OOfIQ1ofHQ1pfG!xb<I!t7,f_Q1Z!xm'!xj,!t5&!t38fJOOfHQ1tfGQ1pfF!xb>F!wD&E!w,1G!wD&F!s=4!wD$F!wD-G!wD&F!wD/!sU%H!sl&G!sl1H!sl&G!sl-H!sl&!s:$!x03I!x03HfI!x0+H!sE%Q!s/%!x0ANfifhfgfffefd!x00!~&-!x0'!|u4!w'%OOfMQ1ofLQ1pfK!x0<M!t7,fcQ1Z!x;'!x8,!t5&!t38fNOOfLQ1tfKQ1pfJ!x08!vl%J!w'&I!w'1K!w'&J!w'-K!w'&J!w',!sS%L!sS&K!sS-L!sS&!s:&!wV/M!wV3LfM!wV+L!sE%Q!s/%!wVARfmflfkfjfifh!wV0!|v-!wV'!{i4!vQ%OOfQQ1ofPQ1pfO!wV<Q!t7,fgQ1Z!wa'!w^,!t5&!t38fROOfPQ1tfOQ1pfN!wV>N!vj&M!vj-O!vj&N!vj5P!vj3OfP!vj+O!sE%Q!s/%!s$%g00k=S2<Q1DQ1EQ1FfPO1O1!s5$!t;$RQ1vg00kYS2=g00l9S2>g00mVS2?g00o3S2@g010SS2A!tC&g0127S2BQ1FfQO1O1S2Cg013[S2D!s:+O3!t6$2=Q2>g015<S2EQ2@Q2C!s>,Q!s9$g016YS2F!sa,!sG-?g018@S2GfQg019`S2H!sN,2!sN-Q!sI&;IS2I!sI;@g01<nS2J!t:9Q2@f0!s83g01>YS2K!sY;!tE%@DS2L!thAAmS2M!sIACVS2N!sI0g01EAS2OQ2>!vr$!s$74i211z!z~$1fBQ1GfNO6!xM&QQ1v!uD/Q!x4+Q!x/%!x}$S2PQ!x&%!s5$!x&/!wj%Q2P!s95F!sW,!v13PQ!wn%P!ua8PQ!wi%!sD7@Q!wd%!s~7@Q1G!t}%Q!sX1K!tX@L!tX@M!sD@N!sD2!wOAQ2<Q1HQ1!z?,!s5$!wP$S!~4$=!{u%EaS2Rg01G>S2Sg01H^S2TQ1FfR!u;'S2U!sT+J<g01KYS2VQ!s%4g01L8!s['!sa'Wg01LWQ2W!#M0$X!vb1HQ1Df0Q1Gg01N:g01NW!#N#&!xg%1X!#]e$2!s0$3O1O2g01O4fTg01PQS2Yg01Q1Q1Df1f0O4O2i221xi233ridi243offn011220003000020123124!wf%!vd04i251b!z}$5f2Q1J!z}-R!vS+Q2RQ2SQ!vD%!}>4!uX+Q!t'3g01QOS2Z!#9H7Wfrfqfpfofnfm!#9H/!#>8'Q!#^N&!#[,6:!#QN/1:!s/1:!#U'$2[!w[%!#`T,S2]!wy1!s$$2S2^!t::!tC-!sa%S2_O1S2`!sg/S2aO2S2b!#:E-!#:?-OOfVQ1ofUQ1pfT!#;B6VfV!v-,flQ1Z!#;L+!#@+'2^Q2b!t09fWOOfUQ1tfTQ1pfS!t2'g01S4S2cQ1=!#d#,2!s%4:!vk=!v%22Q1`O1S2d!uo%e!u|/fO!vx2S2g!s95hg01SWS2iQ1=Q2hO2O3S2jg01TJS2kg01U6S2lg01UbS2mQ2cQ1<!u3$zO1S2nQ2i!s7&!t'$!sd$o!sL-:Q1h!t7%p!sQ-f!sQ%!sN$1Q2dO1S2q!s@$eO1S2rQ2iQ2qQ2r!sw%sO5S2t!sv$4O1S2uQ1Ug01VBS2vQ19Q!s+@g01Vo!#dD$2wg01W\S2xQ19fWO2S2yQ2wO4Q!s8%eO2S2z!s8/lO2S2{!su'w!s<&_O2!sK$S2|!sP+pO2S2}!tM1!sV&Q2b!sW+~!sU&iO2S30!t#3[!sN'31O4O4S32!s?&VO2S33!uY7!sa'c!sa+!t`'kO2S35!sN3]!sN+6!u2+nO2S37!s~9a!sV+8!s8&gO2S3!sN4YO2S3:!sQ&;O4S3<O4O4Q1p!we=!sb'd!t2+=!vP&1ZO2S3>!sO3^!sO+?!u3+oO2S3@!t#9!w>+3A!s8&hO2S3B!sN3!t<$C!sQ&DO4S3E!t-+qO2S3F!u5>Q2!te,G!u6'[O2S3H!t63\!sO+I!t-+mO2S3J!u69`!sV+K!s8&fO2S3L!sN3XO2S3M!sQ&NO4!yS%OO4S3PfU!#nK6!#kL'S3QO2S3R!#4Y1O7S3Sg01X>S3TQ1?Q1>O1S3U!t?$>Q2jO2S3VO2Q1CQ3Ug01XXS3WQ1SQ1tO2Q3VO3dQ3Tg01YZS3Xg01Z:S3!y;$Z!sZ$!s9$ZS3[Q2jO1Q3Y!sW%Q1?g01[ZS3\g01\:S3]Q1DO2S3^O1S3_Q2xQ3^Q2YQ!s?$Q2tQ2uO4O2S3`!t\&_g01\fS3a!t$&`O3dg01]WS3b!to$!uX%fSg01_@S3cQ18Q2bg01_eS3dQ2q!s7$sO3O3S3eQ2VQ2WO1S3fg01`PQ1@O1g01a0Q18g01aY!s-%b7f0O1O4i262bspB0126S3gQ1[!#43$c7S3hQ!uM$d?S3iQ1AO2S3j!uB$iQ1Ag01dhS3kg01eQS3lQ1<!xS$of0!|Q=!s+$3NQ3L!#4e$3JQ3KO4S3mQ!zs,!#3{&!w{$nQ3I!y6%oQ2y!sn1=Q2{Q!|j$3@Q3E!sM%p!}zC!#60$S3qQ3>Q!#5i$!#5_&34Q30Q31O4S3rO4S3s!tY&rO2S3t!tL1GQ35Q36O4Q37Q!#3E$O4O5fVQ!wj%1t!{0&2uO2S3uO3fUQ1pO5fTO4O2!w9$2Q3hQ1TQ3SO2S3vg01fAS3w!#EP$!#je4!#>x13x!#DQ+!t9&!#JF1R!sN%y!#JF%!#E~$3!#GY-E!s`&3y!s<7!#JL$!s]%!#H6/!#yS%1gjS3zfR!#JW%!sO'!sQ5Q!sL%I!sLB!#Jd$!t>7[O1S3{!sV4K!tn?!tC&L!tiHM!sLHN!sL4!#Jz>Q!#Ir6!s%o3!#Al3!s$SS3|Q1[Q3ef1!#4~$!uE$Q2xQ2>Q3{O2O2S3}g01iHS3~Q3e!#Gx82_!s}240Q1yQ3xg01joS41Q3|!#KX%kOS42!|P$!#Hr'yg01kmS43!#52$O2S44!#B,$2!sI+Q2a!s9&g01lWS45Q2bQ2qQ2sO3g01n=S46!sK+6!uC$DQ40O2O5O:g01ogS47Q3vO1O;Q!#Jy6!#4X5!#4E5Q1_O2S48!#4F%!#4C2!#3n+!sS%e!#;Z&49Q3H!#4\1!#4Y+3sQ!#3f5H!#3f1S4:O4!#J,@S4;Q3PfUQ!#;j3Q!#I@;!#IO7:!s24!s8+|O1S4<!x[/=O1!s$AS4>Q!#I'$4>O2O3S4?g021HS4@g0224!#HR%!#Hp-!s{$!#HE&<Q1G!sA-<O1S4A!#Hc,1aO1S4BQ4AQ2iQ!s/$!t5%CO4S4DQ2uQ1U!v7&XQ19g022fS4Eg023DS4F!yz$[Q1[O3S4GO1S4H!#?n6!#PO-:Q1k!u_7IO2S4J!#Oy6!sm+rO1S4KO1S4LO1S4M!sc,NO2S4On010!s#$20000S4P!#@}3Q3TQ!#@m'4?O2S4Q!#@m&Q!#@h$3RO2Q4QO3dQ!#@S&Q3[Q4?!#@N-!#@14!vK$O4O2S4R!#@1&Q3a!s^%4RO3dg0241S4S!zd$h!|S$!|K'!#<l$4:O4S4TfVf0!zf52i271y!zk$7!wR%Q4EQ!wH'g025SS4UO3S4VO1!#<9%3RQ3dQ4BQ18Q4CO3O3!s?-uO3!vN-101Q4Pg0268S4WQ4HQ3QQ4IQ4NQ2u!y/$C!~y'!wo$X!s4'NO2O9O4g027^S4YQ3XQ2m!to$R!#31F!}q0;Q39!#@o%7Q38O4S4Z!~>-~Q48!~8$O4Q3M!sa0!#3+$!#?|&3r!#K[E!#B&%S4[Q3>Q3KO4!#4c+3=Q!#Ax%S4\!#I:'sO2S4]!#3t6!#B&04^O4fWQ1ofVQ1pfU!#3t6_Q1UQ4TfV!x:+f0O1Q4JQ!{,3!#4a:5!#73%!#4g&4O!#4gK!#4X1!#W%B2!|q$!#Az,S4a!}v5b!s95c!#4j&c!#3[$dQ2kQ2lQ!#V`/hO1S4e!#4S,b!#V`%4f!#54&!#VS,!tH$!#4n%!#VK$4`O1S4g!#VK%4g!sb%hO5S4i!#4n%!wx02Q!#Si134!#9$4Q1pQ3OO4!#Mm7!#4#+O2S4j!#Mj44k!#3n0dO2S4l!#3n14OO2Q4l!#3n3d!#3nAi!#3n'm!#3n/dO1Q4m!s^$!#Lo0!~R&2bQ!#Le'4hO3O3S4nQ3fQ!#L+&Q3hQ!#Ko,Q3kQ!#Ke'4ff0Q4T!#Hu,4OQ!#Hj@4kO2S4oQ!#He:!z12!s;-2!$CI64p!s3/q!#E=&U!#dC23{!#E20Q3fQ1[Q4nf0Q3}Q3~Q4n!#Bj2!t&1rQ1yQ4qQ41!#DV$2Q!#BV$4n!#B3+44!z$%!#BF0!s9&!#BA'4hO3Q!#B<$!sA$!#B<'r!#B<$Q47Q4oO1O;Q4Y!#<L$8<S4sQ4Ug029_S4tQ2q!{Q'^!{I&1^!{I%uO2S4vO!tj$1CQ19f0!#J~&2:GS4w!#iD%S4x!#39&S4y!t8%!u,,1GQ4v!u,%y!tm$9Q4x!uN/!#E4$1[O2S4z!sR+6!s_+6g02:eS4{g02;MS4|Q4U!z$-uO3S4}O3S4~g02<9S50Q4U!v<$uO3O6!u1%Q4~Q4xQ19eO3!#5-&_!}\1!#Q~6!#6z1S51!}q%!#Cv%4j!#6;1!#5i9:!zO@!s%5]O1S52!yH+53O!zl354!s955!#5d%55!x-$56g02=^S57Q4|!#5f+2[O1S58!#5H+!sq$!#CV8!tG$2O3Q4uO4S59!#5E5!vI&!#H_64xO2S5:!#H_,!v]/S5;fV!#Bl6:Q4LO1S5!#FG'S5=O2S5>!#:G3!#5[/56O2S5?!#5[2jO2Q5?!#5[256!#5[@!ua$O4O2S5@!#5[-!s^$5@!#BK$>JS5A!{R$!#BN3!s+/!#?I1!#>%$0O2S5B!#?S93q!#?S2S5C!vX&!#>9$5>!#>942i281t!}>$8!{U%f0O!#=['_Q!w6$!vd4!#KDH!#6D6!sA3!s/+5O1S5D!x&'E!za/F!zt3!s$3S5G!{+'G!{+%HQ4@g02?lS5I!za&!#=d-!sy$!z|,!{?0E!sA,4B!uY$jO1S5J!#KQ%5J!t0%KO4S5L!{B&!vD$!#Ai%!#KD&4xO3S5MQ!#J\5:Q!zf/NO2S5!#JD25P!zwBHO2S5!#JD25>O2Q5!#JD35H!zwBL!zw+!#JD/!s^$5RO3dQ!#J?7!zo>5:!ze-!zF/S5SfWf0!zH6!#Jd$S5T!vh&5M!#=k%5>!#JO+5K!#JO,5>!#JO65PQ4WQ5MQ5=Q4IQ5!#JJ&5KQ!#J?'5!#J?%!{O3O!{O[!s5/iO!zlBU!zl'U!yb%VQ4@Q!zg54e!#6`7!{I&W!z`,29O1S5X!z`'X!sG%YO4S5Z!z`6G!#6?812Q!$Z<%5[!tz,\O2S5]!#R_9:Q4K!uQ1^O2S5_!{33`!{3BVO2S5a!{33OO2Q5a!{34V!{3BZ!{3+b!{30VO1Q5b!{3&!y|+4!#Di&5O!y|-Y!y|/O!y|8`Q4WQ4GQ5NQ5\Q5^!y|'Y!yy'\O2!s1'^!z+&!#Q@aDQ3B!#Q@%@Q3AO4S5cQ!#Ob+!#Q@$?!}+%:!}T1!#]F$!#P]%4\O4S5d!#QCD!#RV&>Q38O4!~?,3q!#jM&S5eO4S5f!#:@%tO2S5g!u+1G!#Rc4S5hO4fXQ1ofWQ1pfV!#Km,5i!#QF'5j!zy$SfW!ws%f0Q5]Q!yu3!#R-:5!#E'%4sQ4UQ!#F3/G!#F3&!|Z&kO2S5l!#F31[!#Ev'5m!#Ev55lO2O2Q5m!#Ev%1[!#Ev/z!sG'!#Ek$!s3$6Q4{Q!#Ea15kO3O3S5nQ!#EY'!s9$!#EY&5n!#Lv$!#EY+5j!v1%5]!up2!#Dv<{!}[1o!#4-&o!uu%pQ!#Cu-!#`E'2nO2O3Q5WQ5kO4S5q!#3R&SfW!#:r6!#3<'O2S5r!w]4!~Q1pO2S5s!~Q3]O2Q5s!~Q4p!~QBq!~Q+t!~Q0pO1Q5tO3dQ!#BRF!|[25:!|[&S5u!|^4[!|^3O4S5v!|^,5fQ!{n55B!{n2!{k$5r!{k4!#;S%8!xl%f0O!{2>d!{2'd!x;%wO2S5x!{22e!{2,!#N&65x!{2%!#N&&1e!{23x!{2/x!{2;w!{2%z!{2-w!{2/zQ1e!{20!#5UO1Q30!#4?$2}Q3!w8${!w+-~Q48!v~$O4Q3C!wu1!#5U$!#4r%!#4a$|!#5UDB!#5U+AO4!y3,4[!#zJ&!#_l'uO2!x\3!y76}O4fYQ1ofXQ1pfW!#4a30S5~!sg&!yc%!#5~%!y94!#PAE2!s27!s%2c!~t-6!$h8,!s9'1!s952!#3B%62!z,$63Q!#P915DO1!#Gu+!si$!#P68!t?$2O3Q5wO4S64!#P65!}/%!#:H&5hO4S65fX!#?t6!$sW-66!|`4!#4'/63O2S67!#4'2rO2Q67!#4'263!#4'@!u/$O4O2S68!#4'-!s^$68!#4'K!{115:!{1:!z\+5!z\'!{?1!vI&!z$%66!z$5!#3a'zQ1e!#OS,5~Q!vz$!v[4Q!#WEb:Q!#W=,69!yj5:!s95;!y}';!y}%<!y}0!#No-!sd$!yx-XQ15!z@09!#W5-6=Q2uQ5i!x~1<O2S6>!x~266O2Q6>!x~4<!x~B=!x~+?!x~0<O1Q6?!x~[B!x~-!#4j&!#3V=!xT'!#7K$1ZQ4}O3S6@Q1_!#ao%6@!#_43ZO2Q!#`/'!#8P-1Y!s>050Q1Z!#^k&Q46!sF16O5g02@^!yk&!w2%1TQ5iO2O4OBOBi293sfEpB2129OB!s-%!#G7%!#nB$!#NL$]!#m|5eQ4Gg02B<Q!#a6&6AO6OB!se5!#IV$3YQ4JQ5!#n}DeOB!tY'!st,;Q!#y_&!#o/3!t[%!sN4!#u['2m!#pH9!sm74GQ!u=%!tI+!$LW[fQ1g!$J]\U!$J`I!t5%!$J`O!u`$i2:2C6!w,$:i2;2C1!s2$;i2<3_H!tU%<!s+$:i2=3_H!{/%=f1f0O2n20!vj%1012!vs&i2>1H!sK$>i2?3_H1!s3$?!sX+1!sX3!sS'@3_H!s3%@!sSEA2_!t4%A!sRC!s+$;!sLC!uG=!t@'B2WF!s2$B!sR?2!sR$C3BRK!sS$Ci2D3CNT!s3$Di2E2MR!s2$Ei2F2s!#`y$Fi2G1m!s1$Gi2H2fc!s2$Hi2I1!tB%Ii2J2x!vi%Ji2K2t6!s2$Ki2L2t5!s2$Li2M2t4!s2$Mi2N2t!x-%Ni2O3s1!sc%Oi2P3s1!uL%Pi2Q2s9!s2$Qi2R2s8!s2$Ri2S2s7!s2$Si2T2s!t<%Ti2U2s!t<%Ui2V2s!t<%Vi2W2a!sV%Wi2X2a!sV%Xi2Y2a!sV%Yi2Z2a!sV%Zi2[2a!tl%[i2\2a!ym%\i2]2a!tw%]i2^2a!tv%^i2_2s!s>%_i2`2t!sV%`i2a2t!s>%ai2b2t!sV%bi2c2tp!s2$ci2d2g!s2%di2e2s!s2%ei2f<CEIL_RANGE__!x&$fo").
Qed.

Lemma ram_disp_live : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (st : mstate) (rid : N) (off : Z),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkLive rid off ->
  0 < conc st (rid, off) -> conc st (rid, off) + 4096 < 2^64 ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (conc st (rid, off) + 4096))
                                   (Z_to_bv 64 (conc st (rid, off) + 4096)) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (Z_to_bv 64 0x2513c) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25118) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1z (kr_t_RF_am_H ()) [] "#%qop%1p%2p%3p%4p%5p%6p%7p'2g0000p,4CE__O1g001]!s4/3DS10g003gS11g004ES12Q!s%1g004jS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%sg005OQ!tk$6;S1;!tb$!tZ&<O1S1=Q1:O2Q10Q11Q!t^%>O1S1?!sc%6`S1@!sD'5!s^%AO1pB1000S1Bg007Bg01Q1S1Cg00:bS1Dg008cS1E!vI&p,4RN__f2f3O4g00:HS1FQ!sM$;@S1Gg00=0S1Hf!tf$g00>LS1IO3Q1Fg00>jS1Jg00@MS1KQ1Hf4!sL%2C`S1Lf3f2O2O3g02ECS1MQ1Ig01O4S1Nf5g01PQS1OQ1CQ1Df4f3O4O2O2Q1Mg00aCS1PQ1Nf6Q!sI+5f4O4O2g00UCS1QQ!x<4Q18O1!s$/S1RO2g01NWQ!sV&!v|&S!s6$!xJ$TO2S1UO2f4Q!v347f8!v3$CNS1Vg00CiS1W!sJ&f8O2Q!s<$ETS1X!sY'8f9O3!s>%G=S1Y!s>'9!sT'HjS1Z!sT6JUS1[!s7$2g00LAS1\!s4%!s$'g00MmS1]g00OFS1^g00PbS1_Q1FQ1_f0g00QiS1`g00SCS1af>fYfXfWfVfUfTg00T]S1bQ19Q1RO2S1cQ!s4&!w-$:!w-,9f8O4O2!sM$O2S1dQ1d!sR%g02:GS1e!vf%2S1ffPfOfNfMfL!st'!w-%;Q!{5&!s++!w@&gO1S1h!s2%i!s,%jO1S1kO2S1l!t5'0UaO2S1m!s6+WKO2S1nfJfIfHfGfFfEfDfCfBfAf@f?OOf=!tO1!tR+!tX+2!s/-!tg/!~T$oO1S1p!yL'q!s,%rO1S1sO1S1tO1S1uO1S1vO1S1w!yy+2S1xf<g00Y1S1yQ1:O1S1zf;g00YSS1{Q1^O1O7O3i203ms'pB0120Q1`Q1af=!we,fSQ1cfRfQ!vo,fKfJQ1mQ1n!uj9f>OOf<!ul4!wC/t!uG'|!u#/}f;Q1zf:Q!tm-f0Q!{@,:!zj$Q!{;,;f<!ze$Q!{6,<!sJ&Z!sJ5[!s2$2Q1\!s/%!s$'!sz1<f=!sz3=!sz3!sJ,[!s2$!sz$!s/$!sx']Q1^Q!{j,!vw&Bf]f\f[fZfYfXQ!{P2>!{P,=f<!{P0~Q1~Q1ffTfS!wR%Q1l!wI&!wY+!wS1OOfAQ1xf@Q1zf?!vp/!xX0A!t],fWQ1c!xc'!x`,!t5&!t38fBOOf@Q1}f?Q1zf>!x#3!vr+>f?!#3U&[7S20Q1^f@g00\US21g00^9S22!sS'?O2O4!sS%_hS23!sS$Q1PQ21Q!#6\2<O1S24!yd&25!y^$26g00a`S27f?O1!sq$Q!slA;!z\-!~m%28O1S29!z\+1S2:!t'%;g00cES2<!t'+g00diS2=!t0?i!sp,O2S2>g00fCS2?!tp-=!tpB;Q!#4M$!sp1@g00gkS2A!sp&!vz&!u_?29O1S2B!sp3Cg00iQS2D!sp%!|'0!{p+A!{p3@fA!{p+@!sE%\!s/%!{pAFfaf`f_f^f]f\!{p3B!{p,Af@!{p/2EQ2EQ1f!#4O+!{p,!#4S3!zk%OOfEQ1xfDQ1zfC!{p<E!t],f[Q1c!{{'!{x,!t5&!t38fFOOfDQ1}fCQ1zfB!t511000f0!wb&BQ21Q!{T,A!{T&!za&CQ26Q27fB!zx1CQ2;Q2<!s=-=!s=&>Q2?!s=6@Q2A!s=&!tE%CQ2CQ2D!s:%!xK/!t/%D!tF&C!tF1D!tF&C!t/1D!tF&!s=5!tF$C!tF-D!tF&C!tF,!yi1E!yi3DfE!yi+D!sE%\!s/%!yiAJfefdfcfbfaf`!yi3F!yi,EfD!yi0FQ2FQ1f!#7?-!yi'!#5d3!xd%OOfIQ1xfHQ1zfG!yi<I!t],f_Q1c!yt'!yq,!t5&!t38fJOOfHQ1}fGQ1zfF!yi9!wl$F!x'&E!x'1G!x'&F!wl1G!x'&!s=5!x'$F!x'-G!x'&F!x'1!t,%H!t,&G!sn1H!t,&!s=5!t,$G!t,-H!t,&G!t,'!y01I!y03HfI!y0+H!sE%\!s/%!y0ANfifhfgfffefd!y03J!y0,IfH!y00GQ2GQ1f!#4W-!y0'!~|4!x'%OOfMQ1xfLQ1zfK!y0<M!t],fcQ1!y;+!y8,!t5&!t38fNOOfLQ1}fKQ1zfJ!y0>J!wj&I!wS1K!wj&J!s=4!wj$J!wj-K!wj&J!wj/!sU%L!sl&K!sl1L!sl&K!sl-L!sl&!s:$!xV3M!xV3LfM!xV+L!sE%\!s/%!xVARfmflfkfjfifh!xV3N!xV,MfL!xV0HQ2HQ1f!#3D-!xV'!}i4!wQ%OOfQQ1xfPQ1zfO!xV<Q!t],fgQ1c!xa'!x^,!t5&!t38fROOfPQ1}fOQ1zfN!xV9!w:$N!wQ&M!wQ1O!wQ&N!wQ-O!wQ&N!wQ,!sS%P!sS&O!sS-P!sS&O!s~'!w|,Q!w|3PfQ!w|+P!sE%\!s/%!w|AVfqfpfofnfmfl!w|3R!w|,QfP!w|0IQ2IQ1f!~8/!w|'!|]4!vw%OOfUQ1xfTQ1zfS!w|<U!t],fkQ1c!x/'!x+,!t5&!t38fVOOfTQ1}fSQ1zfR!w|>R!w8&Q!w8-S!w8&R!w85T!w83SfT!w8+S!sE%\!s/%!s$%g00k=S2JQ1DQ1GQ1HfTO1O1Q1D!t;&VQ21g00kYS2Kg00l9S2Lg00mVS2Mg00o3S2Ng010SS2O!tC&g0127S2PQ1HfUO1O1S2Qg013[S2R!s:+O3!t6$2KQ2Lg015<S2SQ2NQ2Q!s>,Q!s9$g016YS2T!sa,!sG-Mg018@S2UfUg019`S2V!sN,2!sN-Q!sI&;IS2W!sI;Ng01<nS2X!t:9Q2Nf0!s83g01>YS2Y!sY;!tE%@DS2Z!thAAmS2[!sIACVS2\!sI0g01EAS2]Q2L!vr$!s$74i211z!z~$1fBQ1IfPO6!xM&UQ2!uD0Q!x4+Q!x/%!x}$S2^Q!x&%!s5$!x&/!wj%Q2^!s95T!sW,!v13TQ!wn%T!ua8TQ!wi%!sD7NQ!wd%!s~7NQ1I!s94!w`%!tU<Z!tU@[!sD@\!sD2!wLAQ2JQ1JQ!#bK$!x/$Q1J!wM&W!~1$K!{r%EaS2_g01G>S2`g01H^S2aQ1HfV!u;'S2b!sT+J<g01KYS2cQ!s%4g01L8S2d!s^'!sd'eg01LWQ2e!#O>$f!vb1JQ1Df0!#cx$N:Q1UQ1Q!#^u&2gQ1NfX!#6q+1f0O4O2i221xi233ridi243offn0112200030000201231!#T7$!vH24i251b!z^$5f2Q1LfTfSO2!zd-V!v=+Q2_Q2`Q!v-%!|}4!u?2NfU!tw,TfSO4O2!tN7g01QOS2h!#9r7[fvfuftfsfrfq!#9r2W!t-,VfUO4O2S2i!#9u'jQ2jQ1f!#?Y+Q!#a]&!#^36!#`y1;!s/1;!#Wp%k!x0%l!x=/m!xN1!s$$2S2n!t::!tC-!sa%S2oO1S2p!sg/S2qO2S2r!#:r-!#:l-OOfZQ1xfYQ1zfX!#;o6afZ!vW,fpQ1c!#;y+!#A#'2nQ2r!t09f[OOfYQ1}fXQ1zfW!t2'g01S4S2sQ1>!uQ$!vY/!#Wp3!vk9!v%22Q1gO1S2t!uo%u!u|/vO!vx2S2w!s95xg01SWS2yQ1>Q2xO2O3S2zg01TJS2{g01U6S2|g01UbS2}Q2sQ1=Q1QQ24O1S2~Q2y!s7'wO1!sd$30!sL,1;Q1o!t7$31!sQ-v!sQ%!sN$1Q2tO1S32!s@$uO1S33Q2yQ32Q33!sw%4O5S35!sv$4O1S36Q1`g01VBS37Q1:Q!s+@g01Vo!#gJ$38g01W\S39Q1:f[O2S3:Q38O4Q!s8%iO2S3;!s8/pO2S3<!su'8!s<&cO2!sK$S3=!sP+tO2S3>!tM1!sV&Q2r!sW+?!sU&mO2S3@!t#3_O2S3A!sQ&BO4O4S3C!sB&ZO2S3D!u\7!sd'g!t4+E!s8&oO2S3F!sN3a!sN+G!u5+rO2S3H!s~9e!sV+I!s8&kO2S3J!sN3]O2S3K!sQ&LO4S3MO4O4Q1z!wh=!sb'h!t2+N!vS&1cO2S3O!sO3b!sO+P!u3+sO2S3Q!t#9f!sV+R!s8&lO2S3S!sN3^O2S3T!sQ&UO4S3V!t-+uO2S3W!u5>Q2n!t5+X!u6'!#4p$IO2S3YO2S3Z!tA3`O2S3[!s]&\!t<+qO2S3]!uD9d!t5+^!s8&jO2S3_!sN3\O2S3`!sQ&aO4!ya%bO4S3cfY!#qk6!#nk'S3dO2S3e!#4j1O7S3fg01X>S3gQ1@Q1?O1S3h!t?$?Q2zO2S3iO2Q1FQ3hg01XXS3jQ1^Q1}O2Q3iO3dQ3gg01YZS3kg01Z:S3!wR$m!sZ$!s9$ZS3nQ2zO1Q3l!sW%Q1@g01[ZS3og01\:S3pQ1DO2S3qO1S3rQ39Q3qQ1OQ!s?$Q35Q36O4O2S3s!t\&rg01\fS3t!t$&sO3dg01]WS3u!to$!uX%fWg01_@S3vQ19Q2rg01_eS3wQ32Q19Q34O3O3S3xQ2cQ2eO1S3yg01`PS3zQ1AO1g01a0Q19g01aY!s-%b7f0O1O4i262bspB0126S3{Q3Y!#4G$c7S3|Q!uP$d?S3}Q1BO2S3~!uE$}Q1Bg01dhS40g01eQS41Q1=!xV$0f0!|b=!s+%aQ3_!#4y%]Q3^O4S42Q!{+,!#47&nO2S43Q3\!y9$44Q3!sn2NQ3<Q!|{%QQ3V!sM%5!~3C!#6D$S46Q3OQ!#5}$!#5s'EQ3@Q3BO4S47O4S4!zs'vO2S49!sq1XQ3FQ!#4V$HQ!#3V$O4O5fZQ!wm%1}!{3&36O2S4:O3fYQ1zO5fXO4O2!w9$2Q3|Q1_Q3fO2S4;g01fAS4<!#F<$!#m\4!#?414=!#By+!t9%!#K/2V!sN%>!#K/%!#Fj$3!#HE-S!s`&4>!s<7!#K5$!s]%!#Hz/!sE$g01gjS4?fV!#K@%!sO'!sQ5Q!sL%W!sLB!#KM$!t>63YO1S4@!sV4Y!tn?!tC&Z!tiH[!sLH\!sL4!#Kf>Q!#J^6!s%o3y!y#/!s$WS4AQ3YQ3xf1!#5%$!uE$Q39Q2LQ4@!#Wu$1iHS4BQ3x!#H182o!sz3CQ1PQ4=g01joS4DQ4AO1!so$kOS4E!|M$x!#Ij'g01kmS4F!#52$O2S4G!#B>$2!sI+Q2q!s9&g01lWS4HQ2rQ32Q34O3g01n=S4I!sK+6!u@$DQ4CO2O5O:g01ogS4JQ4;O1O;Q!#K[6!#324!#4B6Q1!}_$K!#4C'L!#4C3!#3n'!sV%l!#;]&4M!#=#&jO2S4N!#4g1!#4d+48Q!#3q44N!#3q3!#JI@S4OQ3cfYQ!#;u3Q!#I\;!#Ik7;!s24!s8'25O1S4P!xf/QO1!s$AS4RQ!#IG$4RO2O3S4Sg021HS4Tg0224!#Hn%!#I4-!s{$!#Ha&=Q1I!sA-PO1S4U!#I#,1hO1S4VQ4UQ2yQ!s/$!t5%WO4S4XQ36!x[$!v7$kQ1:g022fS4Yg023DS4ZQ19!{u$YO3S4[O1S4\!#?y6!#Pk-;Q1r!u_7]O2S4^!sd4!s%+uO1S4_O1S4`!s[,aO2S4bn010!s#$20000S4c!#A$3Q3gQ!#@p'4SO2S4d!#@p&Q!#@k$3eO2Q4dO3dQ!#@V&Q3nQ4S!#@Q-!#@44!vC$O4O2S4e!#@4&Q3t!s^%4eO3dg0241S4f!zY$|!|V$!|N'!#<l-!{-83Z!{-2S4gO4S4hfZf0!{352i271y!{8$7!ww%Q4YQ!wm'g025SS4iO3O1!#<c%3eQ3wQ4VQ19Q4WO3O3!s?,4:O3!vx-101Q4cg0268S4jQ4\Q3dQ4]Q4aQ36!yQ$W!#3N&!x9$k!s4'aO2O9O4g027^S4lQ3kQ2}!tl$]!#3^F!s+0LQ3J!#AA%HQ3IO4S4m!vU-?Q4K!vO$O4S4nQ3!sv1!#3Y'!#5}'!#\50WfV!x7%o!#Y4%O2S4p!#A&'47!#LrF!#C0$S4qQ3OQ3^O4!#5l,NQ!#B~%S4rO4S4s!#Ae%wO2S4t!xj34p!#5J1O4f[Q1xfZQ1zfY!#4r6uQ1`Q4hfZ!xk+f0O1Q4^Q!|33!#5_:5!#8<%!#5e&4b!#5eK!#5V1!#XCB2:O1S4!#X%,S4!#W{44x!s95y!#5h&y!#4Y$zQ2{Q2|Q!#Wz-1oO1S4{!#5Q,x!#Wz%4|!sL&!#Wm-4w!#62+!#We$4vO1S4}!#We%4}!sb%~O5S50!#5l&!wu/CQ!#U$2E!z'1NfV!z$,UfT!#zD$S51O2!~A2!yx$bO4!#OD7!#5S+O2S52!#OA453!#5B0zO2S54!#5B14bO2Q54!#5B3z!#5B@!uq$!|1$55!#5B/zO1Q55!s^$!#NF0!#3T%2rQ!#N<'4~O3O3S56Q3yQ3{Q51!vM$|Q!#MC,Q40Q!#M9'4|f0Q4h!#JI,4bQ!#J>@53O2S57Q!#J9:!zW2!s;-!#c[-!z1+5!$LF,S59!#Fi&b!#fq55!sI$:!#Ff0Q3yQ51Q56f0!#Dc45:O2O2Q4BQ56!#D^2!tG1;Q1PQ59Q4D!#FG$2Q!#DJ$56!#5$+4G!zk%!#D:0!s9&!#D5'4~O3Q!#D0$!sA$!#D0&5;!#D0$Q4JQ57O1O;Q4l!#>5$8<S5<Q4ig029_S5=Q32!|<,1;!s%<28!vo7>O1S5?!|l&5?!|l$5@O2S5AO2!|D$FQ1:f0Q1f!#4G&S5B!t[%!#7e,IQ5A!uP$5B!u8$!#EG$!v+-F!#;@$O2S5C!sR'4I!s_+6g02:eS5Dg02;MS5EQ4i!zh,5@!zh%Fg02<9S5G!sD$2!s>%6!tq%Q5FQ1fQ1:eO3!#69&u!#9l0!#T77!~y-2iO2S5HO2!#8=/S5I!~i%4gO4fZQ52!#7Y1!#7/9;!{G@!s%45>!w]/J!wp5K!s95L!#7#%5L!w~%Mg02=^S5NQ5E!#g},kO1S5O!#6c+!sq$!#Eo8!tG$2O3Q5@O4S5P!#6`5!#JY$!v3/S5QfZ!#D^6;Q4_O1S5R!u%,SO2S5T!#;;3!#6%/5MO2S5U!#6%15!yu$U!#6%25M!#6%AP!#6%'V!#6%-!s^$5V!#DE$>JS5W!xw$!#DH3!uq0!#@q0!#>r$0O2S5X!#@{%!#@x36!yx04oO2S5YO2!#@Z/S5Z!#M^/sQ!#?j43Z!#[w25[O4f[Q5T!#?m42i281t!}d$8!{~%f0O!#?7'uQ!wv$!wL4!#MvH!#7R6!sA3!s/+5O1S5\!xj']!zz/^!{53!s$3S5_!{E'_!{E%`Q4Tg02?lS5a!zz&!#?@-!sy$!{=,!{X0]!sA,4V!uY$qO1S5b!#N'%5b!t0%cO4S5d!{[&!vD$!#CE%ZQ19Q5HQ1fO3S5eQ!#M65;Q!{N/fO2S5g!#L~15h!{_B`O2S5i!{_3TO2Q5i!{_4`!{_Bd!{_+j!{_0`O1Q5jO3dQ!#Ly7!zC&nQ3`Q!zW'5[O4S5kf[f0!z+6!#LU/5e!#>Z%5T!#L@+5c!#L@,5T!#L@65hQ4jQ5eQ5SQ4]Q5f!#L;%5cQ!#L0'5f!#L0$Q4lQ1DQ2iQ1D!v/%g02E_S5lf0!#9a%1fO2O2!v>$!$-j$!sQ$DQ1V!v`&5lf1f0!sI&g02F<S5!v|$1Df2f1O3O1S5n!$6?$Q!s@+1f0O3O1!sj,2f1!t5+1!xR$oQ5n!sF,3f2!sF0g02FU!tH%f0n20!u{'1!y8$000!vk%!#A{$S5p!u,&5opB1!s>$1!s>$qf0Q4oQ2gg02G6Q1SQ1TO2S5rQ1MQ1IQ1SO2g02G^S5s!s6$TO2!sA'UO2S5t!t]%!u''uQ!sN&SO2S5vg02H:S5wg02HV!t+%f1!vh$000i292Ha!tp$9S5xQ5vQ5w!sf'UO2!t$+!sF$y!wp$Kg02I:S5zg02Ifg02JRQ1Dg02K;S5{!sI$cQ2d!#_S$2Kd!sC%LM!uu$!$e=&Q!sP&dO2O3!w{$LnO2Q2]Q5zO1O3Q3z!s0$g02MZ!wt$O2S5|g02N8S5}Q1D!sB$NVS5~g02O:S60!s;'OeS61g02PDS62Q62g02PdS63g02QDS64Q!sQ&Q61Q!sG$Q!sB%hS65!t{%RS!s-%S6!u'$3O2S66g02SYS67!s9$RO!$lr$T<S68g02TcQ1DQ!sC&SO2Q19O3S6!#TQ$UFS6:O7S6;Q1yQ62!tt$UfS6<!tY7Q!tp9Q!tk$Q!tV$VJS6=g02W!{q$69!tG'!$1D&O3O4Q6:O7O6O8g02WT!sx,!uC$>g02X6f0f2Q3g!#V;$!#3^%kg02Xhf0!{R$2}!#<B$YT!t,$I!|Z$4S6?i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!z#$=!sr$MQ1Pf0!vg$!{,%6@!}N'Q2g!vz$Z3S6A!{B/!zF$=f0Q1Nf[!#O_+ZfYO4O2S6BfTO2i2>7__arith!tK$>i2?7__sat12!s7$?i2@!s7&3!s7$@O3i2A1H!s3$A!#3{%5H!z}$ZPS6CQ2iQ5rQ5uQ5xQ!{l&!zg%!ze'Q5|Q!zT&Q5~!x,9!xk+!sH<!xf@!xP%IO2S6DQ68Q66!xR&S6E!ym-\4S6F!t,VDg02\XS6G!t#,!zGC!tT$9!z$'7O8O8Q6>Q6?!y+%!xx%!xo%!xg%S6H!s`$@!#4m$f1O2Q1V!#3u$!z-$1Mf!x|%!#4$,!xf+S6I!xi%Z!xi,Y!#Q^$S6J!$FO$!x`%!xU%!xJ&2!#Jt$3kQ5eQ3lO3S6KeQ6KQ!#^t$3l!#^tYBQ3@!#^t%>Q3EO!$$-&xO2S6L!#E0+4KQ3=O4O4S6MQ3T!#=00!#^{36J!$8s&6NO2S6OQ3IO4!#F%+46!#x@&S6P!#^yFS!#^y$6QQ3OQ3RO4!#Eg+4q!#zZ&S6RO4S6S!u9&yO2S6!tx13XQ6!#_a+4r!#^y%]Q1xf\Q1zf[!#^y4!vcFU!to'Q3Q!tl2!vY&!u[$S6UQ3K!vY1q!#[Q2Y!y,,XfW!y,%VO2S6WO2!u02!vSC!#d=$S6X!vS$!wG&6!vG$YQ!xK,!v8'3Z!#cV1O4S6Zf\!#A}$f0Q4^Q!#Do2f[Q1zfZ!#ab;!zJ=!v&6!y]5V!y]+[O2S6\!uw<!uG86\!uG4f\Q1x!u';0Q5kf[Q5g!#E$1!#KMK!s5/pO1O1S6]!#Jm=6^!#Jm%6^O2O3S6_Q4TQ!#Jh44{!sE%`!#R}3I!#Ja02BO1S6a!#Ja%6a!s]%bO4S6c!#Ja&kf[!#Ja0!#qY%6d!#S68!s/,s!u75eO2S6f!#qO9vO1S6g!sS,hO2S6i!#KG16j!#I53!#KG/6_O2S6k!#KG2gO2Q6k!#KG26_!#KG@!u|$!|a%l!#KG-!s^$6l!#KG56Zf\f!{L6!#K$0!vh+4i!#Jr+g!#K3+6b!#K3-g!#K366jQ4jQ6dQ5fQ6eQ6h!#K3%6b!#K0%6eO2!s1'h!#K;/4oQ!#K;&Q5lf0Q5C!#K-0!sM%1I!sM/Q6V!#K2'!sM&5pQ5qf0!}+$I!#>he!#=f'Q!#DPXQ6=Q6D!#D1,!#=,@!#Bn&I!uN$!#Bc&1IO3Q!#B^<\!#6l+[fZ!y1%mfVO2!#<q5!#=,$AQ5CQ6C!vA3!v>2g02]?!v=&!vE&!#@^XQ6G!u{,!sSE!#@Y/!vN;!#@<'Q1IO2Q5tO2f0!#?Z9!#Du%YO2Q6CQ4o!uk06HQ6If0Q6BfTfU!#@FA6d!#@F%neQ6n!#@Fb\Q43!#<a%WQ3NO4Q!#>%+!#<a$^!#:_$oQ3A!#9]BB!%66$6pO2S6qO2S6r!#=]'6R!sn%s!#<\B!#A}&O!#A}$!#:,'6XQ3]Q3=O4S6tO4S6u!#@-%zO2S6v!#:S3r!#=A/O4O4f^Q1xf]Q1zf\!#r,,6w!#x+'6x!#<M3!#C+36!$EJ06JO2S6yO2!t=2!#<B,SQ!#Au43Z!#<r1S6zO4S6{f]!#>f'6fQ!#862!#B<:5!#m[']]Q6WQ1c!#lR06N!#lR'6|!#lR26V!#YQ&cO2S6}!#>h$~Q!sP+6[Q6|!#ll%6[O2Q6~g02_?Q1RQ6V!zZ%!#l~06WO2Q!sp%Q4IQ6V!s3%6Q5DQ5E!tp&3S70g02`k!u$'!#l`'70Q6[!#l`/6xQ!v:$6i!uy2!#kj<;!#<h32!#=$96!#<K'71!#=3372!s953!#?W%7!$S:$74g02bO!#kb+!#cC-!sf$!#cC+!sA01!#ku0Q!#e-$75!sI&75!#Tk$S76!#ku5!zY86O!zF66z!#Hk$!#c^3!#?=+O2S77!yt4!#?%/74O2S78!#?%16iO2Q78!#?%274!#?%@!uH$O!sx$9!#?%-!s^$79O3dQ!#k~@!#4?46QQ5X!#3v1!}<-uQ!#3'43Z!vL2S7:O4f^Q77!#3-3!#@:%8!{%'y!{%$Q6Nf0O!}5&Q5<Q4iQ!#w`/k!#w$%1k!yA%;O2S7<!}T11!#>{&5S7=!#w$57<!|W$7=!#w$&lO!#w$,5C!sG'!#vu$!s3$!|x'!#vk-7;O3O3S7>Q!#vf'!s9$!}++>Q1l!}+0!#9AOGQ3F!#7b$49Q46O4!w7-!#9A$I!w%%?Q3[!sa0!#9A5m!$2>+7@!#8X'6t!sh%A!#9;A!#:r'O!#:r16QQ3H!#:r&7B!#98%{O2S7C!y337@!yc2O4f_Q1xf^Q1zf]!#Le4S7!$,v0!za8!#;Y3Q1zQ!z4;!#ywE2!#569!s%/j!#4j-E!#4}4F!s95G!#58&G!zu%HQ!#yr15\O!$1T,!si$!#yo8!t?$2O3Q7;O4S7I!#4x/!#>M$7:O4S7Jf!$?A7!%Jh-7K!}M4!#4Q0HO2S7L!#4Q177O2Q7L!#4Q3H!#4QAI!#4Q'M!#4Q/HO1Q7M!#4QD!{O5!z_+5X!z_%!{B4!{?,7BQ!zR53Z!zR77K!zR5!#4\&!~3$!#xs,7DQ!w0$!vi4!z&C2!#<@/!#T?-S7N!yW5O!yW'O!yW%P!yW0!$G4-!sd$2O3Q!#TG$32!yU&!s/$!sc%QO4S7RQ36Q6w!x_1PO2S7S!x_3KO2Q7S!x_4P!x_BR!x_+T!x_0PO1Q7T!x_?!#4@-!x#8!#:83!#3S;!#9]1q!#7f,Q!#7f$UQ6q!$3^%7U!#62,p!#g7$7VO2S7W!sK9!#B}%qO!v{&2Q7WQ5G!t6$2!t0$Q4I!sq'O6g02c;Q1DQ!#7C&O1Q7V!#Ic&PQ1R!sm&S7Xg02cX!vf$XQ7Vg02d4!#J1$Q1IO3O4O6O6O5g02@^!zG&!x;%1_Q6wO2O4OBOBi2B3sfEpB212BOB!s-%!#Uo%6WQ3YO3f0O6i2C2CF!sD$COB!#V7+1f!sF%!s@'!sh'OB!#M3%4O!w{$!$An7O7O3e!sN5!$Hs'2}!$C/9!sm74[g02B<Q!$53%O6O!tS,!$y3D!$xb9mQ1n!$vh\`!$vkI!t5%!$vkO!uj$i2D2C!wA%Di2E2C1!s2$Ei2F3_H!tU%F!s+$Di2G3_H!{Q%G!#{{$!#{y'1012!v}&!sF$Ai2H3_H!#s5$H!sS+1!sS;I3_H!s3%I!sSEJ2_H!s2$J!sRC!s+$E!sLC!uBEK2W!u{%K!sR?2!sR$L3C!%%$%Li2M2C!sk%Mi2N3BRK!s3$Ni2O3CNT!s3$Oi2P2MR!s2$P!s+$4!s+$3i2Q2s!$2V$Qi2R1m!s1$Ri2S2fc!s2$Si2T1!tg%Ti2U2!#wE%Ui2V2t6!s2$Vi2W2t5!s2$Wi2X2t!t+%Xi2Y2t!xN%Yi2Z3s1!sc%Zi2[3s1!u+%[i2\2s9!s2$\i2]2s8!s2$]i2^2s!$%N$^i2_2s!t<%_i2`2s!t<%`i2a2s!t<%ai2b2a!sV%bi2c2a!sV%ci2d2a!sV%di2e2a!sV%ei2f2a!tl%fi2g2a!z5%gi2h2a!tw%hi2i2a!tv%ii2j2s!s>%ji2k2t!sV%ki2l2t!s>%li2m2t!sV%mi2n2tp!s2$ni2o2g!s2%oi2p2s!s2%pi2q<CEIL_RANGE__!xO$qo").
Qed.

Section BRKNODES.
Variables (x1 sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
          (m : word -> option byte).

Definition rbrk_regs (a0 : word) : _ :=
  mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Lemma ram_brk0_node :
  impl psegs (at_node psegs) (enode (NBrk 0) dec_brk0)
       (epost (fun r ms' => ms' = MS (rbrk_regs (Z_to_bv 64 r)) F (Z_to_bv 64 0x25158) fc None m (seg_rom psegs) /\ 0 <= r < 2^64))
       (MS (rbrk_regs (Z_to_bv 64 0)) F (Z_to_bv 64 0x25154) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold rbrk_regs. apply impl_enode. step_ecall. split. { at_node_solve. }
  intros rsp r Hdec. apply dec_brk0_Some in Hdec. destruct Hdec as [-> Hr]. unfold eff0.
  rewrite nret_MSsvc, mkR_set_a0, apply_mem_none, lit_add_lit. replace (0x25154 + 4)%Z with 0x25158%Z by reflexivity.
  apply evt_done. split; [reflexivity| exact Hr].
Qed.

Lemma ram_brk_node_at (pc : Z) :
  (pc = 0x2513c \/ pc = 0x25178) -> forall cur req, req <> 0 ->
  impl psegs (at_node psegs) (enode (NBrk req) (dec_brk cur req))
       (epost (fun a ms' => ms' = MS (rbrk_regs (Z_to_bv 64 (brk_res cur req a))) F (Z_to_bv 64 (pc + 4)) fc None (brk_mem m cur req a) (seg_rom psegs)
                           /\ match a with BrkGrown => (req <= alloc_ceiling)%Z | BrkSame => True end))
       (MS (rbrk_regs (Z_to_bv 64 req)) F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hpc cur req NZ. unfold rbrk_regs.
  destruct Hpc as [-> | ->]; (apply impl_enode; step_ecall; split; [at_node_solve|]);
    intros rsp a Hdec; apply dec_brk_Some in Hdec; (destruct a; [destruct Hdec as [Hdec HceilB] |]; rewrite Hdec; unfold eff0, brk_res, brk_mem, zeros_of;
      rewrite nret_MSsvc, mkR_set_a0, lit_add_lit;
      [ destruct (brk_new_pages cur req) as [[lo n]|]; [rewrite apply_mem_zeros | rewrite apply_mem_none]
      | rewrite apply_mem_none ];
      apply evt_done; (split; [reflexivity | first [assumption | exact I]])).
Qed.
End BRKNODES.

Lemma ram_bu_mid : forall (sp gp tp t0 t1 t2 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc
    (m : word -> option byte) (cur : Z),
  0 < cur < 2^64 -> cur mod 4096 = 0 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a2' m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 0) a2' a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 0x25178) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 cur) (Z_to_bv 64 4095) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25158) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until cur. intros CR CAL TC MI.
  pose proof (munch_refl [(RCTX + 920, RCTX + 928)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (land_neg_aligned cur CR CAL) as AL.
  assert (AL' : Z.land 4095 (bv_unsigned (Z_to_bv 64 (0 + - cur))) = 0) by (rewrite Z.land_comm; exact AL).
  change (cur mod 4096 = 0) with (pgal cur) in CAL.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (388560 + 912) with 389472 in TC. change (388560 + 920) with 389480 in MU. change (388560 + 928) with 389488 in MU.

  st1. st1. rewrite ?AL, ?AL'. st1. st1.
  replace (0 + cur) with cur by lia.

  st1. st1. st1. st1.
  replace (8192 + cur) with (cur + 8192) by lia.
  apply evt_done. do 2 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. exact TC.
Qed.

Lemma ram_bu_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) (q0 : byte) (q1 : list byte) F fc
    (m : word -> option byte) (cur : Z),
  0 < cur -> cur + 8192 < 2^64 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)] ->
  evt psegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 0x2519c) sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192))
                                   (Z_to_bv 64 cur) (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 50) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 rmmap_entry) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 (cur + 8192)) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x2517c) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1z (kr_t_RF_am_H ()) [] "#$]/p%1p%2p%3p%4p%5p'2g0000p,4CE__O1g001]!s4/3DS10g003gS11g004ES12Q!s%1g004jS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%l0Q11Q!t5':g01`PQ1:O1S1;g005OQ!t|$6;S1<!ts$!tk&=O1S1>Q19O2!sj'!tr$?O1S1@Q19g006`S1A!ss$pB1000S1Bg00:bS1Cg02ECS1Dg00>LS1Ef0O2Q!s5$aCS1Ff1g00UCS1GQ!vC4!s%$!v%$HO1!s$'S1I!s,%JO2g01NWQ!sa&!t}$!s3$7O1O2O2g00[7g00OFS1Kf3Q1Fg00\UQ!t93<!s/-<!um+LO1S1M!tF,!s$$2g00kYS1Ng00l9S1Og01EaS1Pf7O1Q1NQ!s8$J<S1Qg01KYS1RQ!s%4g01L8!t#1S1Sf6O2!sh'0mVS1Tg00T]S1UQ18f2O2O1g01EAS1VQ1OO1O3!s$$4g01QOS1WQ1Kg00PbS1Xg00:HS1YQ1Xf0g00QiS1Zg00SCS1[Q!sw$!u{-<!s%'!s5/!v;2<Q!zb%\!u'1]!s,%^O1S1_O1S1`O1S1a!vM,S1bfRfQfPfOfNfM!tJ-IO1S1cO2S1d!s<'Ff4Q1JO2O2S1e!s;%f4O2S1fQ!sK,EO2S1g!u;1!u2/!x+&hO1S1i!s2%jO1S1kO2S1l!s^%g02:G!sQ%2S1mQ1gfG!sx4!uo+!sq$nO1S1o!uO/p!vg4!vj8!ss2!s%%!|a$q!tl%r!vo/s!s3,!t:/t!t::!tC/!sa6S1uO2S1vfFfEfDfCfBfAf@f?f>f=f<f;OOf7!v0+dWO2S1wf6g00Y1Q19O1S1xf5g00YSS1yQ1KO1O7O3i203ms'pB0120S1zQ1[f9!xR,fL!wt-Ff3!xA+{Q1{fKfJfIfHfGfFQ1pQ1tQ1v!tk9f:OOf6!zl=!vt+]!uo7|O2S1}f5Q1xf4Q!u4&g01S4S1~Q1?!sx$!{Q5!x$;!s;2!wD/=O1S20!tD$2!tQ/22!tf5!s$1S23g01SWS24Q1?Q23O2O3S25g021Hg0224Q1~Q1>Q1GQ20O1S26Q24!s7'2O1O2O3!sI,1\O1!sF-1!sF-1Q!{#$27!vg'!{0$S28Q24Q27Q28!tI%9O4S2:!sK$4O1S2;Q1Zg01VBS2<Q19Q!s+@g01Vo!yN%2=g01W\S2>Q19f:O2S2?Q2=O4Q!s8%GO2S2@!s8/LO2S2A!su'=!s<&BO2!sK$S2B!sP+PO2S2C!tM1!sV&Q1v!sW+D!sU&KO2S2E!t#3>O2S2F!sQ&GO4!t++9O2!uV7!t/+p!t/+H!s9'{O2S2I!t03@!sO+J!t'+NO2S2K!t$8fD!sV+L!s8&IO2S2M!sN3<O2S2N!sQ&OO4S2PO4O4S2QQ1x!wg=!se'F!t5+R!u6'dO2S2S!sO3A!sO+T!u6+OO2S2U!t#9E!sV+V!s8&JO2S2W!sN3=O2S2X!sQ&YO4S2ZO4S2[!sE&QO2S2\!wI@t!t8+]Q!w>5?!sD+^!u-+MO2S2_!u-9C!sV+`!s8&HO2S2a!sN3;O2S2b!sQ&cO4S2dO4!w@%ef6g01YZS2f!{m$22fS2gg023DQ18Q1{Q1{O3S2hO1S2i!#7q6!#3q'^!#3$2jO2S2k!sZ:2Q1_O1S2lO1S2m!s[,nO2S2on010!s#$20000S2p!#5d1O7g01X>S2qQ1AQ1@O1S2r!ud$@Q25O2S2sO2Q1YQ2rg01XXS2tQ1KQ1}O2Q2sO3dQ2qQ2fg01Z:S2uO2S2v!sU$!s9$ZS2wQ25O1Q2u!sR&1Ag01[ZS2xg01\:S2yQ1CO2S2zO1S2{Q2>Q2zg01PQS2|Q!sD$Q2:Q2;O4O2S2}!t\&{g01\fS2~!t,&}O3dg0241S30!#45$c7S31Q1XQ1Z!{x=!s+%cQ2a!#46%_Q2`O4Q!z<,DQ2AQ2^!xS$32Q2?!sa1!~_+eO2S33Q2TO4S34Q2UQ2Z!s[%5!}JC!#5Z$S36Q2SQ!#5;$!#51'RQ2EQ!#4K$S37!zE&RO2S38!sn1]Q33Q!#3m$KQ!~m%O4S39f7f0f6Q1xf5!xb,O2i211ypB0121Q!zp$Q2ig01_@S3:!y|$}g01_eS3;Q27Q18Q29O3O3Q!sD'!zK&2;O2S3<O3!y~-101Q2pg0268Q2iQ1|Q2jQ2nQ2!sq$29!xt$CQ2jO2!s1'nO2O9O4g027^S3=!yT%UbS3>!s1$0MmS3?!z6$XQ!#FP%Q1ZQ1[Q1bfS!#E3+!#?[/5!#?[&3@!#Dv%5O2S3A!sK$gQ1lQ!#C|$H!#?j+G!#A[8OOf8Q1wf7Q1xf6!ve-3!#A6$Q1ZQ39f7!vh'gf0O1Q2kQ!}63!wO53i221b!sm$2Q1W!uZ$zQ2ef6Q2o!}b2Q!#@C;!#@':!#@O4<!sY7!#LO/S3B!s3/C!sB/!s9%D!s95EQ!#@M$3EO2O3S3Fg01TJg01U6Q3>!#@,%!#@H-!sk$!sQ$G!#@K,<Q1\O1S3H!#@S-!tQ$!#@S,iO1S3I!s@$BO1S3JQ24Q3IQ3J!sw%KO5S3LQ2;!~X-!#;^-[Q!#9R2]!}{'!y<$3O2S3MO2!~T$!~p$!#83%!#E_7!#6q+O2S3N!#6]3S3OQ2qQ!#6S'3FO2S3P!#6S&Q!#6N$2oO2Q3PO3dQ!#6>&Q2wQ3F!#69-!#5t&Q!#5o'!u]$O4O2S3Q!#5o&Q2~!s^%3QO3dg01]!yl%!t_%f4!}y'vQ3;Q3IQ18Q3KO3O3S3!#QQ$SO1S3SQ1;g01a0Q18g01aY!s-%b7f0O1O4i232bs!zu$3Q3MQ19Q31Q2xg01d?S3TQ1BO2Q2|Q!s1$g01dhg01eQ!xA$9Q3Gf0Q39O5f7!t]&2oQ3<O3!|/$O5f5O4O2i241x!t2$4Q!#7q$3OO2S3Ug01fAQ1Kf4!#;T6<Q!#Hl2!s2%r!zu3O1S3V!s3/W!#T%$Q1Pf8!#Tx&Q1QQ1Sf7!#TF&Q1TQ3MO1S3XQ!#T3/Q3SQ3MQ3Rf0!#;-$!sB$!xd$OQ3X!#W2$1iHQ3R!u+1<Q!tT1YQ1FQ3Wg01joQ3S!#Vo$1kOS3Z!vZ$R!#59'g01kmS3[!x>%O2!{i%2!sF+Q1u!s9&g01lW!xb$I!x\$g01n=S3\!sH+6!#71%3YO2O5O:g01ogQ3UO1O;Q3=!#@a$8<S3]g025SS3^g029_S3_!yZ$~!s+$k!}@&1k!}@%`O2S3aO2!|j$YQ19f0Q1l!#64%2S3b!t$%!t~-EQ3a!u9$3b!t_$9Q1l!uG/!ub&gO2S3c!sR+\!s_+6g02:eS3dg02;MS3eQ3^!{N-`!{N%fg02<9S3g!sD$I!s>%6!tq%Q3fQ1lQ19eO3!#77&!#9k/!#=`;!s+%O!#3R&!tr$h!#?=%KQ2LO4Q!#=K+DQ2SQ2JO4S3i!#Ey&Q1bO2S3j!sw1!#?H&3@O2Q2BO4S3k!#>_0>!vF'S3l!#>j'mO4!#?^B!#A&$S3n!tZ$`O4S3o!#5r+36Q3h!#A0%!#?^%SO2S3p!#6:83AO2!#A4%qQ!#J>+!#I~%Q1mO2S3rQ2Y!tm%sO4O4!#<DA!tV&!#Av,37Q!#A-4!t/&fO2!#A61S3tO4f7Q3N!#<f1!#<79!#UN@!s%5j!}l/uO!#3b3v!s95w!#;n&w!|0%xg02=^S3yQ3e!#;N,n!#;F/v!#U;0E!sA-u!sA&3!x+$z!#;;0!vQ%!#F2,!#En%!w`'3l!wU&!yA%!vL&!#\S72lO1S3{!uA+2S3|!#@[3!#;-0xO2S3}!#;-13NO2Q3}!#;-3x!#;-Az!#;-'~!#;-/xO1Q3~!#Ir$>JS40!xy$9Q!#IpJOQ2M!}Y0S41!}\1_!yk$O4S42Q2b!vg'!}86f0O2S43!}7$S4!vt+!wR0!|m1!#Jw+45Q!|f+!|M&!#J[$46!|4$3|!|452i251t!|9$5!#4c$f0O5!#6P%3]Q3^Q!#7C/!{S+!s%8LO1S47!zo448O1S49!#7~%49!zt$4:O2S4;!#7~1m!#7~'4<!#7~54;O2O2Q4<!#7~&m!#7~/c!sG'!#7s$!s3$6Q3dQ!#7i14:O3O3S4=Q!#7d'!s9$!#7d&4=Q1m!#7d\YQ!#7Y'UQ2VO4!w^,!#7Y%TO4S4>O4Q!#7N:!#KF'6!#KF%O2!#Pb136!}1$!xi&?!#7OD!za%S4@!tP$!zd$A!zd,3n!u'$J!#7O,TO2S4B!sn1!#Fc06!tf%BO4S4C!{303r!#9:&4DO4S4EO4f9Q1wf8Q1xf7!#7N4S4F!t80!|7%3mO4S4GQ1xQ!{';!#7,B2!z^-!#7,<4!#pT,S4H!{%5I!s95J!#7,%4!#JQ$4KQ!#7$2M!#7$-!si$!#7$8!t?$2O3Q4:O4S4!#K=0!uu%!s2&!~A$3sO4S4MO4S4Nf8!#Jm5!#6b/4O!~U4!#6b/4KO2S4!#Jj23|O2Q4!#Jj34K!#6b@4!#Jj'4!#Jj/!s^$4QO3dQ!#6]SYQ2W!|]0S4R!|`1K!|`$O4Q2NQ!{q7!{O2!#75,SQ!{H+!{$%!#6r$!zl$4O!zl52!#6%%4=Q1mf0O5!~~&4FQ!wR$!w34!#>dE!#>g'!z5+S4T!z,5U!z,'U!z,%V!z,4q!z,0T!#lD35O1S4W!sI&4W!sD'3I!zK&!s/$!t'%XO4S4Y!#>H5!vJ&1Q38Q!#EK$!}\%!}Y$M!#Bl$!#b@7`O1S4Z!zV/[!zVBVO2S4\!zV24OO2Q4\!zV4V!zVBY!zV+]!zV0VO1Q4]!zVK!z7243!z7<!yp%!#5S$^!ye%[!ye=!#:A$1d!#:A,XO3S4_O3S4`!s?$Z!s|$`!#L43dO2!w|%!#Np-c!s9'3g!sc$I!sv$Q3\!sA+6!#=|74XO2S4!#N'2g!#='+!#N'64!#MW$4!#N''g!#='2!#Mx-!s3$!#=',!uZ%c!#<x,XO3O6S4d!#<{&cQ1g!#<{$S4e!#<~VG!#<~+CQ2RO4!~S,!#<~%BO4S4fO4S4g!#=%D7!#=%,!#NN/3nQ3l!#3a'h!#=%D!#5,$S4i!tS$VO4S4j!yw,4@!u-$T!#=%,UO2S4k!sn1!#=%07!#>i9r!#>i'lO4S4mO4f:Q1wf9Q1xf8!#MN;!s+/!{c%4>!{U,S4n!~V$!{G:!#5RB!$&3$4o!#5>0p!#5>&p!#49$q!#5>3iO1S4r!#4v&r!#<C7!#4v%sQ!#4y$t!#<A0!u,%!#?{%!#<,3!#4U0u!}m4!#4U0qO2S4v!#4U2[O2Q4v!#4U3q!#4UAt!#4U'w!#4U/qO1Q4w!#<,WGQ2E!{d44fO4Q2XQ4hO4S4x!#;w3!zE1!#5>+4kQ4lO4!yT$4u!yT5!#;f'cQ1gf0O5Q4dQ!}lY^!}l,\Q36!tK%!sB&D!#Vk'4yO4S4z!}lE8!}l-!#Ha/4@!}l$!uV$S4{!}lE!vl%S4|!tS$!#3U/4i!u'$B!}i-VO2S4}!sk1!}i18!#3Q9r!#3Q%O4S4~O4S50f;Q1wf:Q1xf9!w;,S51!}l2!x?%!~C&!wm4!}MB!#O#552!}J&52!|e$53!}J347O1S54!}4&54!#FL$!}4&55!#?/54g!z>'!tz-!#>y5!$7i'S56O2S57!z34!}E053O2S58!}E3uO2Q58!}E353!}EA!u/$!}E$59!}E/!s^$59!}EX^!|\$!{=24yO4Q2FQ!z='4~O4f;Q57!x[4!|p6!#<d%b!tp%19!#j'%57Q3<O3S5:Q1b!#R'\J!}=+38Q3nO4Q!{4,D!#PY&O4S5;!}:E9!}:-!|F4l!|F&S5<!}:EA!va&S!~x24|!t}$`!}7-WO!$0V1!}419!~q:r!~q&O4S5=O4S5>f<Q1wf;Q1xf:!#Qw55!#}k04z!x?G!}B4!#J--!#Qk4!#Qz9!#<10!}s3@!s95A!~-'A!~-%Bg02fB!#<Q,3!#Ji-!sh$!#v:,<Q!$9\%5C!#I]3!u&%!#3I1S5DQ24Q5CQ5D!t?%EO2S5F!~u&!#5/$!~Y5!#M;1!us13!#TS3!t@1GO2S5H!#6'5I!#360BO2S5J!#36157O2Q5J!#363B!#36AF!#36'K!#36/BO1Q5K!#b@$fn!#3284z!zV&5:O2!yO3!~1,;Q5C!s2$EO3O3S5L!#3%5!t/,!vy$!sJ?5IO2!#4sA5;Q43Q!}L'5=O4f<Q5L!{p5!#4I&5:Q1b!#a~$0!s|05>f<f0!s_;1Q5LQ5Hg02hRQ56Q5G!yH$EQ!#s[$5GO2O5O4O5g02@^!wm$?Q!x=%!u?'1Y!s1%Q51O3eO4OBi263sfEpB2126OB!s-3!s85Q!$+R%z!u}$!$%y7O7O3e!sN6!$'>%Q3>!$'?9!sm72hg02B<!{c${O2O!tQ-!$,}5!$L0/dQ1eQ!$KY%!$,a,GQ!$J0&g00UaO2S5M!s6+WKO2S5N!$HV@w!$,95!#?G%!tX$!$H35!$Gy65MQ5N!$Gy@}!v27i272TC!t?$7i283C!$-Z%8i292C0!s2$9i2:3cur!s3$:i2;1m!s1$;i2<2fc!s2$<i2=1F!s1$=i2>2q1!s2$>i2?2q!sm%?i2@2x!s>%@i2A2t6!s2$Ai2B2t5!s2$Bi2C2t4!s2$Ci2D2t!v'%Di2E3s1!sc%Ei2F3s1!s|%Fi2G2s9!s2$Gi2H2s8!s2$Hi2I2s7!s2$Ii2J2s!t<%Ji2K2s!t<%Ki2L2s!t<%Li2M2a!sJ%Mi2N2a!sJ%Ni2O2a!sJ%Oi2P2a!t`%Pi2Q2a!|\%Qi2R2a!tk%Ri2S2t!s>%Si2T2t!s>%Ti2U2t!u&%Ui2V2tp!s2$Vi2W2g!s2%Wi2X2s!s2%Xi2Y<CEIL_RANGE__!|C$Yo").
Qed.

Lemma ram_b_store : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc (m : word -> option byte) (nw : Z),
  0 <= nw < 2^64 ->
  rw_cells psegs m RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (nw - 4096)) a0 a1 a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 0x25228) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 (Z_to_bv 64 1); C8 w7; C8 w8; C8 w9; C8 w10]
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 nw)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 nw) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x2519c) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until nw. intros NW HC TC MI.
  pose proof (munch_refl [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (388560 + 912) with 389472 in TC.
  change (388560 + 40) with 388600 in MU. change (388560 + 48) with 388608 in MU. change (388560 + 920) with 389480 in MU. change (388560 + 928) with 389488 in MU.

  st1. st1. rewrite ?(unsigned_lit nw) by lia. replace (nw + - (4096)) with (nw - 4096) by lia. st1. change (Z.shiftr 4096 12) with 1. st1. st1.
  apply evt_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact HC| exact TC].
Qed.

Lemma ram_bl_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc (m : word -> option byte) (nw : Z),
  0 <= nw < 2^64 ->
  rw_cells psegs m RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (nw - 4096)) (Z_to_bv 64 nw) a1 a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 0x25228) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 (Z_to_bv 64 1); C8 w7; C8 w8; C8 w9; C8 w10]
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 nw)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 nw) (Z_to_bv 64 nw) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25140) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until nw. intros NW HC TC MI.

  st1. rewrite bv_eqb_refl. cbv iota.
  eapply (ram_b_store sp gp tp t0 t1 t2 _ a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 q0 q1 q2 F fc m nw NW HC TC MI).
Qed.

Lemma ram_brk_dead : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (q0 : byte) (q1 : list byte) (q2 : word) F fc (m0 m : word -> option byte) (st : mstate),
  rmrep st m0 -> munch [(RCTX + 920, RCTX + 928)]%Z m0 m -> wmono psegs m0 m ->
  c_avail_meta_area_count (ctx st) = 0 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> q0 = b8 (c_seq (ctx st)) -> q1 = zeros 7 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x251c8) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x251b0) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until st. intros MR MU0 WM0 CNT TC -> -> MI.
  pose proof MR as (WF & (C1 & _) & _). unfold rctx_head_cells in C1. rewrite CNT in C1. unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  lazymatch type of C1 with rw_cells _ _ _ ?cs =>
    assert (C1' : rw_cells psegs m RCTX cs)
      by (eapply RMallocKit_B.rrw_cells_agree; [exact C1| | exact WM0]; cbn [cells_size csize Nat.add]; intros y Hy; apply MU0;
          rewrite wa_unsigned by (unfold RCTX in *; lia); unfold RCTX in *; cbn; lia) end.
  clear C1.
  pose proof (munch_refl [(RCTX + 920, RCTX + 928)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (388560 + 912) with 389472 in TC.
  change (388560 + 920) with 389480 in MU, MU0. change (388560 + 928) with 389488 in MU, MU0.

  st1. st1. st1. st1. rewrite bv_eqb_refl. cbv iota.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MR' : rmrep (upd_ctx (set_brk BrkDead) st) mX) end.
  { eapply (rmrep_ctx_frameW st _ m0 _ [(RCTX + 920, RCTX + 928)]%Z MR); try reflexivity.
    - unfold RCTX. first [exact MU0 | eapply munch_trans; [exact MU0| exact MU]].
    - first [exact WM0 | eapply wmono_trans; [exact WM0| exact WM]].
    - intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - left. unfold ctx_tail_cells, brk_word, RCTX. cbn [ctx upd_ctx s_ctx set_brk c_brk c_seq]. change (388560 + 912) with 389472.
      replace (wz (2 ^ 64 - 1)) with (Z_to_bv 64 (-1)) by (apply Z_to_bv_eqm; reflexivity).
      lazymatch goal with H : rw_cells psegs ?mX 389472 _ |- _ => exact H end. }
  apply evt_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. exact MR'.
Qed.

Lemma ram_bl_fail : forall (sp gp tp t0 t1 t2 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    F fc (m : word -> option byte) (st : mstate) (old : Z),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> 0 < old -> old + 4096 < 2^64 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (old + 4096)) (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x251c8) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (old + 4096)) (Z_to_bv 64 old) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25140) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until old. intros MR CNT O0 O1 MI.
  pose proof MR as (WF & (_ & _ & _ & _ & _ & C6) & _). unfold ctx_tail_cells in C6.

  st1.
  assert (CF : bv_eqb (Z_to_bv 64 old) (Z_to_bv 64 (old + 4096)) = false) by (unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
  rewrite CF; clear CF.
  st1.
  eapply (ram_brk_dead sp gp tp t0 t1 t2 _ _ _ _ a2 a3 a4 a5 a6 _ s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 _ _ _ F fc m m st MR (munch_refl _ m) (wmono_refl psegs m) CNT C6 eq_refl eq_refl MI).
Qed.

Lemma ram_bu_fail : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (q0 : byte) (q1 : list byte) F fc (m0 m : word -> option byte) (st : mstate) (cur : Z),
  rmrep st m0 -> munch [(RCTX + 920, RCTX + 928)]%Z m0 m -> wmono psegs m0 m ->
  c_avail_meta_area_count (ctx st) = 0 -> 0 < cur -> cur < 2^64 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)] -> q0 = b8 (c_seq (ctx st)) -> q1 = zeros 7 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x251c8) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 cur) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x2517c) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until cur. intros MR MU0 WM0 CNT C0 C1b TC -> -> MI.

  st1.
  assert (CF : negb (bv_eqb (Z_to_bv 64 cur) (Z_to_bv 64 (cur + 8192))) = true).
  { apply Bool.negb_true_iff. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
    apply Z.eqb_neq. rewrite (Z.mod_small cur) by lia. Z.div_mod_to_equations. lia. }
  rewrite CF; clear CF.
  eapply (ram_brk_dead sp gp tp t0 t1 t2 _ _ _ _ a2 a3 a4 a5 a6 _ s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 _ _ _ F fc m0 m st MR MU0 WM0 CNT TC eq_refl eq_refl MI).
Qed.
End WithCeiling0.
