(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import base decidable list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StdModel OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeLaws OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ModelAmb OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ReadBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ReadStage OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StdioDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8TargetPre.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Walk Arr SysStep ITree Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KInv. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KLink. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import KEv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.ProgDeps. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM13. Import MM13. Import MM13.MallocBlocks. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.Malloc_iface. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM02. Import MM02. Import MM02.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr Require Import MrRulesU8.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MrP8 Require Import U8HeapPre U8HBase U8HConv U8TrTail U8SoOk U8RdLib U8RdInv U8RdRules U8RdLoop U8RdEnd U8LfBase U8LfOom U8LfRefused.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U8RdLeaf () := KReplay.lz_vm "##Q%I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW4MrP87U8RdInv7rd_base00C!t=~!t=+6rb_img!t:~!t:$HBase;pristine_in!uS~!uS/d_ivs!t:~!t:,5rb_miC9!t9t3Lib3Mem7mem_invC4ELinuxProcessSemantics?!s<23Run<run_segment!u}|7PlainU84PImg5psegsC8!t9t6RunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!#4@+5Lists7ListDef6Forall02!#4<;4prod00I!#5l<Z00!zEv!xY%U8World9img_clearC!tv;3fst!sC=sndK!uXA1!#8F=Z!#7yH1!t1=list!sk/!sF81!wK25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB>tC4!sB1:!s,%_dec;Z_lt_le_dec!tH26Specif7sumbool!xm/!th-2eq00C!#<@?7Z_to_bvK!#;3B2!#63~86U8SoOk<!#5%%_none!zrv6Common7RunDraw:atop_range!#7Ny8RunConst4ATOPK!wk;1!wkA;bv_unsigned!yb<>pow_pos_nonneg!|<@1!sl<3pow!yb84True!{M>:pow!tI&I!{9'9micromega:ZM!s1';!s_%!w&$!zv4!}$30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE!#6V=!ur$!uRG5!t\I3!sqF3!wp<8B!sJ&C!za@CZ!sT$Checker_sou!xM?!#7#$K!sFA1!t@A=!t@0C!{=<4findC!}V77and_!zE5!#3j%or!#8q95False!u54!s],!u/,!#@#$4List2In!sW<2!#@YB!#<4,!sG9!#LW~P88U8LfBase6lf_ivs".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* kitfix4 alias stage: Module OSp := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec expanded *)
(* kitfix4 alias stage: Module OW := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World expanded *)
(* kitfix4 alias stage: Module ORB := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ReadBase expanded *)

Section LEAF.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
Context {rc : runConstT}.
Variable sp0 : word.
Hypothesis Hvsp : valid_sp sp0.
Hypothesis HATOP : ATOP = bv_unsigned sp0 - 8388608.
Variables (path : list byte) (stdin0 : ModelAmb.AmbIn) (fs0 : Fs) (tid : word) (content : list byte).
Hypothesis Htid : 0 < bv_unsigned tid < 2 ^ 22.

Let SP : Z := bv_unsigned sp0.
Abbreviation GRD := (G_rd path stdin0 fs0 tid).

Lemma SPr : 0x7fff80000000 <= SP <= 0x800000000000.
Proof. destruct Hvsp as (A & B & _). unfold sp_window_lo, sp_window_hi in *. unfold SP. lia. Qed.

(* [comment removed for export] *)
Lemma lf_stack : forall M, rd_base SP tid M -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8ReadBase.stack_writable M sp0.
Proof.
  intros M BASE d m Hd Hm.
  pose proof SPr as SPR. destruct Hvsp as (_ & _ & SPal).
  exact (stack_writable_of_base SP SPR tid content M BASE d m Hd Hm).   (* a worker port727: window, no ATOP *)
Qed.

Lemma lf_img : forall M, rd_base SP tid M -> Forall (fun iv => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.img_clear M (fst iv) (snd iv)) lf_ivs.
Proof.
  ltac2:(KReplay.run1z (kr_t_U8RdLeaf ()) [] "#$Qup%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;Q10Q11Q!sD%S18O1S19pB1000g002]p,4RCa1p,2rcp,2SPp,3tidf0O5g004L!sF;1f0O6g0068g007iS1:f1O2g009U!sY;2f1!sY$;@g00<cg00=\g00?G!sW&!u$$@h!s4/BH!s4+O4f2!t/$ChS1;g00DIg00DiS1<Q1<O2S1=Q1=g00EGS1>f4g00G1S1?Q!sF$f0O3g00GNS1@!s8,O3i202ivpB0120S1Ag00GkS1B!sI%g00HKS1CQ!wE4!s%16!w@%!s$3S1DQ!sc-g00HiS1E!s_-E!s%1!s8%!wp&F!ss3G!s51HO4S1Ig00INS1JQ1=Q!u,'Q!u$3EQ!sc3K!sJ7E!s/1!sD24!s`%L!so1M!s51N!s,%OO4S1PQ!te6EQ!sJ'Q!s6'!v%5!s{0!sT%RO4S1S!sx:!vk8!u;8!s+%3!t-3!s$7S1T!vC=!sw/!t-5!t1'S1U!sz3VO1S1WO1S1X!t?5YO4S1ZQ!x<<!ua2!sh6[!xF@!tF$\!sR']!s_/^O4S1_Q!y_?EQ!sY1`!t:7!s+%\O1S1a!sM%b!sZ/cO4S1d!t5C!sY0e!uI:a!sK,!sO%fO4S1gQ!{rB!so2V!sf,h!su1i!tF7hO1S1j!sM/kO4S1l!uHC!sY0m!sE4!xJ5!tF2!}+$S1nO1S1oO1S1p!su,q!t&,!s9'rO4S1s!v%IEQ!sh7t!tr:E!s51p!s\1u!s51vO4S1wQ!#4LDuO1S1x!sa/y!tN4!sE0zO4S1{!w<C!u/5!s2%o!tu/!s$1S1|!yI@!u/2n!sp=O1S1}O4S1~g00InS20Q1=O1S21O3S22O3S23O3S24O3S25O3S26O3S27O3S28O3S29O3S2:O3S2;O3!#:+$JNS2!s-$iS2=Q1Df0O2g00KES2>f0Q1HO!#;i$Kaf1!u=LF!u8>2?!sv$LHS2@Q2>f1Q2?O2Q2=Q2?f1O2O2Q!s?%2!s?$S2A!sB&2O2S2Bg00LhS2CQ19f7g00MBQ17f3O2O1g00MhS2DQ18O1O3f0Q2>f3Q!t?&NJ!#>6%f8f4f5g00P;S2Ep,2rcO1Q2<Q2=!uWL!s%DE!s%:!sA>!s%/U!v]=!vz>!s$Kg00QhS2G!ur&!wD&!s5'!u{~!u{&EQ!u<gO!y#$Hg00SMS2I!{5%SgS2JQ17p,3sp0O2S2KO2Q2CQ1<p,2SPQ2KO3S2LeS2MQ2Lg00TQ!ug'!#<O$2N!s6'!t{%2!#=s/S2OO2S2PQ2>g00U9S2QQ2N!v`&QQ2OO2Q2>Q2Qg00UWQ2N!s9$S2RO2!#GH$!s+%S2S!sX'NO2S2Tg00V4S2Ug00VP!s]%f1O3pB0000i212HapB0121S2VQ2TQ2U!sf'!t$/!sF$Wp-0Q1<Q20g00W4S2X!x`$W`S2YQ!s3&X@Q1<f1O2S2Zg00X^S2[Q1<!sB$Y<S2\g00Y`S2]!s;'ZKS2^g00ZjS2_Q2_g00[JS2`g00[jS2aQ!sQ&Q2^Q!sG$Q!sB$\NS2b!w`%]9Q1<Q13O2S2cg00]\S2dg00^CS2e!t~$!~L$fO4g00^fS2gO7S2hQ2DQ2_O1Q2\!t2:_FS2i!sB7Q!te9Q!t`$Q!tC%1D!~{$_jS2jQ2cO4Q!tF%kg00`Q!se7f3O6S2lO7!th,!tL:kQ2hO7O8O8g00a5!sK,`O2S2mg00aWf0f2Q2Ig00bIS2ng00biS2o!zr%!s6$cIf0f2O2Q2oO3dg00d5!u5$Qf1O3O4S2pi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yf$5i264__p!s4%6!yQ'>f0!#7=%!#5m$Df1O2!tT%!s7'!s3$A!{=1!zA$5!s+$6!#6}$9Q1HO2f9f5f8O4i277__arith!tZ$7i286__sat2!s6$8i29!s6%3!s6$9i2:6heq_SP!s6$:i2;1H!s1$;O5i2<1A!u-$<f0O1!#8u%3O2f6Q2?Q1Hf4g00dTS2q!}J%Q!~y'tidO2S2rO2S2s!sB$r!|W$S2tg00e1S2uQ2C!#>G/!sw$O4S2vQ2vO3S2wQ!sK,P!s:$!s7-S!s73Z!s73_!s73d!s73g!s73l!s73s!s73w!s73{!s73~!s7$g00eKS2xO2!s$7S2yO2S2zQ2sQ2tQ2q!x`&6O2S2{Q2>f6!xD$Q2zQ!s6%7!s6$g00ehS2|Q2wQ2yQ2IQ1=Q2vO2O3i2=2H2!wr$=i2>2H!z-%>f5O5i2?2H0!s6$?!s+$;p,4HtidO5g00fBS2}!so%Q1:O3eQ!#=J,HQ2MQ2LQ2PQ2SQ2VQ!#5S,Q2XO1Q!#5I%Q2ZQ!#58%!#3O9!#33AfQ!~~1~!#4FA!~s<l!t7BcQ2d!#4J&HO2!t?'30!#3wE~Q30!#3w$Q2mQ2!~]%!|h%!|^%4!~R%!~J1!|D$0!~9$f2!#Bp$!#C|$!~J$B!#Bi$!s8%!~J?!y9$9!~J,!~?%!~5%!~'%!}y%!}t'!}o,i2@1si2A1ln200112@00021112A!s'$!sX$@i2B2Hi!s\$Bi2C1!s1%CQ1>f3Q1DQ1HO3e!s4&!#Z@%Q1IO3Q!#Z<&!s4$!sJ$;!{q$A!}n$;!uz$!#5'$K!u}%>f0Q1OO2O2f3Q1KQ1Of1!{l$!{u%!|Z'2vQ1PO3S31!~h0!s:%2!~k01P!~k2!s72_!s73d!s73g!s73l!s73s!s73w!s73{!s73~!s7&!~f8S33O2S34O2S35!~i1Kf!sA$6!#H-$1OO2Q35Q!s6%4!s6$g00fYS37Q31Q34Q2|Q32Q33!~r&1PO2O3O3!~n%!~h&2!y%&!~b3Q!~]%1P!~]%f0!sN&B!xn0KQ1O!xn6P!xn0P!xn3SQ2:!xn-Q!xn-R!xn'QQ1R!xn<SO3S38!xn1!s:$9!xn1!s:$:!xq1S!xq3S!xq3S!xq3S!xq3S!xq3S!xq3S!xq3S!xq3S!xq:S3;O2S3<O2S3=O2S3>!xt1Q!xt%?!xt&RO2Q3>Q!s6%4!s6&7Q38Q3=!s/$9Q3<!xx$:Q3;!xx'S!xx%!xzRS!xz@QQ1R!xz6S!xz0S!xz3ZQ29!xz-T!xz-Y!xz'TQ1Y!xz<ZO3S3@!xz1!s:$A!xz1!s:$B!xz1!s:$C!x}1Z!x}3Z!x}3Z!x}3Z!x}3Z!x}3Z!x}3Z!x}3Z!x}8S3DO2S3EO2S3FO2S3GO2S3H!y$1T!y$%I!y$&YO2Q3HQ!s6%4!s6&7Q3@Q3G!s/$AQ3F!s/$BQ3E!y1$CQ3D!y1'Z!y1'!y3RZ!y3@TQ1Y!y36Z!y30Z!y33_Q28!y3-[!y3-^!y3'[Q1^!y3<_O3S3J!y31!s:$K!y31!s:$L!y31!s:$M!y31!s:$N!y61_!y63_!y63_!y63_!y63_!y63_!y63_!y66S3OO2S3PO2S3QO2S3RO2S3SO2S3T!y91[!y9%U!y9&^O2Q3TQ!s6%4!s6&7Q3JQ3S!s/$KQ3R!s/$LQ3Q!s/$MQ3P!yB$NQ3O!yB'_!yB,!yDR_!yD@[Q1^!yD6_!yD0_!yD3dQ27!yD-`!yD-c!yD'`Q1c!yD<dO3S3V!yD1!s:$W!yD1!s:$X!yD1!s:$Y!yD1!s:$Z!yD1!s:$[!yG1d!yG3d!yG3d!yG3d!yG3d!yG3d!yG4S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3b!yJ1`!yJ%c!yJ&cO2Q3bQ!s6%4!s6&7Q3VQ3a!s/$WQ3`!s/$XQ3_!s/$YQ3^!s/$ZQ3]!yS$[Q3\!yS'd!yS/!yURd!yU@`Q1c!yU6d!yU0d!yU3gQ26!yU-e!yU-f!yU'eQ1f!yU<gO3S3d!yU1!s:$e!yU1!s:$f!yU1!s:$g!yU1!s:$h!yU1!s:$i!yU1!s:$j!yX1g!yX3g!yX3g!yX3g!yX3g!yX2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3r!y[1e!y[%s!y[&fO2Q3rQ!s6%4!s6&7Q3dQ3q!s/$eQ3p!s/$fQ3o!s/$gQ3n!s/$hQ3m!s/$iQ3l!yd$jQ3k!yd'g!yd1!yfRg!yf@eQ1f!yf6g!yf0g!yf3lQ25!yf-i!yf-k!yf'iQ1k!yf<lO3S3t!yf1!s:$u!yf1!s:$v!yf1!s:$w!yf1!s:$x!yf1!s:$y!yf1!s:$z!yf1!s:${!yi1l!yi3l!yi3l!yi3l!yi0S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S4!#Lx1i!yl$4!#Lx&kO2Q45Q4!#Lx&k!yl&tQ44!s/$uQ43!s/$vQ4!sA%wQ41!s/$xQ40!s/$yQ3~!s/$zQ3}!yu${Q3|!yu'l!yu3!ywRl!yw@iQ1k!yw6l!yw0l!yw3sQ24!yw-m!yw-r!yw'mQ1r!yw<sO3S47!yw1!s:$8!yw1!s:$9!yw1!s:$:!yw1!s:$;!yw1!s:$<!yw1!s:$=!yw1!s:$>!yw1!s:$?!yz1s!yz3s!yz3s!yz-S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4FO2S4GO2S4HO2S4I!y}1m!y}%J!y}&rO2Q4IQ!s6%4!s6%37Q47Q4H!s/$8Q4G!s/$9Q4F!s/$:Q4E!s/$;Q4D!s/$<Q4C!s/$=Q4B!s/$>Q4AQ2|Q4?Q4@!z-'s!z-5!z0Rs!z0@mQ1r!z06s!z00s!z03wQ23!z0-t!z0-v!z0'tQ1v!z0<wO3S4K!z01!s:$L!z01!s:$M!z01!s:$N!z01!s:$O!z01!s:$P!z01!s:$Q!z01!s:$R!z01!s:$S!z01!s:$T!z31w!z33w!z3+S4UO2S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\O2S4]O2S4^O2S4_!z61t!z6%`!z6&vO2Q4_Q!s6%4!s6%37Q4KQ4^!s/$LQ4]!s/$MQ4\!s/$NQ4[!s/$OQ4Z!s/$PQ4Y!s/$QQ4X!s/$RQ4W!s/$SQ4V!z?$TQ4U!z?'w!z?7!zARw!zA@tQ1v!zA6w!zA0w!zA3{Q22!zA-y!zA-z!zA'yQ1z!zA<{O3S4a!zA1!s:$b!zA1!s:$c!zA1!s:$d!zA1!s:$e!zA1!s:$f!zA1!s:$g!zA1!s:$h!zA1!s:$i!zA1!s:$j!zA1!s:$k!zD1{!zD&S4lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4w!zG1y!zG%x!zG&zO2Q4wQ!s6%4!s6%37Q4aQ4v!s/$bQ4u!s/$cQ4t!s/$dQ4s!s/$eQ4r!s/$fQ4q!s/$gQ4p!s/$hQ4o!s/$iQ4n!s/$jQ4m!zP$kQ4l!zP'{!zP9!zRR{!zR@yQ1z!zR6{!zR0{!zR3~Q21!zR-|!zR-}!zR'|Q1}!zR<~O3S4y!zR1!s:$z!zR1!s:${!zR1!s:$|!zR1!s:$}!zR1!s:$~!zR1~O3S50!zR1!s:$1!zR1!s:$2!zR1!s:$!#<z1!s:$4!zR1!s:$5!zU%56O2S57O2S58O2S59O2S5:O2S5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5A!zU1|!zU$5B!zU&}O2Q5AQ!s6%4!s6%37Q4yQ5@!s/$zQ5?!s/${Q5>!s/$|Q5=!s/$}Q5<!s/$~Q5;Q37Q50Q5:!s/$1Q59!s/$2Q58!s/$3Q57!s/$4Q56Q2|Q!uN$!z^'~!z^;!z`R~!z`@|Q1}!z`6~!z`0~!z`$g00g3!zb%O2O6!s$9g00gT!sK%g00h5O3ei2D2MIpB212Di2E3IMG!s3$Ei2F4BASE!t_$Fi2G1M!s1$Go").
Qed.

Lemma lf_tid : forall M, rd_base SP tid M -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.cell M 0x74258 4 (bv_unsigned tid).
Proof. intros M BASE. unfold OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.cell. rewrite Z_to_bv_bv_unsigned. exact (rb_tid _ _ _ BASE). Qed.

Lemma lf_got : forall s LB M, RHEAP s LB M -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.cell M 0x22f88 8 0x94568.
Proof. intros s LB M HH. exact (proj1 (ssp_of_RHEAP s LB M HH)). Qed.

Lemma lf_guard : forall s LB M, RHEAP s LB M -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.cell M 0x94568 8 (bv_unsigned CAN).
Proof. intros s LB M HH. unfold OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.cell. rewrite Z_to_bv_bv_unsigned. exact (proj2 (ssp_of_RHEAP s LB M HH)). Qed.

Lemma lf_need_locks : forall s LB M, RHEAP s LB M -> OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8World.cell M 0x9458b 1 0.
Proof.
  intros s LB M HH.
  destruct HH as (st & LB0 & _ & _ & (_ & _ & (_ & G & _) & _) & _). unfold RNEED_LOCKS in G.
  destruct G as [[_ B] _]. cbn [cells_bytes cbytes] in B.
  pose proof (bytes_at_rdn (run_segments psegs rc_inp rc_sp rc_mb) M _ _ 0%nat 1%nat B ltac:(cbn; lia)) as X. rewrite Z.add_0_r in X. exact X.
Qed.

(* [comment removed for export] *)
Lemma lf_model : forall X off s mo, OWN X (GRD off) s mo ->
  m_halted mo = None /\ m_vm_lazy mo = [] /\ fd_lookup (m_fds mo) (Z_to_bv 64 2) = Some (FdChannel (Z_to_bv 64 2)) /\ m_fs mo = fs0.
Proof.
  intros X off s mo HOWN. pose proof HOWN as [(L & _ & HKL & _) [_ HG]].
  split; [exact (kl_halt _ _ _ HKL)|].
  split; [exact (ns_nolazy _ _ _ _ _ _ _ (nodes_sound (run_segments psegs rc_inp rc_sp rc_mb)) mo (kl_minv _ _ _ HKL))|].
  unfold G_rd in HG. rewrite HG. split; reflexivity.
Qed.

(* a worker port727 (): the far-end reader, from KL's minv (the leaf tails' stderr write needs it). *)
Lemma lf_rdr : forall X off s mo, OWN X (GRD off) s mo -> m_channel_reader mo = true.
Proof. intros X off s mo [(L & _ & HKL & _) _]. exact (minv_reader _ (kl_minv _ _ _ HKL)). Qed.

(* [comment removed for export] *)
Theorem leaf_oom : oom_cont SP path stdin0 fs0 tid content (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.t_die OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.msg_oom fs0).
Proof.
  intros pb buf cap M s mo x8 x18 x24 x25 x26 x27 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 RI HCAP HL.
  pose proof (ri_base _ _ _ _ _ _ _ _ _ _ _ RI) as BASE. pose proof (ri_heap _ _ _ _ _ _ _ _ _ _ _ RI) as HH.
  destruct (lf_model _ _ _ _ (ri_own _ _ _ _ _ _ _ _ _ _ _ RI)) as (Hh & Hl & FD2 & FS).
  rewrite <- FS.
  lazymatch goal with |- realizes _ (mkCfg (MS ?RR _ _ _ _ _ _) _) _ =>
    exact (ref_oom_tail sp0 [] mo Hvsp Hh Hl FD2 (lf_rdr _ _ _ _ (ri_own _ _ _ _ _ _ _ _ _ _ _ RI)) (bv_unsigned tid) RR M eq_refl eq_refl eq_refl (lf_stack M BASE) (lf_img M BASE)
             (lf_tid M BASE) Htid (bv_unsigned CAN) (lf_got _ _ _ HH) (lf_guard _ _ _ HH) (lf_need_locks _ _ _ HH) 0x14b6c (or_introl eq_refl)) end.
Qed.

Theorem leaf_refused : ref_cont SP path stdin0 fs0 tid content (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.t_die OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.msg_refused fs0).
Proof.
  intros pb buf M s mo x8 x18 x24 x25 x26 x27 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 RI HL.
  pose proof (ri_base _ _ _ _ _ _ _ _ _ _ _ RI) as BASE. pose proof (ri_heap _ _ _ _ _ _ _ _ _ _ _ RI) as HH.
  destruct (lf_model _ _ _ _ (ri_own _ _ _ _ _ _ _ _ _ _ _ RI)) as (Hh & Hl & FD2 & FS).
  rewrite <- FS.
  lazymatch goal with |- realizes _ (mkCfg (MS ?RR _ _ _ _ _ _) _) _ =>
    exact (ref_refused_tail sp0 [] mo Hvsp Hh Hl FD2 (lf_rdr _ _ _ _ (ri_own _ _ _ _ _ _ _ _ _ _ _ RI)) (bv_unsigned tid) RR M eq_refl eq_refl eq_refl (lf_stack M BASE) (lf_img M BASE)
             (lf_tid M BASE) Htid (bv_unsigned CAN) (lf_got _ _ _ HH) (lf_guard _ _ _ HH) (lf_need_locks _ _ _ HH)) end.
Qed.

(* [comment removed for export] *)
Theorem leaf_oom1 :
  forall (M' : word -> option byte) (s' : PState) (mo' : Model)
         (y1 y5 y6 y7 x8 x9 y11 y12 y13 y14 y15 y16 y17 x18 x19 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 : word),
    rd_base SP tid M' -> RHEAP s' [] M' -> OWN [] (GRD 0) s' mo' ->
    realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR y1 (Z_to_bv 64 (SP - 128)) (Z_to_bv 64 0x10800) (Z_to_bv 64 RATP) y5 y6 y7 x8 x9
                                   (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 (Z_to_bv 64 3) (Z_to_bv 64 65536)
                                   x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                              bvmap_empty (Z_to_bv 64 0x14bac) fc0 None M' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo') (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.t_die OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.msg_oom fs0).
Proof.
  intros M s mo y1 y5 y6 y7 x8 x9 y11 y12 y13 y14 y15 y16 y17 x18 x19 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 BASE HH HOWN.
  destruct (lf_model _ _ _ _ HOWN) as (Hh & Hl & FD2 & FS).
  rewrite <- FS.
  lazymatch goal with |- realizes _ (mkCfg (MS ?RR _ _ _ _ _ _) _) _ =>
    exact (ref_oom_tail sp0 [] mo Hvsp Hh Hl FD2 (lf_rdr _ _ _ _ HOWN) (bv_unsigned tid) RR M eq_refl eq_refl eq_refl (lf_stack M BASE) (lf_img M BASE)
             (lf_tid M BASE) Htid (bv_unsigned CAN) (lf_got _ _ _ HH) (lf_guard _ _ _ HH) (lf_need_locks _ _ _ HH) 0x14bac (or_intror eq_refl)) end.
Qed.
End LEAF.
