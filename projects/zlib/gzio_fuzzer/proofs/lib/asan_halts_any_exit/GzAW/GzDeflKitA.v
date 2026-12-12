(* SPDX-License-Identifier: MIT *)
(** * GzAW.GzDeflKitA — a live compressing handle across a stream call, ASan segments

    Plain GzP/GzComp's handle kit for deflate / deflateParams callers (zkeep and its laws, owned_in_live,
    win_apart, rel_defl, gz_ok_defl, out_ok_defl), over [asegs] and with the handle's own flag ([zrd], no flag
    function).  GzP/GzComp is not in the ASan tree, so the lemmas are copied here; the proofs are plain's.
    Used by GzAW/PGzsetparamsA (deflateParams). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Arr ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzFrame GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzP Require Import GzCall.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzDeflKitA () := KReplay.lz_vm "##yDI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C!sF15Logic3iffC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit3Lib3Mem8bytes_at!ssc6ImageA5asegsC!uI;3appI!uF8and00C56Stdlib6ZArith6BinInt1Z3add!sC<6of_nat!tC<6length!sF,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&>iff_Tran!y'%!w`g5wr_!uK/!tI'>!u'+_Prop@and_iff!t{>!u],Freflexive_proper_proxy!sY?I!sY,!sc0!s\7!v43=iff_R!s\'!t4??eq!t`1!v_f<!{A'_app!|S88!x[$d_r!}9<3na!}853Nat3addK!{/<1!zj<2le!#4F=Z!s`>3pow!sa@2!tC>t!#3K8not!}D82eq00C4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!x/g2waK!~2<!#6Z%!uk44Znat5Nat2Z9is_nonneg!v8<>pow_po!sN'!v'84True!#4J=:pow!sf&K!vk;1!yx<:comparison!t2>7!sL%e!v-<!#8z$1I4!sg&9micromega:ZM!s1';!s|%!wU$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#;h<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!vY<8B!u#&C!y&@CZ!sT$Checker_sou!w6?bool!#B8-!sF81!t@A=!t@0C!y~<4find!{WB2K!{WM2!w[D5Psatz06!sOK!wc=3nat!sEC1!u2N1!}c@3!#E~F!zuF!zNF7!|ZF5!{dI5!uJ@!|QJ1!#:w76!#=o$!yr+!#6M%:!s,%_dec;Z_lt_le_dec!{U26Specif7sum!{U'!uiD!vXF4!#=p<sub!#:e=7inj_ad!uD,5Lists4List:!#FY$_app!#<`cArr5u8arrI!sp^2Gz6GzDefs4gzst00C!ssa;GzContracts5gz_ok!swn6out!sxe5GzRel9comp_l!#Isa!v]-zlen!sqi6b_data!ssi5g_out!tgjg_siz!vOj5s_ain!tgmtrm!ssjs_a!vQmx_nex!ssj3g_x!uZln!uZl7out_p!stk:in_advanc!z#let_zK!~Digz_z02!ztlmod!u\j8GZ_WRITE!sujg_directC:!su]4GzAW:!sw$lKitA7!s/&9lput_lenA!#C@J4!#=F=3Pol01!#Sq?3!#82ilp!~vnhave!#?J<mul!sC=o!#>}`!#<E17POS_MAX!|}jx_pos!tmn6in_in!w>j4g_fd!}ulwa!tfk5g_how!#76ig_star!thmeof!vQlpas!#9mjg_level!sti:g_strategy!tmlrese!#BYmkip!ssmeek!#3f<eqb!ySmrr!vojGZ_READ!~glin!#d{8or!#rC-!#N|$7ListDef6Forall!#h23!#V&,sn!#3glpath!zMlagain!#RWD5!sIE!#YhK5!sOK7!#YSM3".
Local Open Scope Z_scope.

Section DeflKit.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).

Lemma gzbytes_appA : forall l1 l2, gz_bytes (l1 ++ l2) = gz_bytes l1 ++ gz_bytes l2.
Proof. intros l1 l2. unfold gz_bytes. apply map_app. Qed.

Lemma u8arr_appA : forall m a l1 l2,
  u8arr asegs m a (l1 ++ l2) <-> u8arr asegs m a l1 /\ u8arr asegs m (a + Z.of_nat (length l1)) l2.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzDeflKitA ()) [] "#$N>p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1g002;Q10Q11Q!sD%S17O1S18pB1000g002]S19g003;S1:Q!sD%;Q1;g003[S1<g0044S1=g005AS1>f3f2g006NS1?Q17f1f0O3S1@O4g006kS1AQ1=Q!sN%f1O4S1B!s7'g007FS1C!sg$7cS1Dg008CS1E!so$O2S1FO1S1GO2S1Hf0O4S1IO2S1JO2g008cp-0Q!t`$9]Q!t6+4f3Q!tY%2f1O3S1KO4S1Lg00:NS1M!sI+DQ!t6$Q1KO2O!tg$NO2!sm$!sp-f2O4S1O!s7'Q1C!sa-f2O2O1S1PO2S1Q!uS%RO2S1SQ1N!tq$;XQ1LQ1Sf0Q1NQ1Ng00<J!u++==!s1+>3O3Q1NO4O6!tQ'OQ!t{-PO4O2S1T!s@$R!s@'Q1QQ1G!sA%UO2S1VQ1Vg00>!v8%VO2O9i205lemmapB0120g00?O!wU+f0O5g00@`S1Wg00A>S1Xg00A]Q1F!uZ&0O2S1YO2S1ZQ1XQ1<!tQ$S!tk/Df0O1O4O2!tA$i211n!t;$1Q1WQ19Q1CQ1G!vT$YO1S1[O2S1\!s?$!ss4f0!sn-21z!sn$2g00B4S1!xS%J!sT&3f2Q1\!us%^Q1V!{$%!v\'B!sL/!vA$!s=$I!s='Q1HQ1[O4O2O2S1_!uK5CQ1PQ1GO!xo$`O2!t,'^!sQ'`!yB05f4f3O4S1a!sk&5f4!y?,3!y?%b!tV+!sZ%Q1Cf4Q1bO2S1c!z%%d!se'Q1c!xe&O2f0!s[,6f5f4O4S1e!s7'Q1Cf5!t:,4!t:%fO2f3!t>17f6f5O4S1g!s7'Q1Cf6!sa,5!sa%hO2f4O4!tX&8!sM$!sK,6!sK%iQ1hO2O4!u|09f8f7O4S1j!sc&9f8!s`,7!s`%k!td19Q1Cf8Q1kO2S1lf6O4S1m!se'Q1lQ1i!u|%!wH%f0Q1j!sa&:Q1Cf9!t/,8!t/%nO2f7!u6+;!sM$!sK,9!sK%oQ1n!u6&g00BOS1pg00BkS1qf;O2S1r!tq$pQ1Cf;!sg0:!sg%sQ1oO2!~E$CIg00CfS1tQ12Q!#6~$S1uQ1tQ!#6y$vO2S1wO2!{[$!s|%q!|h%xg00DDS1yf0!t30;!t3%zQ1sO2S1{!t8&D`S1|g00E9S1}Q18g00ESS1~Q1>f>g00FPS20Q1Cf=f1O2O1O3g00GWS21!#7q$22O3O1!vh%i231ipB1123!#5O1=f<f;O4S23!vb&=f<Q1z!w~1=Q1C!s=%2S24f:O4S25!sV'Q24Q1s!z|,!ug$=!se&!vr$>!ue0=!ue$2!zJ-<!s8%7O2O2Q!vZ/xQ!vK4>!sR%8Q26O2S29!sZ%|Q!vA$Q!v<%AQ!v7%@!v7'Q!v&%S2:!v,%!v$0!tq$?Q29!tKE?!tK%;Q28O2S2<!tK7B!tK&A!tK2!tH/!wH0Af@f?O4S2=!vp&Af@Q2;!wH1A!uF$Q2;O2S2>f>O4S2?!sV'Q2>Q28!wH0C!sX$!u0,@!u0%!sh%!u_EB!sU%A!s8,AO2S2BO1S2CO2!un7E!un&D!un@!#=S,DfCfBO4S2D!u>&DfCQ2AO4S2E!uq/DQ1C!s@%2S2Ff!sG$G!sY'Q2FQ2CO4S2HO2Q1]Q2DQ2Ef:!t8$!zH$C!xU+2F!um$S2I!up3!u['CO2S2JO1S2KO2O2S2L!u\3F!u\&E!u\>S2M!}w$H9S2NQ!vS%O!t\%Q2!t1$PQ2NQ!t7%Q!s?'KO2S2Rg00H^Q1uQ1vO2S2SQ1yQ1qQ1uO2S2T!sR&1vO2!s?'w!#6'&S2U!s/'V!sN'!s\$Wg00IFS2Xg00Ib!t&%f1O3pB0!~x$42H!#>o$4S2YQ2WQ2X!sf'!t'+!uO$4S2Zf1g00JFS2[g00J`g00KF!t9'O2Q2TeO1S2\Q2UQ19g00KgS2]g00LGS2^O1Q1:Q2^O1g00M3S2_Q19f1!vK$MQS2`Q19!sB%oS2ag00NSS2b!s;'O>S2cg00O]S2dQ2dg00P=S2eg00P]S2fQ!sQ&Q2cQ!sG$Q!sB$QAS2g!t[%QlS2h!xj$qO2S2ig00ROS2jg00S6S2k!sA$3O2S2lO4g00SYS2mO7S2nQ21Q2dO1Q2nO8g00T9!t<,eO2S2og00T[f0f2Q!v9$UMS2pg00UmS2qO2Q1}Q!s6$VMf0f!vH$qO3dg00W9!t_%f1O3O4S2ri254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!x0$8S2s!su$x!{c&1O2S2t!x2-8S2uf0fIf;O2i297__arith!sr$9i2:6__sat4!s6$:i2;!s6%3!s6$;!s<'<5cstr0!s5$<i2=4cstr!s4$=!}9$IQ2MQ2OQ2PQ2QQ2RQ2SQ2VQ2YQ2ZQ!y3'!s%%g00WXS2vQ2^g00X8S2wg00XdS2x!sD%YMS2y!s1%Z6S2zQ2zg00ZUS2{O1O1S2|O2S2}Q!sV$Q!sQ$Q2zQ!sD$2!s6'{O2S2~O3S30O3g00[4S3!sE$]!zL$O3S32!zY-[`S33!s_$!z_$2O2S34f1!s5&3O2O4S35Q!zn&Q2a!z97Q!zP9Q!zK$Q2iQ2jQ!z1$g00\>!#?0$2S36O4Q!z3$37!z3,!t/Ug00\cS38!t:$lQ!s/&!{H%2!t;+9Q36O3S3:O3S3;Q!{p$]F!sQ$!|6%uO2Q1!sI$<!tf+=!tf,!uX?!tJ,9O3S3>Q2jQ!sl+O8O8Q2oQ2!yM%5!{A%!{8%!{0%i2>4__x2!s4$>i2?4__x3!s4$?!yT+!{L&!wg$?!#;>%1Q1Cf2f3O2S3@!#;0%S3AQ1pQ3@!#5%0!{{+!s+$>!s+$?!#8^-GO2O1S3B!s8,H!s8%CfIf5f7O!u/%9!|#%!|3/!|&%!{z'9Q2Lf2f1!{u'N!st&EO2S3DO1S3E!#6q&DQ!s7%FO2S3G!|H>Q!|C$Q2w!{a4|!xK%HQ30O3Q!{O1!{L'Q!z~E!z?Dg00]iS3I!xs9n!{gBlg00^MS3JQ39!yr+KO7S3L!tF+!t&\Q3JQ3:!s}+M!z0G!z$%!yx33?Q1AQ2tQ1yf1f!#A0%A!s=$yf2Q1Cf3f4!#AH$!ynMI!y\%N!s8,J!s8%Of7f5f6!ynIO2i2@2Hi!u%$@!s+$3O4O4O4Q1]Q2GQ2Hf9!#A?'Q2F!#Fo,!#An%!|,'PQ!#AH02AO!|c$Q!#A69Q1CfE!u4,DO2S3RO1S3SO2S3Tf!z?$U!#AV:3VO2!#8nG!#7<+Q!#77$34f1g00_4!xi$O4S3W!#7,e!z?-X!#6sCn!#5UH!t$&>!t$+Y!z@K!~='t!z4$!x%$3@O2S3Z!yw;f0Q3CfIf4f;O4!yPGQ1]Q3PQ3V!#=<I!#3F&!#3DN!#8uO3>!#:$%[!#8u/S3\!}lY!#8Y$0Q1C!}k%S3]O2S3^!#Lf%!{h$3]f3!{g&!}j>3B!vz%7!vxK9Q3Q!vo&3EQ!#7iA!vu>!vS@;g00_RS3_Q3[!vJ&!vEX}!st$^!~0&0!}n%`!vP%aO3!v07f7Q3OfKO3!v,I!t0$!#34$CQ3Sf1O2O2Q3UO3g00`9S3b!sG&F!sG$F!tJ%c!#QT%!#4'0HQ20f0!#3\/0122f3Q3cQ2NQ3RO1!|@'SO2!#<V+FO2S3d!sC+1DQ3dO1S3eO2!#<PM3H!#<Y&}Q2~O3!#<K^!#3M-!|O:!#;B83X!y1B9Q3JQ!#Du'O7!#<;B3Y!swB>!sw$!#CT'!}]$f!t,+!#<FZ1x!#<5,f3!#9e$g!s:$ZQ1yQ3@!#CN$!#<JJ3O!#b]-K!#<=$hf4!#C'JO2!{k&FQ!#BZ$if2O2f0O6i2A1H!sK$A!#<X4O4i2B1W!s9$Bi2C2Hl!s2$Cf1f0O2n201100001012!s/$00!sF$!sq%4!sLCi2D2B!#G&$Di2E2B!{Y%E!s^+0!s^9!sFCQ!#i}%TQ1U!#\{&aQ1dO2!#iI-CQ1bQ1PO2O4!#hg'e!sG&6f5Q1f!#];'g!s=&7f6Q1h!#gQ%=Q1>f8Q1Cf7Q1iO2S3jf5!#h;+Q3j!sR$O!#bp'jQ1m!tQ+9!sa$Q1k!sb$O4!#g<1!sJ$:f9Q1n!t=&pQ1qf:!#@s,f:Q1oO!#^'8s!#]Z6=!#Z|%<!#Z|=O!#]1,<Q!#gX$sO2S3kf9!uR+<Q3kQ1o!uR-23Q25!uR+=f<Q1{!uJ1!u5$<!u5/=Q27!u5926!u57@!u5&?!u5E!#en%26!t-:8!#Zm$!#d^/!un,!}R$?!#d4$3lf=!un+@Q3lQ26!un/=Q2?!un+Af@Q2<!un32>!tR8C!uZ7D!uZ&C!#e5B!tw$!~0$B!#_\$3mf@!tw+CQ3mQ2@!tw'2GQ2H!u$&!s`%EfDfCO4!s4'Q1CfDQ2KO2fB!s[%M!sL&Q1CQ2K!#GX$!|5&!sY$FQ3T!sh%!sP$GQ3iQ3S!zi-Q1CfGQ3eO2S3n!w]-Q3nQ3F!w^93e!v27J!#Hc+IQ3!ub$o!xqE!u`'IfHfG!u`+IQ1CfHQ3BO2fF!u`-IfH!tj$B!tR%4!#lZ+Q3o!u4/1CfJQ3NO2!tX$!u;8N!u;7M!u;,LQ3hO2S3p!{-IQ1CfKQ3OO2!tF%!tA7O!tA7N!tA,M!#92+L!tB$2S3q!#l0JMfLfK!v`+MQ3pfJ!vY-MfL!vY$h!tU%!vY,CQ3q!ua$!#4P7!t^'MO2S3rO1S3!#4b7Q!u;,P!s[,OO2S3tO1S3uO2!#kXJPfOfNO4S3v!s7'Q1CfO!s|,N!#<E$wO2fMO4S3x!uZ+PfO!uF$wQ3sO2S3y!#Q;$3vQ3xfF!#5p$!#kX&O!x&-fOQ3y!uw&S3z!uz3CQ3uQ3w!#>B$S3{!us3R!~l&Q!#kU>3|!#D:$!vc%}!zt'!tv$~!s?$tO1S4!{5+uO2S41!#DG52sQ2uf0fUfHO2!#F}H]Q3zQ3|Q3}Q3~Q40Q!t#81!#M~]\!#Cg+=!#MC[3a!zA%3A!#BA=!xu+SO2S42O1S4!$/G,TO2S44O1S45fU!#MEO{g00`Uf1!sr,P!y~$46O2g00a<S47Q1yf1Q46O2Q1pQ46!#Jf%!s?%2!s`,Q!s`%8!sN&8f!|@6T!yK&S!$'2$!yK+f0Q1y!$1j-RO2S49O1S4:O2fBf4Q2NQ!s7%;!yC&4:O2S4<!s?$!us$=!s?'5O2S4>!x[5p-0!x[;!#WrC3K!#JTY2ng00a\S4?!sE7f4O6!#JG-L!#IKJi2F4__p!#Ek$F!uP,1y!#PZ$Q1AQ2tf3O2Q3g!#I9?F!wC%!$'E0Y!x;%@!s8,X!#7B$O2Q4@f:f6f9!#^iLG3Hlt!tx$Gf0!#Or$4:!tj$4;Q4<Q4=Q!wv7!}SI!#X1Fg00b@S4A!s4$6Q39!#PQ$_Q!#Me'!#Tr\1CQ3`g00bcS4Bf!#8@$2Q1C!#st$!#Tx9:Q4@fZ!#TxQQ1CfTQ4!vV$Bf4!s0$!t9%Tf4O2O3Q!#U%&Q1CfU!{o$Q4Bf5!{y&CO!#U16W!#U196Q4C!|k$2!#Tl'!tI$!#U1'UO2S4D!#U1-4D!#rY$!}/=!#6gW!#S|B2jQ2l!x6+!}\X!}T:5O6Q3M!#TxD!#bnE!z;%!#qK&4E!t~+!sa?4E!#VQ1!#UJP!~{49Q1p!#QW$Q1Af4!#8%$3@!y]%!#GC&!{+$3O2S4FO2Q1yQ4Ff4!#U`D!#3S+rQ!#3?-ZO2O1f;f7f:O6!{VG!{9%Uf5!#U[$!s;$Ai2H3Hge!uH$Hf0O1i2I1si2J1ln200112I00021112J!s'$!s]$I!sV$!#V5/i2K2W!#U-$Ki2L3Hl!s3%L!#UgDM3Ha!sS%M!#VbGD!#UbBi2N2W!|~%N!s+$!#Wbi!s+$!#WPL!sl:O!$AQ$ZO1g00c@Q1FQ1YO2O6!xG%Q1@O2g00ccQ!$Jo&O6O2!$GP$dBS4GQ!$C`&@!#N:$!s8+f1O4!s4'Q!$JR$O2O2ei2O2!wU&Oi2P2l!v:%Pi2Q1!$/O$Qi2R1m!s1$Ro").
Qed.

Lemma lput_lenA : forall (l : list Z) off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof. intros l off bs H1 H2. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

Lemma lput_splitA : forall (l : list Z) off bs, 0 <= off -> off + zlen bs <= zlen l ->
  lput l off bs = firstn (Z.to_nat off) l ++ lput (skipn (Z.to_nat off) l) 0 bs.
Proof.
  intros l off bs H1 H2. unfold lput. change (Z.to_nat 0) with 0%nat. cbn [firstn app Nat.add]. rewrite skipn_skipn.
  replace (length bs + Z.to_nat off)%nat with (Z.to_nat off + length bs)%nat by lia. reflexivity.
Qed.

Lemma lsub_tailA : forall (l : list Z) off n, 0 <= off -> 0 <= n -> off + n = zlen l ->
  lsub l off n = skipn (Z.to_nat off) l.
Proof. intros l off n H1 H2 H3. unfold lsub, zlen in *. apply firstn_all2. rewrite length_skipn. lia. Qed.

Lemma disjoint_from_forallA : forall W a n, Forall (fun jv => a + n <= fst jv \/ snd jv <= a) W -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H; cbn; [exact I|].
  apply Forall_cons_iff in H. destruct H as [H1 H2]. cbn [fst snd] in H1. split; [lia| apply IH; exact H2].
Qed.

(** A live compressing handle's footprint, element by element. *)
Lemma gz_fp_liveA : forall (g : G) pi po d, g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  s_z (g_strm g) = ZDef d ->
  gz_fp addr dblocks iblocks g =
    (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: (addr pi, addr pi + zlen (b_data (g_in g)))
    :: (addr po, addr po + zlen (b_data (g_out g)))
    :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
    :: fp_of addr (msg_allocs g) ++ fp_of addr (dblocks d).
Proof.
  intros g pi po d Hs Hpi Hpo Ez. unfold gz_fp, gz_allocs, gz_owned, buf_allocs, z_allocs, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Hpi, Hpo, Ez. unfold fp_of. cbn [app map fst snd].
  destruct (g_msg g) as [[q cs]|]; cbn [app map fst snd]; reflexivity.
Qed.

(** What a stream call (deflate, deflateParams) must leave alone of a live compressing handle: the head, [in], the
    first [k] bytes of [out] (the stream's window is the rest), the path, the message. *)
Definition zkeepA (g : G) (inp outp k : Z) : list (Z * Z) :=
  [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM); (inp, inp + zlen (b_data (g_in g))); (outp, outp + k);
   (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))] ++ fp_of addr (msg_allocs g).

Lemma zkeep_disjA : forall (g : G) pi po d k we,
  let A := addr (g_self g) in
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= k -> k <= we -> we <= zlen (b_data (g_out g)) ->
  disj_all ((A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_PUB) :: (addr po + k, addr po + we)
            :: (A + GZ_OFF_STRM + ZSTREAM_PUB, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (dblocks d))
           (zkeepA g (addr pi) (addr po) k).
Proof.
  intros g pi po d k we A Hs Hpi Hpo Ez Hdisj Hk1 Hk2 Hk3.
  rewrite (gz_fp_liveA g pi po d Hs Hpi Hpo Ez) in Hdisj.
  unfold zkeepA, disj_all, msg_allocs in *. subst A.
  unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *.
  pose proof (Nat2Z.is_nonneg (length (b_data (g_in g)))) as Hil.
  pose proof (Nat2Z.is_nonneg (length (snd (g_path g)))) as Hpl.
  unfold zlen in *.
  destruct (g_msg g) as [[q cs]|]; unfold fp_of in *; cbn [map app fst snd ivs_disjoint] in *;
    repeat match goal with
           | H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
           | H : _ /\ _ |- _ => destruct H
           end; cbn [fst snd] in *;
    repeat (apply Forall_cons; [cbn [fst snd disjoint_from]; repeat split; try lia;
              apply disjoint_from_forallA;
              match goal with H : Forall _ (map _ (dblocks d)) |- _ =>
                eapply Forall_impl; [| exact H]; intros [x y] Hxy; cbn [fst snd] in *; lia end|]);
    apply Forall_nil.
Qed.

(** The stream, a stretch of [out] and the stream's blocks lie inside what a live handle owns. *)
Lemma owned_in_liveA : forall (g : G) pi po d k we,
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  0 <= k -> k <= we -> we <= zlen (b_data (g_out g)) ->
  owned_in addr (owned dblocks iblocks (Some g))
    ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE) :: (addr po + k, addr po + we)
     :: fp_of addr (dblocks d)).
Proof.
  intros g pi po d k we Hs Hpi Hpo Ez Hk1 Hk2 Hk3. unfold owned_in.
  assert (Efo : fp_of addr (owned dblocks iblocks (Some g)) = gz_fp addr dblocks iblocks g) by reflexivity.
  rewrite Efo, (gz_fp_liveA g pi po d Hs Hpi Hpo Ez).
  apply Forall_cons.
  { exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  apply Forall_cons.
  { exists (addr po), (addr po + zlen (b_data (g_out g))). split; [right; right; left; reflexivity|].
    cbn [fst snd]. lia. }
  apply Forall_forall. intros iv Hiv. exists (fst iv), (snd iv). split; [| lia].
  right. right. right. right. apply in_or_app. right. destruct iv as [a b]. exact Hiv.
Qed.

Lemma kx_off_ownedA : forall O sp Kx, owned_in addr O Kx -> kx_off addr O sp Kx.
Proof.
  intros O sp Kx H. unfold kx_off, owned_in in *. eapply Forall_impl; [| exact H].
  intros iv Hiv. left. constructor; [exact Hiv| constructor].
Qed.

(** What a stream call keeps of a live handle is owned. *)
Lemma zkeep_ownedA : forall (g : G) pi po k,
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> 0 <= k <= zlen (b_data (g_out g)) ->
  owned_in addr (owned dblocks iblocks (Some g)) (zkeepA g (addr pi) (addr po) k).
Proof.
  intros g pi po k Hs Hpi Hpo Hk. unfold owned_in, zkeepA.
  assert (Hself : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned dblocks iblocks (Some g))))
    by (left; reflexivity).
  assert (Hin : In (addr pi, addr pi + zlen (b_data (g_in g))) (fp_of addr (owned dblocks iblocks (Some g))))
    by (right; apply (in_fp addr _ (pi, zlen (b_data (g_in g)))); apply in_owned_in; [exact Hs| exact Hpi]).
  assert (Hout : In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (owned dblocks iblocks (Some g))))
    by (right; apply (in_fp addr _ (po, zlen (b_data (g_out g)))); apply in_owned_out; [exact Hs| exact Hpo]).
  assert (Hpath : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                     (fp_of addr (owned dblocks iblocks (Some g))))
    by (right; apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)); apply in_owned_path).
  pose proof (Nat2Z.is_nonneg (length (b_data (g_in g)))) as Hil. unfold zlen in *.
  apply Forall_cons.
  { exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [exact Hself|].
    cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia. }
  apply Forall_cons.
  { exists (addr pi), (addr pi + Z.of_nat (length (b_data (g_in g)))). split; [exact Hin| cbn [fst snd]; lia]. }
  apply Forall_cons.
  { exists (addr po), (addr po + Z.of_nat (length (b_data (g_out g)))). split; [exact Hout| cbn [fst snd]; lia]. }
  apply Forall_cons.
  { exists (addr (fst (g_path g))), (addr (fst (g_path g)) + (Z.of_nat (length (snd (g_path g))) + 1)).
    split; [exact Hpath| cbn [fst snd]; lia]. }
  unfold msg_allocs. destruct (g_msg g) as [[q cs]|] eqn:Em; cbn [fp_of map app fst snd]; [| apply Forall_nil].
  apply Forall_cons; [| apply Forall_nil]. exists (addr q), (addr q + (zlen cs + 1)).
  split; [| cbn [fst snd]; lia].
  right. apply (in_fp addr _ (q, zlen cs + 1)). apply (in_owned_msg _ _ _ _ _ Em).
Qed.

(** The stream's output window misses the stream and the stream's blocks. *)
Lemma win_apartA : forall (g : G) pi po d k n,
  g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= k -> 0 <= n -> k + n <= zlen (b_data (g_out g)) ->
  disjoint_from ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                 :: fp_of addr (dblocks d)) (addr po + k) n.
Proof.
  intros g pi po d k n Hs Hpi Hpo Ez Hdisj Hk Hn Hkn.
  rewrite (gz_fp_liveA g pi po d Hs Hpi Hpo Ez) in Hdisj. cbn [ivs_disjoint] in Hdisj.
  destruct Hdisj as (Dself & _ & Dout & _).
  apply Forall_cons_iff in Dself. destruct Dself as [_ Dself]. apply Forall_cons_iff in Dself. destruct Dself as [Dso _].
  cbn [fst snd] in Dso.
  apply Forall_cons_iff in Dout. destruct Dout as [_ Dout]. apply Forall_app in Dout. destruct Dout as [_ Ddbl].
  cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *.
  split; [lia|]. apply disjoint_from_forallA. eapply Forall_impl; [| exact Ddbl].
  intros [x y] Hxy. cbn [fst snd] in *. lia.
Qed.

Lemma owned_deflA : forall (g : G) d d' used outb, s_z (g_strm g) = ZDef d -> dblocks d' = dblocks d ->
  zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)) ->
  owned dblocks iblocks (Some (out_put outb (in_advance used (set_z (ZDef d') g)))) = owned dblocks iblocks (Some g).
Proof.
  intros g d d' used outb Ez Ed El. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs, z_allocs.
  cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_self g_size g_in g_out
       g_path g_msg g_strm b_ptr b_data s_z s_nout].
  rewrite Ez, Ed, El. reflexivity.
Qed.

Lemma fp_deflA : forall (g : G) d d' used outb, s_z (g_strm g) = ZDef d -> dblocks d' = dblocks d ->
  zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)) ->
  gz_fp addr dblocks iblocks (out_put outb (in_advance used (set_z (ZDef d') g))) = gz_fp addr dblocks iblocks g.
Proof.
  intros g d d' used outb Ez Ed El. unfold gz_fp.
  pose proof (owned_deflA g d d' used outb Ez Ed El) as E. cbn [owned] in E. rewrite E. reflexivity.
Qed.

(** After the stream call: [next_in += used], [avail_in -= used], its output at [next_out], the stream's new state;
    everything else as [zkeepA] kept it, and a caller's pending input as it was. *)
Lemma rel_deflA : forall m m' (g : G) d d' used outb pi po nxt inp outp start skip ni no how eof past rst ao
                        pad0 pad1 p1' p2',
  let A := addr (g_self g) in
  comp_live g -> out_ok g -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZDef d ->
  rw_cells asegs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem asegs addr dblocks iblocks m g inp outp ni ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  zlen (b_data (g_out g)) = g_size g ->
  keeps asegs (zkeepA g inp outp (s_nout (g_strm g))) m m' ->
  (forall bs off, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 ->
     forall ua, ni = ua + off -> 0 < ua -> agree_on m m' ua (zlen bs)) ->
  0 <= used <= s_ain (g_strm g) -> zlen outb <= s_aout (g_strm g) -> dblocks d' = dblocks d ->
  rw_cells asegs m' (A + GZ_OFF_STRM) (zs_head (ni + used) (s_ain (g_strm g) - used) (d_tin d') (no + zlen outb)
                                         (s_aout (g_strm g) - zlen outb) (d_tout d') p1' p2') ->
  zrd (gz_live g) m' (A + GZ_OFF_STRM) d' ->
  u8arr asegs m' no (gz_bytes (lput (lsub (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) 0 outb)) ->
  gz_rel asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' A
    (out_put outb (in_advance used (set_z (ZDef d') g))).
Proof.
  intros m m' g d d' used outb pi po nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2' A
         Hcl Hout Hpi Hpo Ez Hhead Hf Hmem Hdisj Hrng Hol Hk Hus Hused Hob Ed Hzs Hzr Hwin.
  pose proof Hcl as (Hsz & Hmw & Hd0).
  destruct (Hout Hcl) as (Hxn & Hao0 & Hnao).
  pose proof Hf as (Hfi & Hfo & Hfx & Hfr & Hfrst & Hfsk & Hfni & Hfcl & Hf9).
  destruct (Hfi Hsz) as (pi' & Epi & Einp). rewrite Hpi in Epi. inversion Epi; subst pi'.
  assert (Hol' : out_live g) by (split; [exact Hsz| right; exact Hd0]).
  destruct (Hfo Hol') as (po' & Epo & Eoutp). rewrite Hpo in Epo. inversion Epo; subst po'.
  destruct (Hfcl Hcl) as (Eno & Eao).
  assert (Hlen : zlen (lput (b_data (g_out g)) (s_nout (g_strm g)) outb) = zlen (b_data (g_out g)))
    by (apply lput_lenA; lia).
  assert (Efp : gz_fp addr dblocks iblocks (out_put outb (in_advance used (set_z (ZDef d') g)))
                = gz_fp addr dblocks iblocks g) by (exact (fp_deflA g d d' used outb Ez Ed Hlen)).
  exists nxt, inp, outp, start, skip, (ni + used), (no + zlen outb), (d_tin d'), (d_tout d'), how, eof, past, rst,
         (s_aout (g_strm g) - zlen outb), pad0, pad1, p1', p2'.
  split.
  { apply (rw_cells_agree asegs m m' _ _ Hhead). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    unfold head_cells. rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  split; [exact Hzs|].
  split.
  { split; [exact Hfi|]. split; [exact Hfo|]. split; [exact Hfx|]. split; [exact Hfr|]. split; [exact Hfrst|].
    split; [exact Hfsk|].
    split.
    - cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src].
      intros Ha. assert (Ha0 : s_ain (g_strm g) <> 0) by lia. specialize (Hfni Ha0). revert Hfni.
      destruct (s_src (g_strm g)) as [off|bs off]; cbv iota; [intros Hni; lia| intros _; exact I].
    - split.
      + intros _. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm
                       s_nout s_aout]. split; lia.
      + (* next_in moves with the offset, inside [in] *)
        intros Hw. destruct (Hf9 Hw) as [Hf9a _].
        pose proof Hmem as (_ & _ & Huser9 & _).
        cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src
             g_in g_size b_data].
        split; [| intros Hs0; exfalso; exact (Hsz Hs0)].
        intros _. specialize (Hf9a Hsz).
        destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; [| exact I].
        destruct Hf9a as [[E1 E2] | (E1 & E2 & E3)].
        * left. split; [lia|].
          destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [Z0|Z0]; [lia|].
          specialize (Huser9 Z0). try rewrite Esrc in Huser9. lia.
        * right. lia. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    split.
    { intros _. apply (u8arr_agree asegs m m' _ _ (Hin Hsz)).
      eapply keeps_agree_iv; [exact Hk| right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map. lia. }
    split.
    { intros _. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_out b_data
                     g_strm s_nout].
      rewrite (lput_splitA (b_data (g_out g)) (s_nout (g_strm g)) outb) by lia. rewrite gzbytes_appA. apply u8arr_appA. split.
      - pose proof (Hou Hol') as Ho.
        rewrite <- (firstn_skipn (Z.to_nat (s_nout (g_strm g))) (b_data (g_out g))), gzbytes_appA in Ho.
        apply u8arr_appA in Ho. destruct Ho as [Ho1 _].
        apply (u8arr_agree asegs m m' _ _ Ho1).
        eapply keeps_agree_iv; [exact Hk| right; right; left; reflexivity| lia|].
        unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in *. lia.
      - unfold gz_bytes at 1. rewrite length_map, length_firstn.
        replace (outp + Z.of_nat (Nat.min (Z.to_nat (s_nout (g_strm g))) (length (b_data (g_out g))))) with no
          by (unfold zlen in *; lia).
        rewrite <- (lsub_tailA _ _ (s_aout (g_strm g))) by (unfold zlen in *; lia).
        exact Hwin. }
    split.
    { rewrite Efp.
      cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_ain s_src
           g_in b_data].
      intros Ha. assert (Ha0 : s_ain (g_strm g) <> 0) by lia. specialize (Huser Ha0). revert Huser.
      destruct (s_src (g_strm g)) as [off|bs off] eqn:Esrc; cbv iota.
      - intros [Ho Hob']. split; lia.
      - intros (ua & Eni & Hu8 & Hsep & Hua & Hub & Ho & Hob').
        exists ua. split; [lia|]. split.
        + apply (bytes_at_agree asegs m m' _ _ Hu8). unfold gz_bytes. rewrite length_map.
          exact (Hus bs off eq_refl Ha0 ua Eni Hua).
        + split; [exact Hsep|]. lia. }
    split.
    { apply (u8arr_agree asegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact Hk| right; right; right; left; reflexivity| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. change (g_msg g = Some (p, bs)) in Em. apply (u8arr_agree asegs m m' _ _ (Hmsg p bs Em)).
    eapply keeps_agree_iv; [exact Hk| unfold zkeepA, msg_allocs; rewrite Em; right; right; right; right; left; reflexivity| cbn [fst snd]; lia|]. cbn [fst snd].
    unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  split.
  { unfold gz_zstate. cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_z].
    split; [exact Hzr| split; reflexivity]. }
  rewrite Efp. split; assumption.
Qed.

Lemma gz_ok_deflA : forall (g : G) d' used outb, gz_ok g -> out_ok g -> comp_live g ->
  zlen (b_data (g_out g)) = g_size g -> 0 <= used <= s_ain (g_strm g) -> zlen outb <= s_aout (g_strm g) ->
  gz_ok (out_put outb (in_advance used (set_z (ZDef d') g))).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzDeflKitA ()) [] "#5SXp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2g00eLp,3ptrp,2DSp,2ISO3!s2$g002]S10g003;S11Q10O1g00fYS12!sZ3f3O4g00gj!s?44!s?$i<S13!sB45!sB$E9S14Q!t7$jKS15!s1%kVS16!sX%g00lcS17!sf46O4O2O2g00moS18!sF83g006kS19g00BOS1:g00BkS1;f5O2S1<Q1:f5g00o<S1=!sb,g010HS1>!sz47O4O3O2O2Q1:Q!t{$f5O2g011US1?!sO,Q!sb68!sb%f4f3O1Q19!s%$:Q1;g012bS1@g013oS1A!s`49O4O1S1B!tE&Bg0159S1C!t>A9O4S1DO3S1E!u$%!t=&Q!tw1!sH$FO2Q!wM'7FS1GQ1EQ!s<%8!t]83!sy+!s|+@Q!u16:!u1%H!u1&HQ!u+C:O4S1IO3S1J!u+?!sH$K!u+'Q1GQ1JQ!s7%8!tS83O2Q!zx5g016FS1!{l4f8g017TS1M!ut5g018eS1N!sr6:1S1O!tG03f;O5!s$$4f0!vKC<!vK%P!vK&P!vKD<!wP0!vE6!sY5=O4S1QO3S1R!v\0!t80QO3Q!sF%8!sg7!vk%!t@K>O4S1SO3S1T!t@=SO3Q!sF%8!sg7O3!x'6Q!w~6<Q!wy6=Q!wt5Q!wo0>O3f?!wo/!uPH@!v%'!uJ9!sW5AO4S1UO3!t$2U!sl%8!sV7O3f<Q!#6<5BO4Q19g00D`S1V!tQ'!si5CO4Q1;O!#3y&!~B%1;>S1W!sR7g01<KS1XO3!sR+=ZS1Y!s~=2!w`JA!w`7B!w`DCO3fD!w`/!ub>E!ub5Q!u]6FO4Q!uX,Q!uS6F!uS-!so>G!soDG!so&!vBJE!vB7F!vBDGO3fH!vB/!u#;I!u#DJ!u#&g01>iQ!#<r&Q!#<m5KO4O2S1Z!{[DKO4O3S1[fH!tB$0g00WXS1\g00LGS1]g00X8S1^g00XdS1_!sI%YMS1`!s1%Z6S1aQ1ag00ZUS1bO1O1S1cO2S1dQ!sV$Q!sQ$Q1aQ!sD$2S1e!s9'bO2S1fO3O3S1gg00[4S1hO2g00KgS1iQ1]O1O3S1jQ11!s3$g00[`S1k!sd$!s+,g00M3S1lQ10f2O2S1mf2g00_4S1nQ10O1O4f2Q!s2,1!s2,g00MQS1o!#Az&MoS1pg00NSS1q!s;'O>S1rg00O]S1sQ1sg00P=S1tg00]iS1uQ!sQ&Q1rQ!sG$Q!sB$P]S1v!sB:QAS1w!u1%QlS1x!uB$;O2S1yg00ROS1zg00S6S1{!sL%11S1|Q!s%$g001VS1}!w2%~O1S20O2S2!uE%SYS22O7Q!tI9Q!tD$Q21Q1zQ!t&$Q1}O2S23O4Q22O7O7g00GWS24Q1sO1!smA1yQ1zQ!sb+S25O8g00T9!sZ,tO2S26g00T[f0!w]$JFS27g00UMS28g00UmS29!#7P$!s6$VMf!x5$Q29O3dg00W9!v<%f1O3O4S2:i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$!|y%!#>;+f1O2S2;Q1:f1f!vs$<O2Q2;pB1000pB1123!s+$!~%$!#>g7LO4O1!}/DLO4S2=O3S2>f?O3i257__arith!u&$5!tf'!s%+\Q1]Q1^!|b4cO1S2?O2S2@!sB'!}/&g01@G!s-%A!~:%1AQQ!yM$2Q1eO3Q!}2%O3Q1hO2Q!}#+!||'!|q/Q!|l%4O2S2A!|[3!sG%!s8%f3!sQ&5O2S2BO4O4Q!|m&Q1p!yb9!yy>g00\cS2CQ10Q23Q!{t'\>S2DQ2D!uE%1S2EO2S2FO3g00_RS2G!{B'~O2S2H!z^&Q!{;+!tWU!sw'|!v`&S2I!{b$F!t&m!uE'2S2JQ2GQ!u-6!~2@!vC'2IO3S2K!tm$J!~5'8O8O8Q26Q2:!|E%!|9%!|0%!|$%!{x%i264__x!s4%6i274__x4!s4$7i284__x5!s4$8Q!zb3!#BI%f!y>&Lf!yr$:f2f5!#Bh&f4f5!s;$Q1Gf3f4O!sB$!|m+!s+/!|y+!s+$6!s+$7!s+$8f0!#C+02=O3!#?[6LO4!#Op$!#;t?L!#Qc$!#PB%IO2Q2>f:fCfEO8!}D%O5!uS'!#Rb$1AoS2MQ1ZQ1[fH!#?r$!t5%ZO2!zC$H9S2Ng008CS2O!s}&S2PO1!#Pe&07cS2QQ2P!}E%!#Q$/C:S2R!#3b6MO4S2SO1S2TO2g00DDS2UQ2Tg00CIS2Vg00CfS2W!ze+1S2XQ2WQ!|;%2E!s9%YO1S2ZO2S2[!#P96!t0%\O2Q1:Q2\g01DGS2]Q2X!w&7!tb$^O2S2_!ss0g01DdS2`g01EAS2aO1g01FTS2b!t/&c!t/&cQ2a!s`&g01G`S2d!#AV6!t6$eO1Q19Q2dg01I2S2f!sM7O!#Tp/Q2^O2Q2UQ2^Q!uf32WQ20O1S2gg01J=S2h!tE9i!ty&iQ!vz&!s%:2DQ!v{%jO1!s$5S2k!tM'2d!#Cg6!t:$l!uY-KJS2m!uYEg01LVS2n!sw9o!uu&oQ2VQ!x}&jO1S2pO2S2q!ta,g01MdS2r!t?=!sJ$O0S2s!sJBP=S2t!sJBQKS2u!sJBR\S2v!uwHSjS2w!uw9x!uw&xQ!ud,!#MW&U7S2y!s]7Q28!sH%VDS2zQ2xQ1;O2!yf$W!|j$n010!s#$20000O3!u&+VaS2{!zVF!#]k-!#>a6!u2$|O3S2}!u7&}!x0,!z-&0!yn%~O1S30O2S31!~/5!#?p-!sv$3!#^b%32Q!}j1!#V47!sY%3!tQ%33Q!t1'!#OR&2eg01WmS34O3S35!#58%!#TLANO4S36O3S37Q!#3`;!sK$8O2S39!#8q&!tz&!tJ+^!#Pb%S3:!#7H-!#8='g01Y;S3;!t&7!u=$2]!xW%Q2z!#3{6!tQ$<Q34O2S3=!xi'Q2X!xl1Q38O2O3!tr%!vi&3:g01ZFS3>Q3!#95&2l!#Qq%O2!t}8!#:<6!tx43=!xr'!zD4!tV3g01Z`S3?!#=7&9Q2UQ1;f0!x<$f0!#4}/2~!#4Y'2O2i291cpB0129S3@g01[AS3!#:0%Q!#hB'1[^S3B!{S83S3C!{|&U!u]&3CO2Q3!tK$dg01\kS3D!|79O2!s$Q!z}0!#<&8!x9$EO1S3F!{2&FQ!#;F8!sL%G!|3&GQ39!sL12`Q2aO1Q2b!sQ&!#dp%3H!#:h+Q2dQ3<!#4x&Q!#:G5N!~o438!tg&8!#:G4gQ!#::5!uI$I!tK&IQ!#9UB!sU$J!tb,m!tbF!#9K5!sm$K!ty&K!#6R,2dQ!#935!sz+2dQ!#9-5!sE0t!sEAu!sEAv!uFGw!uF9L!uF&L!#8r2Q!#8m5N!#8m&Q2zQ3L!#8hHQ!#8c5!tn4g00bcS3M!#8k036O3fLO2S3N!tu&NQ!#886!#ck136O3!#FS%KO2S3OO2S3!#i7%3P!{=2!zC+MQ37Q!sR%Q!t<&Q!#8C3!#5j$3S3R!#8>$3M!#8ACOO4S3S!t`+LO!#5'&!#8J7!sT$TO2!#8G938!#8G'U!#6H8!#8B5O!#8BHOO4!#8?%V!#8?=T!#8?4UQ3>Q3R!tq'J!#8:82M!#8=?!ts$!x62S!xm$3!#8S/V!#8S=!tj2!#8N$3@Q!#7f2Q!#7a5N!#7a$W!#7a2W!#7a+Q!#7\5N!#7\VO2fI!}Q-!#7]7OO4O1S3X!zI&X!#7Z9!s`6PO4S3YO1S3Z!{Z&Z!z-=!sS$[O2S3\O!#8;;!ss$]!ss&]!#8;0!y_6!sz$^!#8R>P!#8R4[!u_&[!#8RI!t3$_!tb&_!#8RC!sU$`!#8R>P!#8RF!sm$a!ty&a!#8RCP!#8R@P!#8R@P!#8R@P!#8R@P!#8RF!uF$b!uF&b!#8RFP!#8R/b!#8R\!tn5!#J7B!t{$cO3S3d!u$&dQ!#IoB!sV%e!y>&eQ!{M1!sY+?!sY4f!t1&f!#8R4^!#8R%gO!#IjGQO4S3hO3S3i!}>=!sK$jO2S3k!#8I:[!#8I'l!#8IKQ!#8IH!tL$m!#8L%n!#8L=j!#8L4lQ3>Q3g!tt'`!#I`T!ts43n!#83=j!#83]P!#83$o!#832o!#83@PO!#Hib!#7P8!w=$pO1S3q!z_&qQ3kO!#7-;!sQ$r!sQ&r!#HC1m!#6o>Q!#6o4j!{G&j!#6oI!t{$s!tK&s!#6oC!sU$t!#6o>Q!#6oF!sm$u!ty&u!#6oCQ!#6o@Q!#6o@Q!#6o@Q!#6o@Q!#6oF!uF$v!uF&v!#6oFQ!#6o/v!#6o\Q!#6o@!#4Q$w!ti&w!#6XD!sV$x!y#&x!zw2!y}+i!sw&i!#6F4m!#6F%y!#6FHRO4S3zO3S3{!#6F<!sK$|O2S3}!#6F:j!#6F'~!#6FKR!#6FHRO4S40!#6F$41!#6F=|!#6F4~Q3>Q3y!tt't!#6FT!ts441!#6F=|!#6F]QO4O3S42!#6F142!#6F@Q!#6FT!|^1!#GP7!w;$3O1S44!z&%44!#GS9!sL%5!zq%45Q3}O!#6j:!sQ%6!sQ&6!#6j040!#6j>R!#6j4|!{k&|!#6jI!uI$7!tK&7!#6jC!sU$8!#6j>R!#6jF!sm$9!vb&9!#6jCR!#6j@R!#6j@R!#6j@R!#6j@R!#6jF!uF$:!uF&:!#6jFR!#6j-4:!#6j\!xr6!#X&2zO3fPO2S4;!tp&;!#X&Gz!#VH'OO2S4<O2S4=!y@&=!{82!tJ-3{Q!sR%>!t<&>!#763!#4g$3S4?O!#X&JSO4S4@!t`+PO!#4,&!#7B7!sT$AO2S4B!#7B:|!#7B&4C!#7BKS!#7BHS!#X,&4D!#7?<4A!#7?34CQ3>Q4?!vD'8!#X,WS!#X,44@!xp$!#X,/4D!#7X<!tj3!#7XOR!#7X$E!#7X2E!#7X@RO!#X,X!$J5CSO4O1S4F!zx&FQ4BO!#72:!se6T!se%!#hz%4G!#W:CTO4S4H!#7]>T!#AU48!sm9I!|Q&I!#7tI!s[$J!ty&J!#7tC!sU$K!#7t>T!#7tF!sm$!#f]%4L!#7tCT!#7t@T!#7t@T!#7t@T!#7t@T!#7tF!uF$M!uF&M!#7tFT!#7t/M!#7t\!y16!#WQA!t{$NO3S4O!u$&O!#GwC!sV%!#hv%4P!#6F%4I!|a%!s^'!sa+?!sa4!#i,%4!#i,44H!#8%%!#i,%!#7~BUO4S4SO3S4T!#7u<!sK$UO2S4V!#7u94I!#7u'W!#7uKU!#7uH!tL$X!#7x%Y!#7x=U!#7x4WQ3>Q4!#i#&4K!#H9T!ts44Y!#7_=U!#7_]T!#7_$Z!#7_2Z!#7_@TO!#H9]!#6z@U!#6z$[!zg&[!#GB1X!#6c>U!|X44U!zt&U!#6LI!xg$!$6c%4\!#6LC!sU$]!#6L>U!#6LF!sm$!$5g%4^!#6LCU!#6L@U!#6L@U!#6L@U!#6L@U!#6LF!uF$_!uF&_!#6LFU!#6L/_!#6L\U!#6L@!#3~$`!ti&`!#65D!sV$a!y#&aQ4VO!#6,54T!sw&T!#5s4X!#5s%b!#5sHVO4S4cO3S4d!#5s<!sK$eO2S4f!#5s:U!#5s'g!#5sKV!#5sH!tL$h!#5s%i!#5s=e!#5s4gQ3>Q4b!tt']!#5sT!ts44i!#5s=e!#5s]U!#5s$j!#5s2j!#5s@U!#5sR!|\1!#W+7!w9$kO1S4l!z$&l!#W+:!sL$m!zo&mQ4fO!#6|:!sQ%n!sQ&n!#6h1h!#6h>V!#6h4e!tg&e!#6hI!uI$o!tK&o!#6hC!sU$p!#6h>V!#6hF!sm$q!ty&q!#6hCV!#6h@V!#6h@V!#6h@V!#6h@V!#6hF!uF$r!uF&r!#6hFV!#6h/r!#6h\!tn5!#W+24cO3fTO2S4s!tp&s!#W+F4c!#UJ'SO2S4tO2S4u!y@&u!{82!tJ-4dQ!sR%!#ix%4v!#744h!#74%wO!#W+JWO4S4x!t`+TO!#4'&!#7@7!sT$yO!$00:4e!#7='z!#7=KW!#7=HW!#W%'{!#7:=y!#7:4zQ3>Q4w!tq'p!#W%WW!#W%5x!xm$!#W%0{!#7S=y!#7S]V!#7S$|!#7S2|!#7S@VO!#W%`!#FK@WO4O1S4}!zz&}!#VGCXO4S4~!#6x>X!#@n48!sm85!$D}$Q50!#77I!s[$1!ty%51!#77C!sU$2!#77>X!#77F!sm$!$L6%53!#77CX!#77@X!#77@X!#77@X!#77@X!#77F!uF$!#mA%54!#77FX!#77-54!#77\!y16!#VGA!t{$5O3S56!u$&6!#G8C!sV%!#mU%5!$P7&50!|#%!s^'!sa+?!sa4!$Gv%58!#7D4~!#7D$59O!#GRGYO4S5:O3S5;!#78<!sK$<O2S5=!#7;950!#7;&5>!#7;KY!#7;H!tL$?!#7>$5@!#7><5<!#7>35>Q3>Q5!yP'52!#GRT!ts45@!#6}<!tQ3!#6}OXO!x#$A!#6}15A!#6}@XO!#GRU2dQ5?!#5z>Y!{o45<!z3&<!#5cI!w~$!%8M%5B!#5cC!sU$C!#5c>Y!#5cF!sm$D!ty&D!#5cCY!#5c@Y!#5c@Y!#5c@Y!#5c@Y!#5cF!uF$E!uF&E!#5cFY!#5c/E!#5c\Y!#5c@!#3=$!$Vr%5F!#5LD!sV$!#m$%5GQ5=O!#5D55!#vl%5;!#523!~c%3S5H!#52HZO4S5IO3S5J!#52<!sK$KO2S5L!#52:<!#52'M!#52KZ!#52H!tL$N!#52%O!#52=K!#524MQ3>Q5H!tt'C!#52T!ts45O!#52=K!#52]Y!#52$P!#522P!#52@Y!#52P!|Z1!#U\7!w7$QO1S5R!y~&R!#U\9!sL%S!zm&SQ5L!sL1!#F5,!sQ%T!sQ&T!#Ey05N!#6f>Z!#6f4!$\p%5K!#6fI!uI$U!tK&U!#6fC!sU$V!#6f>Z!#6fF!sm$W!ty&W!#6fCZ!#6f@Z!#6f@Z!#6f@Z!#6f@Z!#6fF!uF$!$T;%5X!#6fFZ!#6f/X!#6f\!tn5!#U\25IO3fXO2S5Y!tp&Y!#U\F5I!#Sz'WO2S5ZO2S5!#m,%5[!{82!tJ-5JQ!sR%\!t<&\!#724N!#72%]O!#U\J[O4S5^!t`+XO!#4%&!#7>7!sT$_O!#U\:5K!#7;'`!#7;K[!#7;H!tI$a!#7;%b!#7;=_!#7;4`Q3>Q5]!tt'V!#U_W[!#U_45^!xp$!#U_/5b!#7T=_!#7T]Z!#7T$c!#7T2c!#7T@ZO!#U_Z2dQ5a!#5}>\!#?q48!sK7S5!$V8%5d!#6<I!s[$!$V=%5e!#6<C!sU$f!#6<>\!#6<F!sm$g!ty&g!#6<C\!#6<@\!#6<@\!#6<@\!#6<@\!#6<F!uF$h!uF&h!#6<F\!#6</h!#6<\!y16!#TaA!t{$iO3S5!$S%%5j!#F;D!sV$k!y>&k!#Ta&d!{%%!s^'!sa+?!sa4!#n3%5l!#6I3!#405\!#bf$3S5mO!#FiG]O4S5nO3S5o!#6Q<!sK$pO2S5q!#6T:d!#6T'r!#6TK]!#6TH!tL$s!#6T%t!#6T=p!#6T4rQ3>Q5m!tt'f!#FiT!ts45t!#6;=p!#6;]\!#6;$u!#6;2u!#6;@\O!#FiS!#6%8]!{v45p!z:&p!#5jI!wq$v!{R&v!#5jC!sU$w!#5j>]!#5jF!sm$!%4A%5x!#5jC]!#5j@]!#5j@]!#5j@]!#5j@]!#5jF!uF$y!uF&y!#5jF]!#5j/y!#5j\]!#5j@!#30$z!ti&z!#5SD!sV${!y#&{Q5qO!#5K55!%<>%5o!#D\4s!#4}%|!#4}H^O4S5}O3S5~!#4}<^O4S60O2S61!#4}:!#q>%1S62!#4}K^!#4}H!tL$3!#4}$64!#4}<60!#4}362Q3>Q5|!tt'w!#4}T!ts464!#4}<!tQ3!#4}O]O4O3S65!#4}165!#4}@]!#4}N!|X1!#Tf7!w5$6O1S67!y|%67!#Tf9!sL%8!zk%68Q6!{C2!#Tf,!sQ%9!sQ&9!#Tf063!~`,f!wG8!|p16!#s3%6!#s3J!uI$:!tK&:!#6dC!sU$;!#6d>^!#6dF!sm$!#fI%6<!#6dC^!#6d@^!#6d@^!#6d@^!#6d@^!#6dF!uF$=!uF&=!#6dF^!#6d-6=!#6d\!tn5!#Tf3}O3f\O2S6!$Z4%6>!#TfG}!#S+'[O2S6?O2S6@!y@&@!{82!tJ-5~Q!sR%A!t<&A!#703!#4a$3S6BO!#TfJ_O4S6C!t`+!$|N$!#7<;!sT$DO!#Tf:6!#s/'6E!#79K_!#79H_!$'D&6F!#76=D!#764EQ3>Q6B!tq';!#TcW_!#Tc46C!xm$!#Tc/6F!#7O=D!#7O]^!#7O$G!#7O2G!#7O@^O!#Tc]!#5o5_!#?a4!y;5`O4S6H!zc&H!#6-I!s[$!%C[%6!%C[D!sU$!%C[?`!#6-F!sm$!#ei%6!%C[D`!#6-@`!#6-@`!#6-@`!#6-@`!#6-F!uF$!$[|%6!%C[G`!#6-/!%C[]!tn5!#TXB!t{$MO3S6!%Cf%6N!#F'C!sV%O!y>&O!#4X%6H!zv%!s^'!sa+?!sa4P!t9&P!#TXF`!#TX&6QO!#FYGaO4S6RO3S6S!#6C<!sK$TO2S6U!#6F:H!#6F'V!#6FKa!#6FH!tL$W!#6I%X!#6I=!%Cq46VQ3>Q6Q!tt'J!#FYT!ts46X!#60=!%CX^`!#60$Y!#602Y!#60@`O!#FYZ6!$QZ%6T!#5II!wP$!%C'%6Z!#5IC!sU$[!#5I>a!#5IF!sm$!#li%6\!#5ICa!#5I@a!#5I@a!#5I@a!#5I@a!#5IF!uF$]!uF&]!#5IFa!#5I/]!#5I\a!#5I@!~g%!$\d%6^!#52D!sV$!%FS%6_Q6UO!#5&56S!sw&S!#D,4W!#4\%`!#4\HbO4S6aO3S6b!#4\<!sK$cO2S6d!#4\:T!#4\'e!#4\Kb!#4\H!tL$f!#4\%g!#4\=c!#4\4eQ3>Q6!#sG&6[!#4\T!ts46g!#4\=c!#4\]a!#4\$h!#4\2h!#4\@a!#4\L!|V1!#T57!w3$iO1S6!#jY%6j!#T5:!sL$!#jO%6kQ6d!sL1!#T5-!sQ$l!sQ&l!#T51!#p{,f!wE8!|n16c!tg&c!#6bI!uI$!$ZK%6m!#6bC!sU$n!#6b>b!#6bF!sm$!#^o%6o!#6bCb!#6b@b!#6b@b!#6b@b!#6b@b!#6bF!uF$!#h6%6p!#6bFb!#6b/p!#6b\!tn5!#T526aO3f`O2S6!$\e%6q!#T5F6a!#RS'_O2S6rO2S6!%F_%6s!{82!tJ-6bQ!sR%t!t<&t!#7-4f!#7-%uO!#T5JcO4S6v!t`+`O!#3}&!#7:7!sT$wO!#T5;c!#77'x!#77Kc!#77Hc!#T5'y!#74=w!#744xQ3>Q6u!tq'n!#T5Wc!#T55v!xm$!#T50y!#7M=w!#7M]b!#7M$z!#7M2z!#7M@bO!%0Vc6!%Hi%6w!#5PIdO4S6!#lD%6{!#5PC!sU$|!#5P>d!#5PF!sm$!%}O%6}!#5PCd!#5P@d!#5P@d!#5P@d!#5P@d!#5PF!uF$~!uF&~!#5PFd!#5P/~!#5P\!tn5!#SWBdO4S70O3S71!u$%71!#EKC!sV%!sI$:Q7!#3z=!t'$!}g$!#5m4!#54/!sx%!$Z@%74!#SnFd!#Sn&7!&&#IeO4S76O3S7!&&#=!sK$8O2S7!&&#:73!#6#&7:!#6#Ke!#6#H!tL$;!#6&$7<!#6&<7!&%z47:Q3>Q7!&%u&6|!#F8T!ts47<!#5i<!tQ3!#5iOdO!x#$=!#5i17=!#5i@dO!#F8U!#5@8!w0$>!{$&>!#5@C!sU$?!#5@>e!#5@F!sm$@!{L&@!#5@Ce!#5@@e!#5@@e!#5@@e!#5@@e!#5@F!uF$!#mq%7A!#5@Fe!#5@-7A!#5@\e!#5@@!~G%B!ti&B!#5%D!sV$C!y#&CQ7!%~077!#ya%77!#4P3!}m%3S7D!#4<HfO4S7EO3S7F!#4<<!sK$GO2S7H!#4<:!%}t'7I!#4<Kf!#4<H!tL$J!#4<%K!#4<=G!#4<4IQ3>Q7D!tt'?!#4<T!ts47K!#4<=G!#4<]e!#4<$L!#4<2L!#4<@e!#4<J!|T1!#SL7!w1$MO1S7!#iM%7N!#SL9!sL%!#iC%7OQ7H!sL1!#SL,!sQ%!%DL%7P!#SL07!#oo,f!wC8!|l17G!tg&G!#DzI!uI$Q!tK&Q!#6`C!sU$R!#6`>f!#6`F!sm$!#^+%7S!#6`Cf!#6`@f!#6`@f!#6`@f!#6`@f!#6`F!uF$!#gK%7T!#6`Ff!#6`/T!#6`\!tn5!#SL27EO3fdO2S7!%Bp%7U!#SLF7E!#Qj'cO2S7VO2S7W!y@&W!{82!tJ-7FQ!sR%!$YK%7X!#7+4J!#7+%YO!#SLJgO4S7Z!t`+!#Tq$!#78;!sT$!{f$!#758G!#75'\!#75Kg!#75Hg!#SL&7]!#72=[!#724\Q3>Q7Y!tq'R!#SLWg!#SL47Z!xm$!#SL/7]!#7K=[!#7K]f!#7K$^!#7K2^!#7K@fO!%+ya!#527!xt$!#k;%7!&2hDhO4S7!&2h?h!#52F!sm$!&2h%7!&2hDh!#52@h!#52@h!#52@h!#52@h!#52F!uF$!&2h%7!&2hGh!#52/!&2h]!tn5!#S-B!t{$cO3S7!$[V%7!&2hD!sV%!$[Q%7e!#3\<!t'$f!z9%Q!#5O1!#S-0!sx$!$[,%7g!#S-Fh!#S-'hO!#EpGiO4S7iO3S7j!u$=!sK$kO2S7l!#5a:f!#5a'm!#5aKi!#5aH!tL$n!#5d%o!#5d=k!#5d4mQ3>Q7h!tt'!&3CU!ts47o!#5K=k!#5K]h!#5K$p!#5K2p!#5K@hO!#EpM!#4a8!w$$q!#4a>i!#4aF!sm$!%FH%7r!#4aCi!#4a@i!#4a@i!#4a@i!#4a@i!#4aF!uF$!%Fv%7s!#4aFi!#4a/s!#4a\i!#4a@!}h%!#mv%7t!#4JD!sV$!%HO%7uQ7lO!#4'57!#w{%7j!#BI4n!#3]%v!#3]HjO4S7wO3S7x!#3]<!sK$yO2S7z!#3]:k!#3]'{!#3]Kj!#3]H!tL$|!#3]%}!#3]=!%H>47{Q3>Q7v!tt'q!#3]T!ts47}!#3]=!%G}^i!#3]$~!#3]2~!#3]@i!#3]H!|R1!#RM7jO4S80O1S8!#hC%81!#RM9!sL%!s?$:Q82Q7z!sL1!#RM,!sQ%3!sQ&3!#RM1!#ne,f!wA8!|j17!$_M%7y!#RMI!uI$4!tK&4!#DAC!sU$5!#6^>j!#6^F!sm$!%Cm%86!#6^Cj!#6^@j!#6^@j!#6^@j!#6^@j!#6^F!uF$!#_K%87!#6^Fj!#6^-87!#6^\!tn5!#RM3wO3fhO2S8!%Fl%88!#RMGw!#Pk'gO2S89O2S8!$ZD%8:!{82!tJ-7xQ!sR%!%9v%8!%9v4!#4[$3S8<O!#RMJkO4S8=!t`+hO!#3y&!#767!sT$>O!#RM;y!#73&8?!#73Kk!#73Hk!#RM&8!%H0=!tj$!#7008?Q3>Q8<!t^&85!#RMWk!#RM48=!xm$!#RM/8!%HI=!tj3!#7IOjO!xF$!%HI28!%HIAjO!$T&]!#4U5k!~2/!#4R4l!#4RFlO4S8!#kP%8B!#4RCl!#4R@l!#4R@l!#4R@l!#4R@l!#4RF!uF$C!uF&C!#4RFl!#4R/C!#4R\!tn5!#QmB!t{$DO3S8!%I$%8E!#DIC!sV%!&5~%8!#n]=!t'$G!yY%Q!#4o1!#46/!sx%!$Z=%8H!#QmFl!#Qm&8IO!#E6GmO4S8JO3S8K!u$=!sK$LO2S8M!#5%98!#`P'8N!#5%Km!#5%H!tL$O!#5+%P!#5+=L!#5+4NQ3>Q8!#rB'Y!vO8!#EJS!u/48P!#5#=L!#5#]l!#5#$Q!#5#2Q!#5#@lO!#EJK!#4Q8m!#4QF!w_$!%HM%8R!#4QCm!#4Q@m!#4Q@m!#4Q@m!#4Q@m!#4QF!uF$!#ol%8S!#4QFm!#4Q/S!#4Q\m!#4Q@!}X%!#o7%8T!#4:D!sV$!%Jj%8UQ8MO!#3s58!$d}%8K!#3a3!|~%3S8V!#3MHnO4S8WO3S8X!#3M<!sK$YO2S8Z!#3M:L!#3M'[!#3MKn!#3MH!tL$\!#3M%!#lz=8Y!#3M4[Q3>Q8V!#3M<m!#3MV!u/48!#lu=!te3!#3MOm!#3M$!#lu28!#luAm!#3MF!|d1!#Qo7!wA$_O1S8!&34%8`!#Qo:!sL$!&3&%8aQ8Z!sL1!#Qo-!sQ$b!sQ&b!#Qo08\!~l,f!w?8!||18!%NN%8Y!#QoI!uI$!'IW%8c!#QoC!sU$d!tb,m!tbF!#6p5!sm$!&,4%8e!#6pCn!#6p@n!#6p@n!#6p@n!#6p@n!#6pF!uF$!&wg%8f!#6pFn!#6p/f!#6p\!tn5!#Qo28WO3flO2S8!#mP%8g!#QoF8W!#P5'kO2S8hO2S8!'Mv%8i!{82!tJ-8XQ!sR%!#as%8!#as4!#4m$3S8kO!#QoJoO4S8l!t`+!#c5$!#7H;!sT$mO!#Qo:8Y!#7E'n!#7EKo!#7EHo!#Qo'!#nX=!tj$!#7B1nQ3>Q8k!tq'd!#QoWo!#Qo5l!xm$!#Qo0!#nq=!tj3!#7GOn!#7G$!#nq28!#nqAnO!$~s^m!u}8!#43CpO4S8!$Z_%8!&8FDp!#43@p!#43@p!#43@p!#43@p!#43F!uF$!#p|%8!&8FGp!#43/!&8F]!tn5!#QPB!t{$sO3S8!#ns%8!#nsD!sV%!#ns%8u!~]=!t'$v!y:%Q!#4P1!#QP0!sx$!$X6%8w!#QPFp!#QP'xO!#E%GqO4S8yO3S8z!u$=!sK${O2S8|!#4b:v!#4b'}!#4bKq!#4bH!tL$~!#4e$90!#4e={!#4e4}Q3>Q8x!#E%<p!#E%V!u/490!#4`={!#4`]pO4O3S91!#4`191!#4`@pO!#E%Sn!w>89!u]$UQ92!#40Cq!#40@q!#40@q!#40@q!#40@q!#40F!uF$!&7_%93!#40Fq!#40-93!#40\q!#40@!}7$9!$[h%94!#3qD!sV$!&}O%95Q8|O!#3R58!%Qi%8z!#@q4!&4f%96!#3+HrO4S97O3S98!#3+<!sK$9O2S9:!#3+:{!#3+&9;!#3+Kr!#3+H!tL$!'_I%9!'_I=99!#3+39;Q3>Q96!#3+<q!#3+V!u/49!'_X=!te3!#3+Oq!#3+$>!#3+2>!#3+@q!#3+D!|b1!#Q,7!w?$?O1S9!$[C%9@!#Q,9!sL%A!zu&AQ9:!sL1!#Q,,!sQ%!&4}%9B!#Q,09!'^O?r!|z49!''K%99!#Q,I!uI$!$X~%9C!#Q,C!sU$D!tb,m!tbF!#6n5!sm$!#j$%9E!#6nCr!#6n@r!#6n@r!#6n@r!#6n@r!#6nF!uF$!&4_%9F!#6nFr!#6n/F!#6n\!tn5!#Q,297O3fpO2S9!$UR%9G!#Q,F97!#OK'oO2S9HO2S9!%H4%9I!{82!tJ-98Q!sR%J!t<&J!#7:3!#4k$3S9KO!#Q,JsO4S9L!t`+pO!#3u&!#7F7!sT$MO!#Q,:99!#7C'!#msLs!#7CHs!#Q,&9!&6t=!tj$!#7@1NQ3>Q9K!tq'D!#Q,Ws!#Q,49L!xm$!#Q,/9!&75=!tj3!#7EOr!#7E$!&7529!&75ArO!${kc!#3l5!xt$!&{a%9Q!#3lCt!#3l@t!#3l@t!#3l@t!#3l@t!#3lFtO4S9!#p,%9R!#3lFt!#3l/R!#3l\t!#C\@!}g6!t{$SO3S9!#m|%9!#m|D!sV%!#m|%9U!~>=!t'$V!xs%Q!#411!#3P/!sx%!&9D%9W!#PfFt!#Pf&9XO!#D`GuO4S9YO3S9!'d\=!sK$[O2S9\!#4C:V!#4C']!#4CKu!#4CH!tL$^!#4F%_!#4F=!$\e49]Q3>Q9X!#D`<t!#D`V!u/49_!#4A=!$\`^t!#4A$`!#4A2`!#4A@t!#D`H!#3Q8u!#3Q@u!#3Q@u!#3Q@u!#3Q@u!#3QF!y#$!$\r%9a!#3QFu!#3Q/a!#3Q\u!#3Q@!|X%!$\=%9b!#3:D!sV$!#pG%9cQ9!'e}79Z!sw&Z!#?s4!'ek%9d!~MIvO4S9eO3S9f!~M=!sK$gO2S9h!~M;!'ek'9i!~MLv!~MI!tL$j!~M&k!~M>g!~M5i!~M$d!~M=u!~MW!u/49k!~M>g!~M^u!~M%l!~M3l!~MAu!~MC!|`1!#P,7!w=$mO1S9n!z+&n!#P,:!sL$!&|O%9oQ9h!sL1!#P,-!sQ$p!sQ&p!#P,1j!~h,f!w;8!|x19!#t#%9g!#P,I!uI$!'h1%9q!#P,C!sU$r!tb,m!tbF!#C?5!sm$!$Z=%9s!#C?Cv!#6l@v!#6l@v!#6l@v!#6l@v!#6lF!uF$!#j}%9t!#6lFv!#6l/t!#6l\!tn5!#P,3eO3ftO2S9!'jK%9u!#P,Ge!#NK'sO2S9vO2S9w!y@&w!{82!tJ-9fQ!sR%!&77%9x!#784j!#78%!'f]%!#P,EwO4S9!'X/+tO!#3s&!#7D7!sT${O!#P,;g!#7A'|!#7AKw!#7AHw!#P,'!$]/=9!#lM49|Q3>Q9!'fc&9r!#P,Ww!#P,5z!xm$!#P,0!$]H=9!#lR^v!#7C$!$]H29!$]HAvO!#z4^r!u}8!#37=x!#37@x!#37@x!#37@x!#37FxO4S:!v-$UQ:0!#37Fx!#37-:0!#37\x!#B}@!}26!t{$1O3S:2!u$&2!#C<C!sV%!$`s%:3!}a=!t'$!|h$!#3T4!~s0!sx%5!tP&5!#OPFx!#OP&:!#m2IyO4S:7O3S:!#m2=!sK$9O2S:!#m2::!+w>&S:!#m2Ly!#3fH!tL$!#m2%:!#m2=:!#m24:;Q3>Q:!#m2=x!#D%V!u/4:!#m2=:!#m2^xO!x;$!#m22:!#m2Ax!#D%F!#308y!#30@y!#30@y!#30@y!#30F!x^$?!{\&?!#30Fy!#30/?!#30\y!#30@!|7%!#p7%:@!~qE!sV$!#pA%:AQ:!#h/7:!$f2%:!',x4!{]%3S:B!~+IzO4S:CO3S:D!~+=!sK$EO2S:F!~+;!#gs':G!~+Lz!~+I!tL$H!~+&I!~+>E!~+5G!~+$B!~+=y!~+W!u/4:I!~+>E!~+^y!~+%J!~+3J!~+Ay!~+A!|^1!#O,7!w;$KO1S:!&4|%:L!#O,9!sL%M!zq&MQ:F!sL1!#O,,!sQ%N!sQ&N!#O,0:!'mu?z!|v4:!#v9%:E!#O,I!uI$!%JK%:O!#O,C!sU$P!tb,m!tbF!#O,5!sm$!#kF%:!#kFDz!#Bt@z!#6j@z!#6j@z!#6j@z!#6jF!uF$!#kF%:!#kFGz!#6j/!#kF]!tn5!#O,2:CO3fxO2S:!$[w%:S!#O,F:!&HN+wO2S:TO2S:!#kH%:U!{82!tJ-:DQ!sR%V!t<&V!#764!'mQ%:WO!#O,J{O4S:X!t`+xO!#3q&!#7B7!sT$YO!#O,::E!#7?'Z!#7?K{!#7?H{!#O,&:[!#7<=!$ZW4:ZQ3>Q:!'o:&:P!#O,W{!#O,4:X!xm$!#O,/:[!#7A=!$Z\^z!#7A$\!#7A2\!#7A@zO!#O,^s!u}8!~p>|!~pA|!~pA|!~pG|O4S:!&8O%:!&8OG|!~p0!&8O]|!#B\@!|k6!t{$^O3S:!'l+%:_!#BsD!sV$`!~n&`!}B=!t'$a!ww%Q!#351!#Nf0!sx$!#lN%:b!#NfF|!#Nf'cO!#C`G}O4S:dO3S:!%H;=!sK$fO2S:g!#3G:a!#3G'h!#3GK}!#3GH!tL$i!#3J%j!#3J=f!#3J4hQ3>Q:c!#C`<|!#C`V!u/4:j!#3E=f!#3E]|!#3E$k!#3E2k!#3E@|!#C`D!~g9}!~gA}!~gA}!~gG!x=$!&|x%:l!~gG}!~g0l!~g]}!~gA!{n%m!ti&m!~PE!sV$!'mO%:nQ:gO!~16:!$fr%:e!#>54i!}c&o!}cI~O4S:pO3S:q!}c=!sK$rO2S:s!}c;!%Pv':t!}cL~!}cI!tL$u!}c&v!}c>r!}c5t!}c$o!}c=}!}cW!u/4:v!}c>r!}c^}!}c%w!}c3w!}cA}!}c?!|\1!#NC7!w9$xO1S:!%B`%:y!#NC:!sL$z!zo&zQ:s!sL1!#NC-!sQ$!&4G%:{!#NC1u!~d,f!w78!|t1:!$`0%:r!#NCI!uI$|!tK&|!#NCC!sU$}!tb,m!tbF!#NC5!sm$!&3L%:~!#NCC~!#5c-s!sEAt!sEAu!sEAv!uFGw!uF8;!#j9%;!#j9G~!#6h-;!#j9]!tn5!#NC3pO3f|O2S;!%L?%;1!#NCGp!#La'{O2S;2O2S;!#j;%;3!{82!tJ-:qQ!sR%!$X^%;!&5H4!#4e$3S;!&54%!#NCDp+01@O4S;!,$Z+!$Y&$!#7C:!sW+7O!#NI;!#t]%1S;8!#7CJ!s}&O!#7FD!sP&!#7F$;9!#7F<!tp$!#7F0;8Q3>Q;!&5F&:}!#NOV!ty+!xE1;6!x|$!#NR/;9!#7N<!tm3!#7NO~O!xU$:!#7N1;:!#7N@~O!#NR^t!v$;!~c=p+01A!~f@!sH0!~i>!sN&S;!%M/%;;!~lF!s[&!~o-;!~o\!tw9!#NEA!u++<O3S;!'#F%;=!#BvC!sV%!&9a%;>!}D@!t-$?!wp%Q!#3=1!~\0!s{%!#kj%;@!#NKE!v^'!#3[$A!#CiGp+01BO4S;BO3S;C!u1@!sN$DO2S;E!#3R9;?!#3R'F!#3RNB!#3RK!tR$G!#3U%H!#3U=!&~04;FQ3>Q;A!#Cu;!v^'!#CxR!u88;H!#3S=!&~1]!{?'3S;I!#3V2I!#3V?!{y+O!#3?9Q!~v?B!~vDB!~vJ!x1$!$\/%;J!~vJB!~v0J!~v`B!~vA!{q%!%@=%;K!~\E!sV$L!~\&LQ;EO!~:6;!%QE%;C!~$4!{6%3S;M!}iLCO4S;NO3S;O!}i@!sN$PO2S;Q!}i;D!}i+R!}iOC!}iL!tR$S!}i&T!}i>P!}i5R!}i$M!}i@B!}iZ!u84;T!}i>P!}iaB!}i%U!}i3U!}iDB!}i=!|{1!#Nj6!wF+VO1S;!$Xz%;W!#Nm9!sL%X!{0&XQ;Q!sL1!#Nm,!sQ%Y!sQ&Y!#Nm0;S!#31+f!wA;!}81;!'&_%;P!#NpH!uO+!&{o%;!&{oC!sX+!&{r>!tk9!#Ny4!ss+!&{x%;!&{xC!t$0!#O#7!sH4t!sHDu!sHDv!uXJw!uX<!#ja%;]!#7PIC!#7P/]!#7P_!tw5!#O<2;NO3p+01AO2S;!&|B%;^!#O?F;N!#MZ&p+01@O2S;_O2S;!#jo%;`!{e2!tP-;OQ!sR%!$Y\%;a!#7z4S!#7z%!+V=%!#OBHDO4S;c!tf/AO!#4Q&!#81:!sZ$dO!#OE:;P!#8-'e!#8-ND!#8-KD!#OE'f!#8'=d!#8'4eQ3>Q;!+VR&;[!#OEZD!#OE5c!y,'!#OH0f!#80=d!#80`C!#80$g!#802g!#80CCO!#ON^u!v1;!~bAE!~bJEO4S;!'kk%;h!~bJE!~b0h!~b`EO!#O+U!u+$iO3S;!%LO%;!'ktD!sV%!'$K%;k!}'@!t-$l!wN%Q!#3#1!#O+0!s{$!#lQ%;m!#O+IE!#O+'n!#DAKFO4S;oO3S;p!u1@!sN$qO2S;r!#39:l!#39's!#39NF!#39K!tR$t!#3<%u!#3<=q!#3<4sQ3>Q;n!#DA?E!#DAY!u84;u!#37=q!#37`E!#37$v!#372v!#37CE!#DA@!~R<F!~RJ!we$!%H?%;w!~RJF!~R0w!~R`F!#N`A!{M$!$\S%;x!~8E!sV$y!~8&yQ;rO!}n6;!'-H%;p!#=d4t!}E&z!}ELGO4S;{O3S;|!}E@!sN$}O2S;~!}E;!&9_%1S<0!}EOG!}ELGO4S<1!}E%<2!}E>}!}E4<0!}E$z!}E@F!}EZ!u84<2!}E>}!}EaF!}E$<3!}E2<3!}EDF!}E;!|y1!#N^:!wD$4O1S<!$X0%<5!#N^9!sL%!,Dm%<6Q;~!sL1!#N^,!sQ%!+UD%<7!#N^0<1O!#N^@G!#N^4!''C%;}!#N^L!uO$!'jr%<8!#N^F!sX$9O!#N^@G!#N^I!ss$!,C/%<:!#N^FG!#N^CG!#N^CG!#N^CG!#BzCG!#7NI!uX$!#k$%<!#k$JG!#7N-<!#k$`G!#N^D{!#HW$EO2S<!'mX%<<!#N^G{!#Lv-DO2S<=O2S<!#k,%<>!{e2!tP-;|Q!sR%!$Y3%<?!#7x3!#5E$3S<@O!#N^MHO4S<A!tf/!#`z$!#8/>!sZ$BO!#N^;}!#8+'C!#8+NH!#8+KH!#N^&<!,Ey=!tp$!#8%1CQ3>Q<@!vP'9!#N^ZH!#N^4<A!y,'!#N^/<!,F#=!tp3!#8-RG!#8-$!,F&2<E!#8-CG!#N^_v!v1;!~@GIO4S<!%J[%<F!~@JI!~@0F!~@`I!#N<V!u+$GO3S<!&8^%<H!#C&C!sV%!%Jb%<I!|a@!t-$J!w+%!~]3!}|0!s{%!#l9%<K!#N<II!#N<&<L!#CuKJO4S<MO3S<N!u1@!sN$OO2S<P!~o:<J!~o+Q!~oOJ!~oL!tR$R!~r&S!~r>O!~r5Q!~r$L!#Cu?I!#CuY!u84<S!~m>O!~maI!~m%T!~m3T!~mDI!#CuHw!wA<!&|8%<U!~-JJ!~-0U!~-`J!~-A!{%%!$[>%<V!}lE!sV$!&}o%<WQ<P!}J7<!'-p%<N!#<v4R!|y&X!|yLKO4S<YO3S<Z!|y@!sN$[O2S<!%G}:<O!|y+]!|yOK!|yL!tR$!%H'%<!%H'=<!%H'4<]!|y$X!|y@J!|yZ!u84<!%H1=<[!|yaJ!|y%!%H42<`!|yDJ!|y9!|w1!#Mn:!wB$aO1S<!$W8%<b!#Mn:!sL$!%DV%<cQ<!-3|<!sQ%d!sQ&d!#Mn1^!#MnAK!}44<!-3h%<[!#MnL!uO$!&yi%<e!#MnF!sX$f!#MnAK!#MnI!ss$!%>k%<g!#MnFK!#MnCK!#MnCK!#MnCK!#MnCK!#BTI!uX$!#ij%<!#ijJK!#7L/!#ij`K!#MnC<Y!#Gg$IO2S<!,{T%<i!#MnF<Y!#L--HO2S<jO2S<!#io%<k!{e2!tP-<ZQ!sR%!$X\%<!+VV4!#5C$3S<m!#MnNLO4S<n!tf/IO!#4M&!#8,:!sZ$oO!#Mn:<!%MZ'<p!#8&NL!#8&KL!#Mn'q!#8#=o!#8#4pQ3>Q<!'%h&<f!#MnZL!#Mn5n!y,'!#Mn0q!#8+=o!#8+`!/$C$<r!#8+2r!#8+CK!#Mn[!}vB!y1$!%JB%<s!}vJM!}v/!s~9M!#<\$!~5\M!#McVMO4S<tO3S<!%HR%<u!#BuD!sV$!+YC%<v!|V@!t-$w!vy%!~R3!#Mc0!s{$!#k<%<x!#McIM!#Mc'y!#ChKNO4S<zO3S<{!u1@!sN$|O2S<!-0e:<w!~d+~!~dON!~dLNO4S=!-0k%=!-0k=<!-0k4<~!~g$y!#Ch?M!#ChY!u84=1!~b>|!~ba!-b@$=!-102=2!~bDM!#Ch=!}c>N!}cEN!}cbN!#M@AzO3S=!&5^%=3!}IE!sV$!&~|%=4Q<!-&27<{!|m&{!|m4!y{%3S=5!|VLOO4S=6O3S=7!|V@!sN$8O2S=!'iH:<!-%y'=:!|VOO!|VL!tR$!'iN%=!'iN==!'iN4=:Q3>Q=5!|V@N!|VZ!u84=!'ih==8!|Va!-[5$=!'ik2==!|VD!-[87!yq0!#M>;!w@$>O1S=!#jM%=?!#M>9!sL%!+Uj%=@Q=!-kQ<!sQ%!%C8%=A!#M>0=;!#M>AO!}24=!%Cb%=8!#M>L!uO$!&5S%=B!#M>F!sX$C!#M>AO!#M>I!ss$!,C[%=D!#M>FO!#M>CO!#M>CO!#M>CO!#M>CO!#M>I!uX$!%?V%=E!#BFIO!#7a-=E!#7J_O!#M>C=6!#G7$MO2S=!#jg%=F!#M>F=6!#KV-LO2S=GO2S=!-se%=H!{e2!tP-=7Q!sR%!-1J%=I!#7t4!'lz%=J!#M>NPO4S=K!tf/!&p:$!#8'>!sZ$LO!#M>:=!'m4'=M!#8$NP!#8$KP!#M>&=N!#7}=!&{V4=MQ3>Q=J!tw'C!#M>ZP!#M>4=K!y,'!#M>/=N!#8&=L!#8&`O!#8&$O!#8&2O!#8&CO!#M>\!}>>P!#AyDP!#AyaQ!#L^VQO4S=PO3S=!%J=%=Q!#B;C!sV%R!}P&R!{v@!t-$S!vA%!}r3!}90!s{%!&3h%=T!#L^IQ!#L^&=U!#C-KRO4S=VO3S=W!u1@!sN$XO2S=Y!~+;S!~++Z!~+OR!~+L!tR$[!~/&\!~/>X!~/5Z!~/$U!#C-?Q!#C-Y!u84=\!~&>X!~&a!-Vh$=]!~&3]!~&DQ!#C-:!|S<R!|SA!yN%!$W`%=!+T|D!sV%!'hg%=_Q=Y!{o7=!$`y%=!&:u4!xk%3S=`!{FLSO4S=aO3S=b!{F@!sN$cO2S=!+U&:=X!{F+!$W4OS!{FL!tR$!+U0%=!+U0==!+U04=e!{F$`!{F@R!{FZ!u84=!+UJ==c!{Fa!-NV$=!+UM2=h!{FD!-NY5!yo0!#KL;!w>$iO1S=!$Sx%=!+U;:!sL%!#h}%=kQ=!+U;<!sQ%!+U;%=!+U;1=f!#KLAS!#KL4!+U>%=c!#KLL!uO$!+UA%=m!#KLF!sX$n!#KLAS!#KLI!ss$!+UJ%=o!#KLFS!#KLCS!#KLCS!#KLCS!#KLCS!#KLI!uX$!$N:%=p!#KLIS!#KL/p!#@u_S!#KLDa!#EE$QO2S=!&z+%=!+UeG=a!#Id-PO2S=rO2S=!+Uh%=s!{e2!#KL-bQ!sR%!&2|%=!+Uh4!#5?$3S=u!#KLNTO4S=v!tf/!$i_$!#8%>!sZ$!+Uq<=!+Uq'=x!#7~NT!#7~KT!#KL'!+Uw==!+Uw4=xQ3>Q=!+Uw&=n!#KLZT!#KL5v!y,'!#KL0!+U}==w!#8$`S!#8$$!+V$2=z!#8$CSO!$@T^{!v1;!#J>SUO4S={O3S=!-n~%=|!#A'D!sV$!-0]%=}!zh@!t-$~!u3%!|d3!#J>0{O3S>!vR$UQ>0!#J>IU!#J>&>1!#AvKVO4S>2O3S>3!u1@!sN$4O2S>5!|v;~!|v'>6!|vOV!|vL!tR$7!|y%>8!|y=>4!|y4>6Q3>Q>1!#Av?U!#AvY!u84>8!|t=!tk3!|tS!-Ix$>9!|t2>9!|tDU!#AvA!|/0!y&%!$WI%>:!{mD!sV%;!{m%>;Q>5!{K7>!#o;%>!/[d4!xG%3S><!zzLWO4S>=O3S>!%?~@!sN$?O2S>@!zz:>4!zz+A!zzOW!zzL!tR$B!zz&C!zz>?!zz5A!zz$<!zz@V!zzZ!u84>C!zz>?!zza!-AG$>D!zz3D!zzD!-AJ3!ym0!#Ip;!w<$EO1S>!#ev%>!/Zi:!sL%!-&k%>GQ>@!sL1!#Ip,!sQ%!#f&%>!/Zi1>B!#IpAW!#:73>!#p&%>?!#IpL!uO$!$QH%>I!#IpF!sX$J!#IpAW!#IpI!ss$!$Qr%>K!#IpFW!#IpCW!#IpCW!#IpCW!#IpCW!#IpI!uX$!&0W%>L!#IpIW!#Ip->L!#Ip_W!#IpC>=!#Ci$UO2S>!-s-%>M!#IpF>=!#H0-TO2S>NO2S>!&0y%>O!{e2!tP->>Q!sR%!%:s%>!,>T4!#5=$3S>Q!#IpNXO4S>R!tf/U!#4G'!#8#:!sZ$SO!#Ip:>!%Nq'>T!#7|NX!#7|KX!#Ip&>U!#7y=S!#7y4TQ3>Q>!$Y;&>J!#IpZX!#Ip4>R!y,'!#Ip/>U!#7~=S!#7~`W!#7~$V!#7~2V!#7~CWO!$<Vc!{z1RO3S>!#b@%>W!#@EC!zJ9YO4S>XO3S>!%D4%>Y!zF@!sV$Z!ti%!|B3!{a0!s{%!$Mn%>[!#INIY!#IN'\!#ARKZO4S>]O3S>^!u1@!sN$_O2S>`!|T;Z!|T+a!|TOZ!|TL!tR$b!|W&c!|W>!-,64>a!|W$\!#AR?Y!#ARY!u84>c!|R>_!|Ra!-=h$>d!|R3d!|RDY!#AR?!~z1!y$$!$TN%>eQ>`!zq7>!#la%>^!#8&4b!zH&f!zHL[O4S>gO3S>h!zH@!sN$iO2S>j!zH;_!zH+k!zHO[!zHL!tR$l!zH&m!zH>i!zH5k!zH$f!zH@Z!zHZ!u84>m!zH>i!zHa!-4\$>n!zH3n!zHD!-4_1!yk0!#Hr;!w:$oO1S>!#e?%>p!#Hr:!sL$!&r5%>qQ>j!sL1!#Hr-!sQ$!/[@%>!/[@1>l!#HrA[!#Hr4!$Wn%>i!#HrL!uO$!#d{%>s!#HrF!sX$t!#HrA[!#HrI!ss$!$NV%>u!#HrF[!#HrC[!#HrC[!#HrC[!#HrC[!#HrI!uX$!-pg%>v!#HrI[!#Hr/v!#Hr_[!#HrDg!#Bk$YO2S>!%?]%>w!#HrGg!#G2-XO2S>xO2S>!%>%%>y!{e2!#Hr-hQ!sR%!'Uu%>!'Uu4!#5;$3S>{!#HrN\O4S>|!tf/Y!#4E'!#7}:!sZ$}O2S>!%>C:>i!#7}&?!%>CO\!#7}K!-8M%2S?!$Rd=>!%>@4?0Q3>Q>!+TX&>t!#HuZ\!#Hu5|O3S?2!vc%!#Hx/?!$Rl=>!%>Ha[O4O3S?!%>H2?!%>HD[!#Hxd?!vW$:Q?2Q>!%567!zAF!-&]$?!&,P%?4!#GiI]!#Gi&?!$QYL!,sG$?6!{E@^O4S?!&,X<!s[9]!#>E&1S?!&,oO^!{YL!tf$9!{\&:!{\=?!&,r4?8Q3>Q?!$Qj@]!#@XY!u84?:!{T=?7!{Ta!yC&;!{T3;!{TD]!#@X8!{0+!+W[%?6!z>4!w;%3S?!#i>L_O4S?=O3S?!#i>@!sN$?O2S?!#i>:?7!yn+!#i>O_!ynL!tR$!#i>%?!#i>=?!#i>4?A!yn$!#i>@^!ynZ!u84?!#i>=?!#i>a!~x&!#i>2?!#i>D!-#D/!yi0!#GF;!w8$EO1S?!#i:%?!#i::!sL%!#i:%?GQ?!#i:<!sQ%!#i:%?!#i:1?!#i:B!-$b4?!#i:%?!#i:M!uO$!#i:%?!#i:G!sX$!#i:B_!#GFI!ss$!#i:%?!#i:G_!#GFC_!#GFC_!#GFC_!#GFC_!#GFI!uX$!#i:%?!#i:J_!#GF-?!#i:`_!#GFC?!#i:%]O2S?!#i:%?!#i:G?!#i:/\O2S?NO2S?!#i:%?O!{e2!tP-?>Q!sR%!#i:%?!#i:4!#59$3S?!#i:O`O4S?RO3S?S!ti,]!#4F'!#7~:!s]$!0EY<?!#i='?U!#7{N`!#7{K!tO$V!#7{%W!#7{=!-$o4?UQ3>Q?!#i@&?!#i@[`!#GI4?!#i@%]!#GF1W!#8$=T!#8$`_!#8$$X!#8$2X!#8$C_!#GF_!#6F'!&u\%?!,zI4!wg%3!#?<KaO4O!$1J@aO4S?!&t7<?!+?L'?!$T_Ob!z6LbO4S?!$T_%?!$T_=!u59!sd$]!zP5ZQ3!/5J'W!un:!vi$!#?o?a!#?oY!ut4?!$UC=!u53!zmS!,{J$?!+P^2?^!zmDa!#?o3!xe+]!xe+_!xeOc!xeLcO4S?`!xe&a!xeS!sd$b!xe5_!xe,!yj%!xNAb!xNZ!u]4?a!xN>b!xNa!,pK$?!-s?2?c!xND!,pN,!#3g/!#E=;!vu$dO1S?!&jB%?e!#E=:!sL$f!#<V%!'aD&?bO2S?!&k</!#EH0!s\$h!s\&h!#EH1`!#EHAc!#EH4!%Fx%?b!#EHL!uZ$!+Oi%?i!#EHF!sX$j!#EHAc!#EHI!ss$k!u,&k!#EHFc!#EHCc!#EHCc!#EHCc!#EHCc!#EHI!uX$!%Ax%?l!#EHIc!#EH/l!#EH_c!#EHC!#;s8!u/$m!#?U$aO2S?!'cQ%?n!#EbGm!#Eb-`O2S?oO2S?!'cE%?pQ?!&t=7!#E+2!sn$!sa%!$T8%?q!#>F4`!#Eq%r!#EqNdO4S?s!tu/a!#4u'!#>^:!sZ$tO!#>^;b!#8w'u!#8wNd!#8wKd!#f6'!&tl=!tp$!#8Z1uQ3>Q?!-vq&?j!#EkZd!#Ek5s!y<'!#Ek0!&tw=!tp3!#8TRc!#8T$!&tz2?w!#8TCc!#Ek\!xT+!#ik%1!xQOe!xQLeO4S?x!xT$!#>GR!sa$!,?r4!u0,!,1U&!#>W,x!#>WDe!#>WYf!ujLfO4S?z!uj&!yK;!uj9!sa${!yea!,l_$?!/b52?|!yeDe!#?;4!w3+{!w35z!w3Ef!w3Zg!w3LgO4S?}!w3X!sa$~!w3a!,`G$@0!w32@0!w3D!,`J'!#9%/!#CF;gO4S@1O1S@!v6$UQ@2!#CF9!sL%!&wN%@!#P1&?~O2S@4!sW1!#CF,!s\%!+P`%@5!#CF1}!#CFAg!#CF4!&}s%?~!#CFL!uZ$!&2B%@6!#CFF!sX$7!#CFAg!#CFI!ss$!%=C%@8!#CFFg!#CFCg!#CFCg!#CFCg!#CFCg!#CFI!uX$!+Lz%@9!#CFIg!#CF-@9!#CF_g!#CFY!u/$:!#=0$eO2S@;!u;&!0OJG@:!#AO-dO2S@<O2S@!0OM%@=Q!|#1!#CF:!sn$!sa%!-tN%@!0O\4!#4;$3S@?!#CFNhO4S@@!tu/e!#5W'!#CF:!sZ$AO!#CF;!$eG'@B!#=sNh!#6zK!tO$C!#CI$@!&0p=@!0Ok4@BQ3>Q@!,G~&@7!#CIZh!#CI4@@!y?'!#CI/@!&0p=@A!#8U`g!#8U$!&0p2@!&0pDgO!#b6^!xZ'@A!#=53!w_%!#=5@h!#=5Yi!y9Li!#IY%!#=2R!t0%!wX^!,[L$@F!wX3F!wXDi!#=/-!tES!,LH$@!-yL2@G!tED!,LK%!#4//!#>L;kO4S@HO1S@!%Hv%@I!#>L:!sL$!0S3%@J!#3W?!s|$KO2S@!/_b<!sv%!'gC%@M!#>f0!xr9!s}$N!#?$Ak!#8h3@!#wc%@K!#?$L!t9$!#s%%@O!#?$F!sX$P!#?$Ak!#?$I!ss$!%D&%@Q!#?$Fk!#?$Ck!#?$Ck!#?$Ck!#?$Ck!#?$I!uX$!'gS%@R!#?$Ik!#?$/R!#?$_k!#?$Y!u/$S!#8g$iO2S@!%GD%@T!#?$GS!#=1-hO2S@UO2S@V!z%&VQ@!/`k:!#?$0SO3Q!sa%!$\s%@!%@54@!/`z%@X!#?$NlO4S@!%{g/iO!#?$B!sZ$ZO!#?$:@!/a''@[!#?$Nl!#8mK!,Rf%2S@!#r}=!tp$!#>}1[Q3>Q@!&3$&@P!#>}Zl!#>}5!&$-%i!#>}1!#rF=!tp3!#9+Rk!#9+$!%Hc2@!%HcDk!#>}[!trSlO4O!$DF2!saJm!sa$!uACm!#;G+!t/Sn!t/H!,@y5!#<N:oO4S@^O1S@!'g{%@_!#<N:!sL$!&|$%@`!|}@!s|$aO2S@bO!#<N;!sv$!&77%@c!#<NF!s}$d!#<NA!,9%4@!&}Y%@a!#<NL!t9$!$aV%@!&6~G!sX$!&6~Bo!#<NI!ss$!&6~%@!&6~Go!#<NCo!#<NCo!#<NCo!#<NCo!#<NI!uX$!&6~%@!&6~Jo!#<N/!&6~`o!#<NY!u/$i!#68$mO2S@!%Lz%@j!#<NGi!#:W-lO2S@kO2S@!%Ln%@lQ!|A1!#<N;iO3Q!sa%!&yo%@!&yo4@d!#<N%n!#<NM20O4S@o!tu/mO!#<NA!sZ%pO!#<N;!'q@'@q!#<NM20!#<NJ20!#<N'r!#<N=!/g$4@qQ3>Q@!&ya&@!&7OZ!ty%!xZ2o!y<'!#<N0r!#<N=p!#<N`o!#<N$s!#<N2s!#9&Co!#<N[!#:bQ!vH$!#:bC21O4O1g00@`Q!#T[I22O!xo$tO2!sS$!#;EE23O4S@uO1S@!$dm%@v!#;E:!sL$!+X/%@w!{t@!s|$xO2S@yO!#;E;!sv$!'im%@z!#;EE!s}%{!#;E@23!#;E4!&7u%@x!#;EK!t9%!'ib%@|!#;EE!sX%}!#;E@!tk6!#;E7!ss%!#jv%@~!#;EE!t$,!#;E:!sH1t!sHDu!sHDv!uXJw!uX;A!{g$UQA0!#;EH!2=L$!#5^&A0!#;E^!tw6!#;EG!u/%1O3p!}Z$2SA2!u;&2!#;EFA1O3SA!#9Q+20O2SA4O2SA!#qH%A5Q!|D1!#;H:!sq%6Q!sd%!-33%A!-kX4@{!#;K$A8!#;KN4O4SA9!#;K,2!s}%!~U?!sZ$:O!#;K;x!#;K&A;!#;KN4!#;KK4!#;K&A!&6[=!tp$!#;K0A;Q3>QA!$eX&@!'jc2f1!tK,A!&5q=!t%3!#:\Q!zR$3SA!&5q2A!&5qC!{4%O2!s$Si2:1zpB012:g00B4SA>!}o-!#9':2O4SA?O1SA@O2SAA!z7$!,CP$SABO2SAC!{k1@Q!sU%DO2SAE!{L$D!y`@!t0$FO2SAGO2SAHO2SAI!sz,!#9=,!t#%JO2SAK!t#$JQ2aO2SALO2SAM!sZ1[O1SAN!yS:!tB$OO2SAP!uG$O!uG&QO2SAR!so,AN!#9p9!sg$SO2SAT!sg$S!sg&UO2SAV!v00!uR%W!sM$!$`S$SAXO2SAY!u#-!#:::!t6$ZO2SA[!t^$!'U+$SA\O2SA]!tw0!#:I8!sg$^O2SA_!tP$!29\$SA`O2SAa!u`1m!sg<bO2SAc!sg$!$BX$SAdO2SAe!u`0!#:~8!sg$fO2SAg!sg$!,n$$SAhO2SAi!tP1r!sg<jO2SAk!sg$!%q>$SAlO2SAm!sg1s!sg<nO2SAo!sg$!+zH$SApO2SAq!sg1t!sg<rO2SAs!sg$!+%|$SAtO2SAu!sg1u!sg<vO2SAw!sg$!#BW$SAxO2SAy!sg1v!sg<zO2SA{!sg$z!sg&|O2SA}!wL1w!sg<~O2SB0!sg$!#?O$SB1O2SB!#<{C2!#<{/!/6kCSB3!uJ1{!ta;B4O2SB5Q2UQB!1VN$SB6O2SB7!uJ0!#=EH!sw$8!#=E$0O2SB9O2SB:!t'$9Q3!ua$;O2SB<!t'0!#=N2B8O3SB=Q2QQ2O!#O|%oO2O1SB>O2SB?O2SB@Q1:QB?QAGO2SBAO2SBB!s|'!u+/?!t#4CQ!sm%DO2SBE!tk$D!tk&FO2SBG!#<4+A!-+7%BHO1SBIQ!#=h$A6!ti/20O2O1O2Q@y!#<z&SBJO2SBK!tX$!sr+F!#=$&B!&{4&!sl'!#='B3O!wl$MO2O1!#=0/!#?U$2SB!&;O=@xO2SBO!#;q&SBP!vB&BLQ3>QB!0Y1&A^!#<w'SBQ!tp<!#L|8!tp&R!tp1B!&;D=!te%S!te,TQ!#=[U2O!we$UO3SBVQ!#=^$!u&+BUO2SBWO1SBXQ3!zO$Y!{z,!#=r8!{%$ZO2SB[!y0$Z!{z&\O2SB]O2SB^O2SB_O2SB`O2SBaO2SBbO2SBcO2SBdO2SBeO2SBfO2SBgO2SBhO2SBiO2SBjO2SBkO2SBlO2SBmO2SBnO2SBoO2SBpO2SB!~s$rO2SBsO2SBtO2QA>QAAQABQ2NQ!uE%u!{G&BXO2SBvQ2N!ui&2MQBRQA!}8&3O2SBwO1SBx!#4J&QQBwO!{R$y!s\,!xKB4!xK%zO2SB{O1SB|!st-{!st%}g00H^SB~!x`$pO2SC!#T[$;Q2XO2SC1!sZ'!%>n%1!'>]$!xl&C!s/+3!sN'!s\$4g00IFSC5g00IbSC6!t,%f1O3pB0000i2;2HapB012;SC7QC4QC5!si'!t-+pB1!sF$8Q!to%!x{$C9Q!td+!#Cw$!td$3!06F'SC:!s/';!t#&!tO%30!tO,!tI'<!tI0!sk,!tI'=!tI&2ZO2SC>!tI,2Z!v/,[!tI,?!s/'@!tI02Z!tI5A!ul1[!tI3Bf1Q27g00J`g00KF!v}'O2QC1eSCCO1SCDQC?f4Q!s3%EQC:f7!s3&FQC2p-!2DP$!2a:$!}K$!s-$lQ10f1O2SCG!2`UC!2i~7Q25g00a\SCH!sE7f3O6SCI!2]z,25!2]>Bi2<4__p!2fN$<SCJ!u3'!#8e%f0O2f1O!2f67<SCK!#\T$!#H_;?O4SCLO1SCM!w2$QCMp+01_O3!2[S$i2=7__sat3!td%=i2>!s7%29!s7$>i2?!s7&7!s7$?i2@!s7&6!s7$@!s='A!s=&!2\V$A!se'B!t/&!us%B!t5'C5cstr!tD%Ci2D!s5$!sJ%Di2E4cstr!s4$EQBuQBvQBxQByQB|QB}QC0QC3QC7QC8QC9QC;QC<QC=QC>QC@QCAQCBQ!y;$Q!y4$Q!y,?!x{\CI!2cJA3g00^MSCNg00]FSC!#4m$x!sB$XO2SCPg000SSCQQ2YO1O3SCRO!2n<%CS!y]-CS!2cuG<SCT!yU+f1!2M+%!#]o$2Uf1!||3!y\+Uf!3#p&CM!y:5!wx%!x=%!xZ%!xf/!x[/!xP/!xG%!x>%!x6%O4QA>QAIQBt!s/$EQAH!xJkQCJQ!{s$1:Q1@Q!{Y%V!#PX?!|%$WO2SCXO2QCVp+01[!ujs!zzs!#5+5!2no$m!2xW-SCY!{:[!#5/84O6SCZ!{UCQ1zg01^9SC[Q10QCPQ2IO!2vN'C\!{8/\!2l/H!{>%!ut-9f2Q1:f0!xI%f!$Vi':!#Z$%Xf!s7$!{L4!2k?$<!{O,VO2SC]QCW!xi+4!xiq!{U&MQBs!s/$KQAL!x}~!x}&!xh\!2tg@1^\SC^!xU%O2Q1zQ2I!xG+_QCZ!xJ/_!xJ[Q1:Q2`f0O1f1O2f!xG%Q2`f1O1f!xDD2b!~V&`Q2aO2Q!s-$p!%lp$!xIq!x5~!x5c!}\H!x'/a!x$/a!}Lb!}F%!3#X$!wvE!#`:%C`O2Q2aQC`!wsx!}>&RQBr!s/$PQAQ!#?9~!#?9^!x%@!}6%CR!}6&!#6W+bQ!#EK/Cb!#>lJc!#EC/AN!#EC'!s4%1!#>l8d!#zx%W!#<D;!$~U$QCep+01S!#<B~!#<B^QCTQ!#A1&ANQCe!u%}!zB&VQBq!s/$TQAU!u=mcQ!wZ'!#hM8!wZ$f!wZ&fp+01O!wZ~!wZpf!u%}!wZ&YQBp!s/$WQAX!#Ees2UQC!+Cv$QCWp+01K!w@~!w@l1;Q!#G@$g!u+{!wC&]QBo!s/$[QA\!#7;~!#7;{!#O5%g!#7;3h!#7;1h!#7;H!#78/2g!#78-2g!#788!#<<%h!~Y<!%45$QCip+01G!#LQ~!#LQf!#TM~!#TM0Q1z!x-'kO2!x$+j!w}/j!w}Rf1!#Ke%k!#K^,k!w}>gQCi!wc}!|v&aQBn!s/$_QA`!#9ov!#yE8!z<$k!#5U%kp+01C!#9o~!#9onk!u%}!wZ&eQBm!s/$cQAd!#>Kwm!wZ<!1u]$QClf~!wW~!wWpl!t~z!wT&iQBl!s/$gQAh!#>Ev!$$}8!wT$mQ2qO2QCmfz!#7C~!#7C~!#7CuCNQ!#d`$CPQCQQ2jO1!#\;,n!#7K-n!#L_Jo!#dM4q!#dM,q!#L_8p!#AL+m!wnz!zD&mQBk!s/$kQAl!~rxr!zD<q!~r&qfv!~r~!~rpq!t~z!wT&qQBj!s/$oQAp!wTxs!wT<!$2S$QCrfr!wT~!wTpr!t~z!wT&uQBi!s/$sQAt!wTxt!wT<s!wT&sfn!wT~!wTps!t~z!wT&yQBh!s/$wQAx!wTxu!wT<t!wT&tfj!wT~!wTpt!t~z!wT&}QBg!s/${QA|!wTxv!wT<u!wT&uff!wT~!wTpu!t~z!wT%B2QBf!s/$0QB1!#Dzww!wT<!&E:$QCvfb!wT~!wTboQ!#B2-v!t~z!wT&3QBefQ!s1$7QBd!s/$5QB6!|5x{!w_<!0[$$QCwfZ!|5~!|5pw!t~z!w_&<QBc!s/$:QB;!#Kor!#vQ~!#vQ2I!#a11x!3ndJ1yQ1zg00b@!#Lb%2IO3SCy!sp+z!#w6]2<!#am$1;Q3M!#w6$O2SC{!$%QBp+02=O2!s,$!$LvF!{D$|O3SC}p+027!#|[~!#|[a!v@-j!$%h~!xI'!#|V-~!$%[0!$0eg5O6!#SMS~O1O3SD0!tg&!ziKCyQCNQ!s]+SD1!3vBJ!z[%i2F4__p!s@%F!wR19Q2;!$'s$9f4!#T9$!$h9%2UQ3Mf2f3O2!$E<0!{$8!s+$F!#9O+!':P$!{/%C}!{9'!ze&fVO6!zgq!#5,%BQBb!s/$@QBA!#7Ak1!vL+!4%302@Q1gO3SD2!4$GL3O2SD3!41|:!{tCC~!{'Z!|>G!3}|'!{=AH!#6p/!#6mOQ2KO!3~E+!{#L6!wH,2;!$H++!%ci$f3!$-w'Q1;Q1G!zq%!znB6f0QCV!$YT/<O2O1SD4!$[i0C|O3SD5p+01bp+022O5!zxq!#6ax!zp9g01_?SD6!s1&hQ!$FL&D7!41@+2?O1SD8O2SD9O3!{Q-!s/$!sc$QD7Q1d!sC+1e!s=-!41A%!41EK!41&/5!s64!410$!41_72Af3!s=,O!41U_Q!41P0!3nH&E!3nD$SD:O3Q2G!4-E+!}=}!40Q+!4%q&O2SD;!tF'!#:+97O6SD<!41ta!#B'$D:!uZa!tp:8!#;vBD;Q1zQ!$EU+JO3SD=!#3mQ!434$!s],8!436L!#3q$!s+$7!s+$8!#Ca%!#;|5!s%+!$cB$Lf!+8N%!#4G$4O2f6!#4K&!s/$9f9Q1:f!&ab%f5!$Fx'Q1Gf4f5!$|q&f6O2SD>!#4k3!#4w=!s+$!43U%!#<y1C]Q1:QCVQD5O2!$ho0!#5,$?QCVQCWQD4Q!#59$mp+022p+026!$G~$;!#5Cp!#==%KQBa!s/$GQBJ!s/$EQBF!#=Fr!#KJSCx!#o=+!#ItI!t:&2<Q!#IS6f0!vy$?!vo$!#se~!#sea!{@4!#@v0D9QD2!#7uO!#7k/4Q2AO4f4Q!4L37SD@!#7x'D3!sL/!#AEg!#8BD!#8?-!45Q$!#6u%!#6y%AQ23O3SDBQ2GQ!#7/+!#8O{DA!#8:A6O6O7SDC!tQZD<!#7-CCNQ!$]d'!ua-!#K>$!#6N[!#6H<2!%2X'Gf4f1O2f!w8$DQ19Q1<!#6A&8Q2Uf!,2?'!#Ke$4f5O2SDE!#Kh6!#63H!#6,,gQ1:QD5QCXO2!s-$W!}u+1bp+01mfR!$<@$:!~%qO4QBI!$p4+A=O2SDFO!$l#'QQDFO1O2!$q50z!%9;19!%9u&3O2SDG!se0G!se1!$q>A5!%6Z$SDH!sk0H!sk$!#[ab!#3h+g01`Q!#E-22@!#E-+d!#D}%!4P>,f!4PG2D8!%[|$d!#EH'!#4S=D@f1QD3!#3`~!|R%B!#D\O!#9o,!sH:!~L/!#V%A!#A6k<!}]6DD!#@d$!#V0$!#@~%6O2f!,;v%DEQ!#@M[!#^D&C!#^5C@O4SDIO3SD!%u#?!sN%K!y$$DJQDK!#OV/=O2O1!#AL0DI!%QQ$cp+01n!#WQ$SO9!~Kq!$vQ$!#A@%PQB`f=!s1$TQB_f9!s1$VQB^f5!s1$YQB]f1!s1$[QB\!#jWv!%$-8?O4SD!-`q$QDLf=!#jW~!#jWmDL!t~zO4!s$UQ19Q!%A+$!%@6$!%?`$2dQAOO!%MG&A!,l`%!%={$!%=@$2dQA!+vO+Ab!sH&i!s7'!&Vp+A!+&K+A!/3$+Av!s1,z!s1%!%7`$B!%Ll&B!%LU%!%574B=!%]x+oO2SDMO2SD!-ey%DNQAGO!~['!%4o0BCQ!sR%!3Mx%D!3Mx'!%4>$A7!%4#,!sh%!%3f'!%FP$BMO2Q!%2_+!sH$!,2#0BRO2Q!%1B+!sH$!%0\&!sH&!,ru-BZ!%F}Ve!%]t+@tQB=!v$%3O2p+01VO6i2G3HagpB012Gi2H3H2!4\7$H!4eB$n20!%3H$1012!s/$00i2I1H!sK$Ii2J3H!#6m%J!sX=!sS'K3H!#7H%K!sS'11!sS;L3H!#7{%L!t$+!sS<M3H2!%$J$M!t$EN3H2!s3%N!t$EO3H19!s3$O!sSEP3H1!#Sq$P!sSEQ3H1!#:<$Q!sSER3H1!#:o$R!sSES3H1!x5%S!sSET3H1!x0%T!sSEU3H1!x0%U!sSEV3H1!x0%V!sSEW3H1!x0%W!sSEX3H1!s3%X!sSEY2H!x/%Y!sREZ2H!x-%Z!sRE[2H!x,%[!sRE\2H!x+%\!sRE]2H!x'%]!sRE^2H!x&%^!sRE_2H!x%%_!sRE`2H!x$%`!sREa2H!x#%a!sR=!#6_/!%2D7!4}u6J!4}u6K!4}uCLO3fM!4}u$SDPO4SDQO1SD!&1a%D!2q+:!sL%!2q+%D!2&A<Q!sz%TO2SD!1vC/!%Te/!st%!&/{%DV!%f|B!s{&W!#;3'!$ja4!sI$O!%``0D!&1q%D!1~UI!t5&!-'c%DX!%fvB!sV&Y!te,m!teG!$Ps4!so&!%<e%DZ!%fpB!s|-!%fn7!sF2t!sFBu!sFBv!uLHw!uL:!'ht%D[!%fdE!sY$!%Jk+D[!%fb[!tq7!$&FA!t~&\O3SD!-'X%D]!%fT7!#L#-!sV%^!yJ&^QD!1~y7!#KD0!sY$!&,G%D_!%f13D!2#3%D!+Q5H!~{7K!~{7L!~{DMO3fN!~{'!'+g@QDaO4SDbO!%fn:D!2$&'Dc!%fnJ!s{$!v'$!%fl@!sN$!%Pw$Dd!%Pw<D!&~]4DcQ3>QD!+Qw&DY!&LFS!tr6Dd!%Pd<D!&~9]!{'%3SDe!%g91De!%g9?!{c&O2!s$Se!58i6DPO4ei2b4Hob!#VS$bi2c4Hlen!s4$ci2d3Hd!#;9$di2e3Hmw!s3$e!#;:'!v2'!#;f3f3Hs!%hQ$f!sS?2!sS$g4Hnao!sT$gi2h4Hao!so%h!t7Ei3Hxn!s3$i!sS=i2j1a!t<$ji2k3Hob!sX$ki2l2Hu!s2$li2m3Hol!s3$mi2n3Hc!s3%ni2o4Hout!s4$oi2p3Hok!s3$pi2q4out!su%qi2r4used!s4$ri2s2d'!s2$si2t1!#K7$to").
Qed.

Lemma out_ok_deflA : forall (g : G) d' used outb, out_ok g -> comp_live g -> zlen outb <= s_aout (g_strm g) ->
  out_ok (out_put outb (in_advance used (set_z (ZDef d') g))).
Proof.
  intros g d' used outb Hout Hcl Hob _. destruct (Hout Hcl) as (Hxn & Hao0 & Hnao).
  pose proof (Nat2Z.is_nonneg (length outb)) as Hob0.
  cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_x g_size g_strm s_nout
       s_aout]. unfold zlen in *. lia.
Qed.

End DeflKit.
