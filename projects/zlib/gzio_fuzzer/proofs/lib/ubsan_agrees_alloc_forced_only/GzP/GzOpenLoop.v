(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzLib GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzOpenLoop () := KReplay.lz_vm "##]/I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz5GzLib6gzmode00!tE,4Init5Logic2eq!s@49Datatypes6option00C!tci3GzP:GzOpenLoop7pm_stepK!tNC1!tNy5pm_ok!v683and!vQ;or!v/l!wl+7pm_mode!s~m6GzDefs7GZ_NONE!t#xREAD!t#t8GZ_WRIT!u%u9GZ_APPEND!x,s9pm_directK!~;?3!sD=8positive!sK?1Z01!sD@2C56Stdlib6ZArith6BinInt1Z2le!uks8pm_level!uLG1!sKG2!tqs;pm_strategyC!#3l:4andb!vW<3leb!#5w;4bool00K!#6Y:1!uGs<pm_set!w>%!u&=su!uG>eqb!w-xet_mode!#7tC!xTt>!tL&cloexec!uS{excl!t&s?!t&&!zc+!#5Jr:Z_FILTERE!#7Pt>Z_HUFFMAN_ONLY!t-t5Z_RL!#:XuZ_FIXE!#8Ss=!x:&!#8W$!y@{nonblockK!#4B@1C!#4B67f_equalK!tkr!#E;&!#5Fs:pm!~5{7pm!~1x;pm!wk+!wK86eq_indC4!#7G%4Bool!s'$=andb_true_iff!#7h;6leb_leK!#F7;1!y3=list02I!tJ'9micromega:ZM!s1';!t>%!v&$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!v2<3nat!sEC1!u|N!wDC1I!sFA!w876VarMap1!x&9!sD,!sb75Tauto8GFormula08I!vQC7!sQ'0C!su;5eKind!u@=uni!t\?4ki!zf%!t|D6!sJF4K!uHL1!yg>5PExpr!{+F3Op2!spG!xx>!v>$1!v}<8B!u#&C!z6@CZ!sT$Checker_sou!#3^,!sX8=!sX0C!yb<4find!v#I3!v#E4!x3F5!sJF3!#;<A2!|I@1!sD@3!tNF:!{7B2!sjF!{[G2!#Vx75Fals!#Zh:4True!#KQ9!sB%!#>Q89!s{$_ind".
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition b2z (b : bool) : Z := if b then 1 else 0.

(** One byte of [parse_mode]. *)
Definition pm_step (c : Z) (p : gzmode) : option gzmode :=
  if (48 <=? c) && (c <=? 57) then Some (pm_set_level (c - 48) p)
  else if c =? 114 then Some (pm_set_mode GZ_READ p)
  else if c =? 119 then Some (pm_set_mode GZ_WRITE p)
  else if c =? 97 then Some (pm_set_mode GZ_APPEND p)
  else if c =? 43 then None
  else if c =? 101 then Some (pm_set_cloexec p)
  else if c =? 120 then Some (pm_set_excl p)
  else if c =? 102 then Some (pm_set_strategy Z_FILTERED p)
  else if c =? 104 then Some (pm_set_strategy Z_HUFFMAN_ONLY p)
  else if c =? 82 then Some (pm_set_strategy Z_RLE p)
  else if c =? 70 then Some (pm_set_strategy Z_FIXED p)
  else if c =? 71 then Some (pm_set_direct (-1) p)
  else if c =? 78 then Some (pm_set_nonblock p)
  else if c =? 84 then Some (pm_set_direct 1 p)
  else Some p.

Lemma parse_mode_cons : forall c m p,
  parse_mode (c :: m) p = match pm_step c p with None => None | Some p' => parse_mode m p' end.
Proof.
  intros c m p. cbn [parse_mode]. unfold pm_step.
  destruct ((48 <=? c) && (c <=? 57)); [reflexivity|].
  destruct (c =? 114); [reflexivity|]. destruct (c =? 119); [reflexivity|]. destruct (c =? 97); [reflexivity|].
  destruct (c =? 43); [reflexivity|]. destruct (c =? 101); [reflexivity|]. destruct (c =? 120); [reflexivity|].
  destruct (c =? 102); [reflexivity|]. destruct (c =? 104); [reflexivity|]. destruct (c =? 82); [reflexivity|].
  destruct (c =? 70); [reflexivity|]. destruct (c =? 71); [reflexivity|]. destruct (c =? 78); [reflexivity|].
  destruct (c =? 84); reflexivity.
Qed.

Lemma land255 : forall c, 0 <= c < 256 -> Z.land c 255 = c.
Proof.
  intros c Hc. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. cbn. lia.
Qed.

Lemma pm_step_digit : forall c p, 48 <= c <= 57 -> pm_step c p = Some (pm_set_level (c - 48) p).
Proof.
  intros c p Hc. unfold pm_step.
  replace ((48 <=? c) && (c <=? 57)) with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma pm_step_other : forall c p, c < 43 \/ 120 < c -> pm_step c p = Some p.
Proof.
  intros c p Hc. unfold pm_step.
  replace ((48 <=? c) && (c <=? 57)) with false
    by (symmetry; apply andb_false_iff; destruct Hc; [left; apply Z.leb_gt; lia| right; apply Z.leb_gt; lia]).
  repeat (rewrite (proj2 (Z.eqb_neq c _)) by lia). reflexivity.
Qed.

(** What a parsed mode can hold. *)
Definition pm_ok (p : gzmode) : Prop :=
  (pm_mode p = GZ_NONE \/ pm_mode p = GZ_READ \/ pm_mode p = GZ_WRITE \/ pm_mode p = GZ_APPEND)
  /\ (pm_direct p = -1 \/ pm_direct p = 0 \/ pm_direct p = 1) /\ -1 <= pm_level p <= 9 /\ 0 <= pm_strategy p <= 4.

Lemma pm_ok_mode0 : pm_ok mode0.
Proof. unfold pm_ok, mode0. cbn. unfold GZ_NONE, Z_DEFAULT_COMPRESSION, Z_DEFAULT_STRATEGY. lia. Qed.

Lemma pm_step_ok : forall c p p', pm_step c p = Some p' -> pm_ok p -> pm_ok p'.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzOpenLoop ()) [] "#0DJp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10g000NS11Q11g001gS12g002AS13Q11O1g002cf2f1O2g004AS14Q11f0O2O3g004cS15f2!sN$6?S16g006ZS17Q12Q!t+$74S18f3!sH$8LS19O3Q!sE'Q!s@+9eS1:!s@8;>S1;O3!s=3<XS1<O3O2O2O2S1=Q16Q!tD->3S1>!sQ&?MS1?g00?kS1@O1!t40!sJ'@PS1A!t4,!s=+nS1BQ!s\%O2O2!t4$6g00ALS1CQ1?!sB$g00AhS1Df3O1O2Q1CQ!s2%Q1Bg00CAS1Eg00CfS1FQ1F!su%1S1GO1S1HO1S1I!t&+CQ1Ag00DKS1J!su-J!su&Q!s[%K!um%O2S1L!s]$=Q1LO2f0!v^05O1Q!w54!s;$:!s;7!w'0!s8$!v~+!v{/Q1>f6O1!ur'!vl2!s@$!vg06!u/&!vb2Q!v],Q1Df6!vX-!sX$!v11Q1J!sI-!s2$Q!u|,!tm37!tm<7!tm47!tm3S1M!tp87!tp-7!tp9!sI,!s2$!tp+S1N!tq18!sE%!wb37!wb77!wb47!wb5MQ1NO2!xp2>f9!v#<9!v#49!wnH:!u|-:!u|9!sI,!s2$!u|+!sv8;!sv-;!sv+S1O!sy0!sL,!s2$!sy&S1P!vu3;!vu7;!vu7;!vu4;O!{Y?;!vi<;!vi4;!vi8OQ1P!t&%f0!v#5=!v#-=!vw9>!u|->!u|+g00EgS1Qg00FES1R!tH$F!s%-E!#3w'SO1S1T!s2%UO1S1Vf@O2Q1Rf@!s\$E!sY-!s\,WO1S1XO1S1YO1S1ZO1S1[!tH&FbS1\g00GBS1]Q1\f0O2S1^!v%$\Q1QQ1RQ1VfA!t4%AQ!s_%f0O3!sF$!sL1C!sL%C!sL02Q!#:#%!sQ$!s1%f1Q14!#:O$G\S1_g00I9S1`fDQ1VO2fCO2S1aO2S1b!s\-g00IVS1cfD!vA'Z!uW%dO2S1e!sy+J3S1fQ1:fC!wH%!sg+Q!sb+E!s%'XO1!s$%S1gO2!si%Q1fQ1;!sdAU!sZ%h!sZ0<!t@DF!s+'@!tD'iO1S1j!s2%k!wY$KOS1l!vP3!so0!sl%TO1S1m!sn'n!tX'g00L1S1ofC!z+%!si6!yp/W!sg'p!s,%q!sn-MPS1r!snAEQ!tQ,s!sa-NlS1tg00PLS1u!v5>!tY/S!wR'O1S1v!vx,tg00QhS1w!snA!v7%i!si,x!si1SHS1y!siD!sl%G!sj'z!s,%{!sq1T_S1|!x[A!s_&}!v2-V8S1~!#39&!tWGH!uB+20!sn-WVS21!xMDj!sa'2!u2,~!#5+&!tL'4Q1!s2$n010!s#$20000!s4>1!s4~!s4b!uD&BO2S23O3!#9P2CO!#9P5!s;$:!s;7!#9P/!s8$!#9P;!sD$!#9P7!s@$!#9P/!s8$!#=;CC!#9B,!sX$!#9B4!sI,!s2$!#B',O2i201EpB1120i212Eb!s2$1f1!#7W2BO2Q1RfB!#7W%S24g00Y6S25!#7`1!yU%_Q1`fC!#7I$B!yW-AO2S26O3g00YVS27!s^,1!s1,3!s4$1f0f0g00Z3S28Q18fDO1Q1`fE!s|$S29Q1J!s:%>fDO1g00[LS2:!s2&\gS2;!s2&^?S2<fDO1O7i221oi231gn10112200021012300i241epB0124Q1bQ23f0O6!uR$1Q1afB!u_&!uT$29fDO2fC!u@$_[S2=!um,F!um%EO!sS%!yr10!yr70!yr70!yr40!yr@0!yr<0!yr40!yrH0!yr-0!yr9!sI,!s2$!yr252p'!vo$5S2>!ye$\!sd$!yq&f1f0O2Q!yY%!s=&f!s6%S2?!s6&1!s6&@O2pB1000S2AQ16Q2@!sG&0!sG$O2!s},2f1!s}&S2B!s[%Q2B!t1,3!tA%2?!sy'g00`7!t\%f1n20!#33&12!s-%0i262b2!uA$6i272b1!s2$7!uJ&2A!|E$6!s+$7f0!|B&GO2S2CQ1RfG!|E$S2Df4!ub-Q2CQ!|N+\Q2D!u@+!vB+!sn$H!vC+!s;&fH!sv$!vX,!yM,!zB&I!zB%HO2S2EO1S2F!z422F!z022F!z+/2F!z$=Q!sx%G!z+72G!z$/2G!y|E!st&H!y]%2H!y|6!sI&I!sI&I!y|0f0!vJ0J!vJ4K!vJ/0!s%$!v},!zA0C!yP%!y}'JQ1C!sF&!sU+!yq/K!yq'KQ1Cf3f2!ye/X!yeA81m!yX$8i291n!s1$9S2L!to&2J!y`$8!s+$9S2Mf0fMQ1[f!w2$C!s2$O2Q2LQ2Mf0Q1VfO!yo%C!s2$O2g00a8S2N!#3W/O!~e+!s;3!#Fe-!#J7-FQ1Y!#BH+!#?I+O!sk=!#C+-E!s/-p!sn5O1S2PO3!sm5!yF+!#5;4O!#5;;O!#5;3!su4S2Q!z@6`fP!#9H%RO2S2S!yz$R!zE$S2TO2S2U!#5I/OO1O2S2V!#5L%O!#5L%S2WO2S2XO2S2YO2S2Z!#]4$aSS2[g00b3S2\g00b_S2]g00cKS2^!sI%d4S2_!s1&]!u3$!uX&2S2`g00e>S2a!sF%egS2bQ!s%'g00fFS2c!vj%dO1S2eO1S2fO2S2gO3S2hQ!s`$Q2dO2S2iO3g00feS2jO2S2kQ2[Q2\Q!s/,]Q!tb$Q!s^,eO2S2lO3Q!sY%m!sP'm!sbFbQ!ti$2S2n!sg&!sd+g00gQS2oQ2\O1O3S2pO3!s$,g00h1S2q!sD$g00hQS2rQ10f!ss$sg00hoS2tQ10!sE$iMS2ug00j1S2v!s;'j\S2wg00k;S2xQ2xg00k[S2yg00l;S2zQ!sQ&Q2wQ!sG$Q!sB%_S2{!sB:mCS2|!wN%mnS2}!wq$@O2S2~g00nQS30g00o8S31!sA$AO2S32O4g00o[S33O7S34Q!tI9Q!tD9Q!t?$Q2~Q30Q!s}%2OO2S35O4Q33O7!suePO2S36!su+!s^K!|h'2S37!sc&S38O7O7O7S39Q1lQ2xO1Q39O8g010;!s~,yO2S3:g010]f0f2Q1]Q1\Q25!#6g&g011Of0f2!#6i%dg012;!vq%f1O3O4S3;i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x!#=N$=!sr$!#3C%f!wp$3S3<!s9/!#5:/f!vE$3!sV,!#3\&S3=!#4V$S3>!sT,!#47$S3?!s9/!sw11!sw/!#4U,S3@!sw%!#9@$pB112=f0Q18fPO1fJO2i2>7__arith!uP$>Q2NQ2QQ2Y!wh$!}B2_!s+$`Q!}y%i!}~'3A!sP&!s/0!}D'O3O3Q!}4&Q2sQ!|x&Q2u!y29!z@b!#5D+3B!{<B34Q!yz%S3C!yx,CO8Q3:Q3;!xz%!xn%!xe%!x]9!#97-3<Q!x3%S3D!x10!sK0?Q!w_%!w]3>!w]$FO2!wR-UQ2X!s/$SQ2T!uc$!vw%!vqO!vZ?!vT&VO2S3Eg012ZS3FQ2~!vZ'!v6'!skABQ3Fg013A!wU'EO3S3G!sk&!vpHCQ1V!#AU$!#<=/1!tj&H!vM3fQ!#B=$!vH$!v6u2~Q3F!v<'[O2S3I!v1QG!sf-IO2S3J!v+Pf!tE%Q1CQ3!#FE$!uu43!uu'O4!y8$VQ2Wp-0!v'Xg013dS3K!yWV2Q!yG/S3Lg014HS3M!s[7f3O6S3N!vd-3L!v/Ci2?4__p!#6l$?S3O!u[&!#A~&f0O2S3Pf!#PK&A!#HF+!vL%!s+$?S3Qf!y~%JfP!#BF%!s2&fAO3!vi%!v^[Q!vY:3N!y}NKO2S3R!vg+S!vD/S!vDC!v<'T!v<+f1!y^&!s~$U!v<$f!un%!v<7V!v<&A!v3&!v<6O4!s$%!#P51!#F5$9!#I>6:!s;7;!#Hv3!#}#+3WQ2ZO2e!#Q@52RfOO2S3XO1S3Y!t?23Y!t;23Y!t7/3Y!#Q9=!sx%Z!#J&63Z!#I~-3Z!#Q9E!st%!}r'[!#Q96!sI%\!sI&\!#Q9/ei2@1H!w6$@i2A2H1!s2$Ai2B2H0!s2$B!s8%!x`$B!s+$@!#P/$!#P,'1012!#P6%!sR$!sj%@fDf0O6!sX&0O!s<&!s6$0!s+$!#`8&24g014lS3]O!#_w0!#fu/CQ1dO!#nG-:!#`,&!sM3!#oJ2!sM:!#o=2!sM:kO2Q!#ni8CQ!#nO+Q1ofB!#h{5CQ!#n'+Q1r!sJ;!#ml'Q1tQ1u!tZ;!#mF-Q1w!sM;!#m&-Q1y!sM;!#l^-Q1|!sM;!#lL'Q!#lG,!sR9!#l0+Q21!ub:!#kq8!sv%23!#kj~!#kj|Q26O3Q1e!uc$!#yN'cfE!zr$!#y?1cfG!s=-!#y0>!{M&GO2S3^O2S3_!vl2H!{S$S3`!{V0G!wb6H!{V5!sM:!{V=H!{V2G!xN6H!{V2!sJ:!{V3!tZ:!{V3!sM:!{V3!sM:!{V3!sM:!{V8!sR9!{V1!ub9!{V9!sv&4Q1!s2$!{]~!{]~!u6&FO2S3aO!#t;3GO!#=?5!s;$:!s;7!#=?/!s8$!#mG;!sD$!#_27!s@$!#_2/!s8$!#mGCG!#mG,!sX$!#mG4!sI,!s2$!#<6/!#t6&C3Eb!#@x$C!#t7+cfF!~O$S3bQ!#s{9!~F$F!y&-EO2S3cO3Q!#soDQ28Q1:Q1DfHO1Q1J!s,%>!s,$2:!s,%;!s,%<fHO1O7!#sG4pB0124Q3_Q3a!#sB,3^fF!t~&!ts'HO2fGO3Q!#s=%!s:$IO2S3dQ!#PS$!wT+2O!#f212O!#VI0!s7$!#du+2O!#dq2S3!#Bx1>fI!xh<I!xh4I!xh3S3f!xk8I!#Tq$g!xn&I!xn&S3hO2S3i!xt0!sR&j!xw&I!xw&S3kO2S3lO2S3mO2S3n!#IM2g015LS3o!#Hk%!#IW&!#W$U35Q30Q32!#_-^!sj&5!sjf!#_gH!sS&!#_W&!s$%!#K':Q3ef!#Dz$!yi$3fQ3m!xC$0!#f:3!s//!#[L6g015j!s_$rQ10f2O2f1Q!wL&O4S3p!#N&C!#ZM+!#R+;6HS3q!sB6!v/5g016lS3r!#NP&!#e`$!$5B%2S3s!#\K,dO!xQ'S3tg017L!t153rO5S3uO6!#\B/!#RCDD4__x!#xe$D!vx&3D!#4_+2!#4_%v!#4_%!|v&f2!}36f2!}--f2!}%1!#Ob'!#Oh0Df0fKQ1>fJO1f@f4O4!x\-iQ3l!s/$gQ3h!#S&r!#\ID!#V]-wQ!#V=0w!#RwH!#V20!#?%%0O2S3x!#V7'!s<&!#V<7!#R{%DfJ!#49%!s2&f<!#V9~!#V9E!#\E&S3y!v5/y!v5R!#V''IO2S3zO!#V'&I!v'>!#7U+J!#<w$!v02!#]-$3jQ3kQ3OQ!#Yv,JO!#Yv+JO1f;!sY'Q3TQ!#W00!t%&!sN2!#W08:!#@k2:!#@g2:!#@c/:!#@_-3n!#Vu53dO1S3{!#Vk2{!#Vk2{!#Vk/{!#Vk>!sx$|!#Vk7|!#Vk/|!#VkF!st$}!{#%3}!#Vk7!sI$~!sI&~!#Vk0fH!#UhAC!#40%3bQ!#Uc@G!#U<4!#At%!sM3!#Ld2!sM:!#Ld<G!#Ld1F!#I\5G!#Ld1!sJ:!#Ld2!tZ:!#Ld2!sM:!#Ld2!sM:!#Ld2!sM:!#Ld7!sR9!#Ld0!ub9!#Ld8!sv%3a!#L]~!#L]nQ3cO3Q3`!uU$!#U-,I!z=$!#U-3K!s=-!#U-C;fKO2S40O2S4!z23L!zv$S4!zy1K!wT6L!zy?L!zy2K!wq6L!zy2!sJ:!zy3!tZ:!zy3!sM:!zy3!sM:!zy3!sM:!zy8!sR9!zy1!ub9!zy9!sv&4Q1!s2$!{$~!{$q!u$%JO2S4!$If5KO!#TQ5!s;$:!s;7!#TQ/!s8$!#TQ;!sD$!#Ng7!s@$!#Ng/!s8$!#TQCK!#TQ,!sX$!#TQ4!sI,!s2$!#TQ7E3Eb1!s3$E!#TQ-J!#_1$44!#TQ=;fJ!xt-IO2S45!#TQL;Q1DfLO1Q1J!s,%>!s,$2:!s,%;!s,%<fL!#TQ?41Q4!$Hm-40fJO!#TQ-;fLO2fK!#TQ/;fMO2S46!#TQ3P!#TQ2P!#TQ2P!#TQ/P!#TQ347!xh3M!xh<M!xh4M!xh3S48!xk8MO1O2S49!xn&M!xn&S4:O2S4;!xt0!sR&<!xw&M!xw&S4=O2S4>O2S4?O2S4@!#Ge3!#TLg6!#TLe6!#TLe6!#TLN6!#TLN47!#TL-48Q4?!x>$0!$;i3!$1D4!$;f'fO1S4AO2S4B!$1W/4C!sc&!s/+!su+4CQ!$;t-!w},!#TsdQ!#TnIQ!#Ti'!#TY/g!#TY+4DQ!#T>/!t>N3tg0180!tC7O5S4EO6S4F!#U?/S4G!#UDD!#U<>g!$JS1cf3!#vf$!#HN$!}s&f3!#UN63!#UN-3!#UN?!#UT4OQ1>fNO1fDf4f8O5!yf-;Q4!s/%9Q4:!#PB&!#RJ4!xdF!#RJ9wQ!$+^94O6S4HO7S4I!x-C!wO/wO8S4J!wMI!#Rh00Q16Q3xf2O2S4K!wK&3v!wD$S4L!#5[,f!#YC=!#V31N!#5s%fO!s4&f@!w$,!vnv4HQ3yO7S4M!vSOyO8S4N!vS[f2Q3zO2S4OQ!vE$f2!#V<0!v@?!#9L+NO1!vE:!#VL$4<Q4=!z@wLQ!y}%P!vPOLO8S4Q!y}]P!y}%R!vP%Q1A!yjLJ!yj%K!vK%!s4$f?!yj~!yj%SO7S4S!v@OSO8S4T!yj_UO2S4U!yj,K!v@JA!v5&!v@:!#\08;!#HJ2;!#HF2;!#HB/;!#H>-4@!#\0546O1S4V!s~24V!s~24V!s~/4V!#\0=!sx%W!#CX64W!#CT-4W!#\0E!st%X!#Hs$4X!#\06!sI%Y!sI&Y!#\01L!#\0AE!#6B%44!#\0AK!#[a4!#IS%!sM3!#Sf<K!#Sf1J!#P^5K!#Sf1!sJ:!#Sf2!tZ:!#Sf2!sM:!#Sf2!sM:!#Sf2!sM:!#Sf7!sR9!#Sf0!ub9!#Sf8!sv%4!$1w~!$1waQ45O3Q4!uG%!#[S,M!y`$!#[S3O!s=-!#[SC<fOO2S4ZO2S4[!vP2P!zA$S4\!zD:P!zD2O!w<6P!zD2!sJ:!zD3O!xS6P!zD5!sM:!zD3!sM:!zD3!sM:!zD8!sR9!zD1!ub9!zD9!sv&4Q1!s2$!zK~!zKc!tr%NO2S4]O3Q16Q3WQ16Q!$fg7D!u{'C!s2&!#6w&2XO!#Xk/F3Eb!s3%F!#Xk-N!#bn%^!#Xk=<fN!v[-MO2S4_!#XkL<Q1D!$LW$!$L^%>!s,$2:!s,%;!s,%<fP!#Xk@[Q4]!#Xk-ZfNO!#Xk-<fPO2fO!#Xk/<fQO2S4`!#Xk2!y&&!$]h$4a!s?5!$l{1!s<'!$lG,!sh'!#;^&S4b!w6%S4c!#Y,2QO!#Y,:QO!#Y,2QO!#Y,3d!xe8Q!#XY$e!xh&Q!xh&S4fO2S4g!#Y,/!sR&h!#Cx%!sR$KO2S4iO2S4jO2S4kO2S4l!#Y,x7!#Y,/S4m!sm_!#Y0`7!#Y0N7!#Y0/S4n!#Y3Bc!#Y3/dQ4kQ!#Gc%!#Y&B4AO1S4oO2S4p!#Y&0q!#Xp&!s//!$c[7!#Xz~!#XzHh!#Xz,rQ3uO6S4s!tAW4DQ!#Xb$t!sd+!#X]$!#X_^h!${'&4u!s>,3!#Xw$!#TD$v!s>,4!#Xz+S4w!#Xh+4!#X}64!#X}-4!#X}E!#Y'4SQ1>fRO1fHf4f8f<O6!y`-gQ4j!s/$eQ4f!#NQ^!#XKE!wvD!wZ/J!wZM!#NS24KQ4uQ4vQ4w!#XZ-4!vPI!#Xf1R!#5T%fS!s4&!#\j$f<O7!ve%!vS`M!vSqN!vS^O!vS/f4!#Xh6!#XtNRO1!vS>!#Xx%hQ4i!v^`P!v^qQ!v^^R!z31A!z-XJ!z-%K!vY%!s4$fC!z-nS!vNqT!vN^U!z-3K!vNVA!vC&!vN>!#Y<8<!#Y<2<!#Y<2<!#Y</<!#Y</l!#Y<6`O1S4x!#Y<2x!#Y<2x!#Y</x!#Y<>!sx$y!#Y<7y!#Y</y!#Y<F!st$!$;=$Q4z!#Y<7!sI${!sI&{!#Y<1P!#Y<AF!#;%%4^!#Y<AO!#Xm>O!#QO1N!#NG5O!#QO1!sJ:!#QO2!#K1%!sM3!#QO2!sM:!#QO2!sM:!#QO2!sM:!#QO7!sR9!#QO0!ub9!#QO8!sv%4]!#QH~!#QHRQ4_O3Q4!%Er$!#X_,Q!y'$!#X_3S!s=-!#X_:!y^8T!y^$S4|!ya,S!vY6T!ya2!sJ:!ya3S!wp6T!ya5!sM:!ya3!sM:!ya3!sM:!ya8!sR9!ya1!ub9!ya9!sv&4Q1!s2$!yh~!yhU!td%RO2S4}O!$3t3SO!$3t5!s;$:!s;7!$3t/!s8$!$3t;!sD$!#T'7!s@$!#T'/!s8$!#7JB!wX'C!s2&!$3t6!sI,!s2$!#7J/S4~!#Z2&G3Eb3!s3$G!#Z2-R!#aM$50!#Z24!|T'!vk$QO2S51!#X@%!sH33!s--p-0f0g018TS52g0191!#Y^/!s#$pB0124g019MQ4}f0O6Q!sR%iQ4~f0O2!#9A3G!u$&50!#9AAS!#8|1R!{96S!~A2!sJ:!~A3R!|P6S!~A5!sM:!~A3!sM:!~A3!sM:!~A8!sR9!~A1!ub9!~A9!sv%4}!~:~!~:FQ!z5$4|!u'$!#8n,U!xX$!#8n3W!s=-!#jO@ofWO1O2S53!v-2X!y6$S54!y9,W!vU6X!y95W!wH6X!y95!sM:!y93!sM:!y93!sM:!y98!sR9!y91!ub9!y99!sv&4Q1!s2$!y@~!y@G!tV%VO2S5!%Z74fWO!#8F5!s;$:!s;7!#8F/!s8$!#8F;!sD$!#8F7!s@$!#8F/!s8$!#8FCW!#8F,!sX$!#8F4!sI,!s2$!$E<7H3Eb4!s3$H!#8C-V!#AA$56!#kO:ofV!t+%!vo$UO2S57!#kLL8fX!u<%!s,$J!s,%>!s,$25Q2;!s0%<fX!#kL?53Q55!%g$-!}f$fV!u#&!s7$X!zA$!#kM'ofYO1!#kG38!s<$!$E80!s;&!%Y?3!s;$!%Xb/YO!%XbCY!xm<Y!xm4!su4S5!$EA8Y!#4J$!$EA&Y!xs&S5:O2S5!$EA0!sR&!$EA&Y!x|&S5=O2S5>O2S5?O2S5@!tS$!#gIE!s%%4oO1S5AO1S5BO1S5CO2S5DO3S5E!sQ&5BO2S5F!#gg&5G!t%&!s/+!t2+!sY,AO2S5H!sY+I!t\E5CO1S5JO2O3S5KQ!%X\+5L!t>'!s/+I!s83!tP,K!#ia,5M!tx3!s`,!siA!%Y@&S5N!sN'!s/5I!s/XG!s/=L!s\@!#ki&S5O!%Zd-!s$M!#lFN9Q!#lF~1n!#lF+5P!#lF$5Q!tA~0Q1k!tA+!#lx$5R!t>W4r!sd&S!#^oM!sH;F!tPW!$:c63r!v#BEQ3FQ3s!#tT>!vT0FQ!%O<'!vN+T!t|+39!#a7$O8O8S5U!#pSR>!#:B+2!#:B%V!#pV$5W!sA,3!#[u$3]O3S5X!s>,4!#q-$!s>%Y!s>,5!#q-,5Z!s>,6!#q-,5[!s>'!%|_&7O2Q1Rf7!%|_%!sM&\!#8-'f7!#}j$5]!s9/!%\T07!%\T-7!#}X,5^!#=?'!#cf:!#cx=f0f[Q18fZO1fT!#cc$f@fDfHO9!#ci$Q2NQ58Q5!$Ro1!#6a35FO3S5_Q!#76,`!sS35_Q!#xv$!sE$a!#3}&a!sN4E!#6^-b!sN'b!sW3!s/,`!sJI!#yw-!#4i`!#z1C!#3pD!~zE!~^~!~^-!}&/C!}&/c!}&SDQ5WQ5XQ5YQ5ZQ5[Q!{J2!#@g-5]Q!zx%!zv_>!zv$P!zv<;Q5!s/%9Q5:!#yx~!x^~!x^~Q3w!x^/d!#p~[K!xg7!#{d+7!xTCS5e!xW;!#qI/DfZ!#F;%f[!s4&fL!xl0!u&%!#|#~!xZ~!xZ~!$WF$!xZ,f!xZ\O!xZ8f7!#}kB!xU$g!xUH!#L%+ZO1!xZD!#~-$5<Q5=!#~-~!xe~!xe~Q3L!xe/h!xe\R!~A:A!~<Gi!xeHJ!~<%K!x`%!s4$fK!~<tS!xU~!xU~!xUCS!xU/j!xU\U!~<<K!xUEk!xUHA!xJ&!xUD!%if:YO!#_d5!s;$:!s;7;!#Yz3!#_d+5!$\b6!#[C$O1S5l!t625l!t225l!t-/5l!$&P=!s|,m!#[%65m!#Z}-5m!$&TE!sx,n!#`M$5n!$&X6!sM,o!sM&o!$&\1X!$&\AH!td$\Q56!#pAAW!#ou1V!#f~5W!#ib4VO2!sM7!#ib2!sM:!#ib2!sM:!#ib2!sM:!#ib7!sR9!#ib0!ub9!#ib8!sv%55!#i[~!#i[6Q57O3Q54!tu$!#og,Y!w~$!#og3[!s=-!#og@rf[!#ao$p!ux2\!x\$S5q!x_0[!vn6\!x_5!sM:!x_3!sM:!x_3!sM:!x_8!sR9!x_1[!x_6\!x_:!sv&4Q1!s2$!xf~!xf9!tH%ZO2S5rO!#o53[O!#6O5!s;$:!s;7!#6O/!s8$!#o5;!sD$!#iF7!s@$!#iF/!s8$!#o5C[!#o5,!sX$!#o54!sI,!s2$!#o57I3Eb5!s3$I!#o5-Z!#wV%s!#o5:r!#:X$!vo&YO2S5t!#o5N\!u<%!s,$J!s,%>!s,$2:!s,%5Q2<f\!#o5@pQ5r!#o5-!}4$fZO!#o5'rf\!z3$!#o5'rf]O!#o56]O!#o55!sQ$O!s;7!#o5/]O!#o5C]!xm<]!xm4!su4S5u!xp8]!#3p$v!xs&]!xs&S5wO2S5x!xy0!sR&y!x|&]!x|&S5zO2S5{O2S5|O2S5!%\d$!#]t35KQ5D!#\w'~!#\8&!s/a!t+/!#^M+6!#pZE5JO1S61O2O3S62!#n|,63!sc&!s/,0!s83!s~+62!#_D,64!u0N!s{,!t+A!#o?'65!sN'!s/50!s/W!wJk!udH3!tU[!#bE@!s$m!#pz~!#pzQq!#pz+66!#pz$67!tAW5P!#lx$68!sd+5UO8S69O!#lp_q!$^E&6:!s>,3!$7I$3]O3S6;!s>,4!#m,,6<!s>,5!#m,,6=!s>,6!#m,,6!tF-7!#m,,6!&cL%!#m,+8O2Q1Rf8!#m,/6@!#5~'f8!#m,$6A!s9/!#m,08!#m,-8!#m,,6BO!#m,T!#Nu1f0f_Q18f^O1fX!#N`-fL!#Nb&Q2NQ5uQ5|!#6?/!#yv>!#}f6!%A$$jO2S6!%@r&!s/+!#|N+M!sA3!sJ,!t>F!seS!#{GL!#mNo!|DE!|$/cO8S6D!|$SDQ6:Q6;Q6<Q6=Q6>Q6?Q!z62!#=K-6AQ!yd%!ybe>!yb$T!yb>xQ5{!s/$vQ5w!#ky~!vg1dO8S6E!#iu[!~8%5V!}z&FQ!#iGK^!#@M%f_!s4&fP!v:7!#iG~!v$1fO8S6G!#gC[6FQ!#fdS^O1!uwD!#fd%yQ5z!#fd~!v&1hO8S6H!#d`[6FQ!#d%K^!#Eq%f_!s4&fO!xvtS!urOjO8S6I!#a}[6FQ!#aFN!xq+!ur>!#aF:]O!#Qu5!s;$:!s;7;!#L33!#aF,}!#aF6rf]O1O1S6J!t626J!t226J!t-/6J!#aF>!s|+K!#M:66K!#M6-6K!#aFF!sx+L!#R^$6L!#aF7!sM+M!sM&M!#aF1\!#aFAI!#5F&s!#aFA[!#`z4ZO!#YP4[!#[A4!sM:!#[A2!sM:!#[A2!sM:!#[A7!sR9!#[A0Z!#[A5[!#[A9!sv%5r!#[:~!#[:$Q5tO3Q5q!tg$!#`l,]!wL$!#`l3_!s=-!#`l@!x#$_O2S6NO2S6O!up2`!x,$S6P!x00_!vf6`!x05!sM:!x03!sM:!x08!sR9!x01_!x06`!x0:!sv&4Q1!s2$!x7~!x7'!t:%^O2S6QO!#`=3_O!#5F5!s;$:!s;7!#5F/!s8$!#`=;!sD$!#ZN7!s@$!#ZN/!s8$!#`=C_!#`=,!sX$!#`=4!sI,!s2$!#`=7J3Eb!'/y$J!#`=-^!#h+$6R!#`=:!zx$^!x--]O2S6S!#`@N`!u?%!s,$uQ1>!s0$2:!s,%;!s,%<f`!#`@?6OQ6Q!#`@,6Nf^O!#`<'!ts$`O2f_!#`?+!s:$aO2S6T!#`E5aO!#`E5aO!#`E5!s;$!#`E/aO!#`ECa!xu<a!xu4!su4S6U!xx8aO1O2S6!'%b$!s5$!#`E$6WO2S6X!y%-!st&2S6Y!s9$!s6%!#`G$6ZO2S6[O2S6\O!tR%!#^wE61O1S6]!#^w$^!#^=-_!#Or&!s/s!#^O+^!#`7-!$@b362Q!$Ql+6a!sE7!$AH'6!$@+&!s/+!sN0!#c0'6c!sN'!s/>b!s/Xa!s/=!uyA!''}1!tV?!sx+`!#_1p!#^m~!#^mQs!#^m,d!#^m%e!tAW66!#^m%f!sd+69O8S6g!#^m`s!#^m'h!s>,3!#_,$!#RB$i!s>,4!#_,-j!s>,5!#_,-k!s>,6!#_,-l!s>,7!#_,-m!s>,8!#_,-n!s>'!#_,&9O2Q1Rf9!#_,0o!#4f'f9!#_,%p!s9/!#_,09!#_,-9!#_,-qO!#_,Z!#Lb1f0fcQ18fbO1f\!#XO0fPO!w_%>Q2NQ6UQ6\!#50/!#kk'!s/G!#n{/!#3`+r!sN'!#iC3!sW0!#3r+s!t04!si=!sS0!}iG!#^qp!|HD!|+/DO8S6t!#^qUhQ6iQ6jQ6kQ6lQ6mQ6nQ!y}2!#^t/pQ!yS%!yQk>!yQ$X!yQ@XQ6[!s/$VQ6W!#^|~!w<SEO8S6u!$9M[K!wE=!$JE+9!w2g!#WA/Dfb!#@5%fc!s4&!#cC2fPO<!wG%!#`1~!w5SGO8S6v!$Hr]!w5=f9!$HxE!w0T!#DV+bO1!w5H!#aG$6YQ6Z!w75!%Yv2!%WW?2Q3F!%WW+!vO;Q6Y!%WN+!t>`7!t>$R!t>DZ!t>'!#^7:aO!#Oo5!s;$:!s;7;!#I}3!#Oo/!#I-$!#HX/u!#NW%u!#[g0!tV2Q6TO1S6w!#^[2w!#^[2w!#^[/w!#^[=!sx%x!#^W7x!#^W/x!#^WE!st%y!uC%6y!#^S6!sI%!%Dp%6z!#^O1`!#^OAJ!t\$\Q6R!#^OA_!#^$4!#QT%!sM3!#Xv2!sM:!#Xv2!sM:!#Xv7!sR9!#Xv0^!#Xv5_!#Xv9!sv%6Q!#XovQ6SO3Q6P!tY$!#]r,a!vo$!#]r3c!s=-!#]rCwfcO2S6{O2S6|!ub2d!wP$S6}!wS0c!vX6d!wS5!sM:!wS8!sR9!wS1c!wS6d!wS:!sv&4Q1!s2$!wZx!t+%bO2S6~O!#]=3cO!#4L5!s;$:!s;7!#4L/!s8$!#]=;!sD$!#WF7!s@$!#WF/!s8$!#]=Cc!#]=,!sX$!#]=4!sI,!s2$!#]=7K3Eb7!s3$K!#]=-b!#dO$70!#]==wfb!wx-aO2S71!#]=Nd!u?%!s,$wQ1>!s0$2:!s,%;!s,%<fd!#]=@|Q6~!#]=-{fbO!#]=-wfdO2fc!#]=/wfeO2S72!#]=5eO!#]=5eO!#]=5!s;$!#]=/eO!#]=Ce!xu<e!xu4!su4S73!xx8eO1O2S74!x{&e!x{&S75O2S76Q!#]=/!+<C'77O2S78Q1CQ7!$X:$S79O2S7:O2S7;O!tU%!#N036^!#ZT,7<!sE&!s/b!#^F>]O1S7=O2S7>O3S7?!#^I,7@!sf37?!#]P,7A!tZOA!s/4!t+8!#[[1!uxk!tqQ!sSA!#\o~!#\o~!#\oAv!#\o+7B!#\o$7!%u=W6d!#\o$7D!#KD+gO8S7E!#\o`v!#\o&7F!s>,3!#]/$3]O3S7G!s>,4!#]/,7H!s>,5!#]/,7I!s>,6!#]/,7J!s>,7!#]/,7K!s>,8!#]/,7L!s>,9!#]/,7M!s>'!#]/&:O2Q1Rf:!#]//7!#5y+f:!#]/$7O!s9/!#]/0:!#]/-:!#]/,7PO!#]/`!#NL1f0fgQ18ffO1f`!#N22fT!#N4&Q2NQ73Q7;!#5#/!#g=>!#gF<!s\Q!sSA!#\c~!#\c7!|<E!{x/tO8S7Q!#\cT7FQ7GQ7HQ7IQ7JQ7KQ7LQ7MQ!y\2!#;K-7OQ!y2%!y0q>!y0$\!y0B6Q7:!s/$4Q75!#\n~!wGSuO8S7R!#\n]!wP?!#\q+:!w=m!#\w1f!#?o%fg!s4&!#a@4fTO=!wR%!#\y~!w@SvO8S7S!#\y]!w@@f:!#\|`!w;?!#DC+fO1!w@J!#]+$78Q79!#]+g1Q10Q!#E4$T!#[wB78!#]7h7T!#]7H79!#]7BeO!#Oi5!s;$:!s;7;!#Iw3!#Oi/!#I$$!#HR/w!#NQ%w!#]7@72O1S7U!tZ27U!tV27U!tR/7U!#]7=!sx%V!#KF67V!#KB-7V!#]7E!st%W!uC%7W!#]76!sI%!&U?%7X!#]71d!#]7A!#@Z&7!%hCBc!#\h4!#QN%!sM3!#X;2!sM:!#X;7!sR9!#X;0b!#X;5c!#X;9!sv%6~!#X4hQ71O3Q6}!tK$!#\Z,e!v:$!#\Z3g!s=-!#\ZCyfgO2S7YO2S7Z!uT2h!vs$S7[!vv0g!vJ6h!vv:!sR9!vv1g!vv6h!vv:!sv&4Q1!s2$!v}j!sv%fO2S7\O!#[}3g!#3:6g!#3:6g!#3:3gO!#[}>!sD$!#V-7!s@$!#V-/!s8$!#[}Cg!#[},!sX$!#[}4!sI,!s2$!#[}7L3Eb!+<O$L!#[}-f!#bZ$7]!#[}=yff!wj-eO2S7^!#[}Nh!u?%!s,$yQ1>!s0$2:!s,%;!s,%<fh!#[}?7ZQ7\!#[},7YffO!#[}-yfhO2fg!#[}/yfiO2S7_!#[}5iO!#[}5iO!#[}5!s;$!#[}/iO!#[}Ci!xu<i!xu4!su4S7`!xx8i!#[}$a!x{&i!x{&S7bO2S7cQ!#[}/!+ck'7dO2S7eQ1CQ7d!#[}%!{~$gO2S7hO!tU%!#[}37?!$'`,7i!sE&!s/+!#[G=7=O1S7!s]$kO3S7l!#[G-!'#K37l!#[G-n!t6'!s/+m!tH3!sA+!#[+/g!si+o!sN'!s/>m!s/3!t]0!#[x2i!s/=o!t~4i!#ZmT!#ZQ~!#ZQQx!#ZQ,p!#ZQ%q!tAW7B!#ZQ%r!sd+7EO8S7s!#ZQ`x!#ZQ't!s>,3!#Zi$!#XJ$!&Oh,4!#Zi-!&Oh,5!#Zi-w!s>,6!#Zi-x!s>,7!#Zi-y!s>,8!#Zi-z!s>,9!#Zi-{!s>,:!#Zi-|!s>'!#Zi&;O2Q1Rf;!#Zi0}!#3D'f;!#Zi%~!s9/!#Zi0;!#Zi-;!#Zi,80O!#Zif!#L91f0fkQ18fjO1fd!#Kw4fX!#Ky&Q2NQ7`Q7h!#3s86^!$7|,81!|Z'@!s/3!$Eq'!s8+!sS+!sA9!}A;!#ZEp!|0D!{l/QO8S82!#ZEUtQ7uQ7vQ7wQ7xQ7yQ7zQ7{Q7|Q!y;2!#ZH/~Q!xi%!xgw>!xg$`!xgDcQ7g!s/$aQ7b!#ZP~!wRSRO8S83!#ZP^!w[A!#ZS+;!wHs!#ZY1j!#>K%fk!s4&!#_,6fXO>!w]%!#Z[~!wKSSO8S84!#Z[^!wKBf;!#Z^f!wF?!#C&+jO1!wKL!#Zf%eQ7f!#ZfmdO2S85!#YNCe!#Zfh85!#ZfIf!#ZfBiO!#NR5!s;$:!s;7;!#H`3!#Zf0`!s+$!#G;-!$6Z%1y!#ZfA_O1S86!tZ286!tV286!tR/86!#Zf>!sx$7!#J/687!#J'-87!#ZfF!st$8!uC%88!#Zf7!sI$9!sI&9!#Zf1h!#ZfA!#t&&7]!#ZfAg!#Z?4!#P7%!sM3!#VG7!sR9!#VG0f!#VG5g!#VG9!sv%7\!#V@ZQ7^O3Q7!''P$!#Z1,i!u]$!#Z13k!s=-!#Z1C|fkO2S8:O2S8;!uF2l!v>$S8<!vA5k!vA6l!vA2k!vA6l!vA:!sv&4Q1!s2$!vH\!sh%jO2S8=O!#YT3k!~$7k!~$7k!~$4kO!#YT>!sD$!#S]7!s@$!#S]/!s8$!#YTCk!#YT,!sX$!#YT4!sI,!s2$!#YT7M3Eb9!s3$M!#YT-j!#_T$8>!#YT=|fj!w\-iO2S8?!#YTNl!u?%!s,$|Q1>!s0$2:!s,%;!s,%<fl!#YT?8;Q8=!#YT,8:fjO!#YT-|flO2fk!#YT/|fmO2S8@!#YT5mO!#YT5mO!#YT5!s;$!#YT/mO!#YTCm!xu<m!xu4!su4S8A!xx8mO1O2S8B!x{&m!x{&S8CO2S8D!y%-KO2S8E!s4$K!s4&FO2S8GO2S8HO!tH%0!#VX6!#WL'8!&9F&8!&=#E7jO1S8!&=#$8!&=#-8!&;y38!&<d-8M!t33!s/6L!sJFI!t57!#Xt1!t;,M!sxN!tM0!#Y-~!#Y-~0!~D$!#Y-&8N!#Y-$8O!#Y-Wp!#Y-$8!%7j+7sO8S8Q!#Y-`{!#Y-&8R!s>,3!#YF$3]O3S8S!s>,4!#YF,8T!s>,5!#YF,8U!s>,6!#YF,8V!s>,7!#YF,8!&9H,8!#YF,8!&9H,9!#YF,8!&9H,:!#YF,8!&9H,;!#YF,8!&9H3<O2Q1Rf<!#YF/8!&0|,<!#YF$8!&9H,<!#YF1<!#YF-<!#YF-!&9HV!#JyIf0foQ18fnO1fh!#J_6f\!#Ja&Q2NQ8AQ8H!#3z/!$>v+m!s84!sAS!#Y8~!#Y8'!|:E!{v-82O8S8_!#Y8T8RQ8SQ8TQ8UQ8VQ8WQ8XQ8YQ8ZQ8[Q!y02!#9U-8]Q8^!x\~oQ1>!x\$d!x\FDQ8G!s/$BQ8C!#YC~!w]S3O8S8`!#YC]!wfE!#YF+<!wSy!#YL1n!#>C%fo!s4&!#^'8f\O?!wh%!#YN~!wVS4O8S8a!#YN]!wVFf<!#YQl!wQ?!#C,+nO1!wVN!#YY$8EQ8F!#YYg!#X6C8E!$kGiR!t>JF!#YNBmO!#NL5!s;$:!s;7;!#HZ3!#NL/!#Gc$!#G5/|!#M4%|!#YN@8@O1S8b!#YN2b!#YN2b!#YN/b!#YN=!sx%c!#YN7c!#YN/c!#YNE!st%d!uC%8d!#YN6!sI%e!sI&e!#YN1l!#YNA!$N:&8>!#YNAk!#Y#9!#P6%!sR2!#Ud0j!#Ud5k!#Ud9!sv%8=!#U]LQ8?O3Q8<!t/$!#Xq,m!u$$!#Xq3o!s=-!#Xq@!u[,oO2S8fO2S8g!u=2p!ua$S8h!ud,o!ud6p!ud:oO!#Sl+o!#XJN!sZ&nO2S8iO!#X<3o!|n7o!|n7o!|n4oO!#X<>!sD$!#RE7!s@$!#RE/!s8$!#X<Co!#X<,!sX$!#X<4!sI,!s2$!#X<7N4Eb1!#7S$N!#X=-n!#]`%j!#X=:!xU,n!wT-mO2S8k!#XBNp!uE%!s,$J!s,%!u[&2:!s5$2;!s,%<fp!#XG@gQ8i!#XG-ffnO!#XG'!t},pO2fo!#XL+!s?,qO2S8l!#XQ5qO!#XQ5qO!#XQ5!s;$!#XQ/qO!#XQA!x@'!y36!sA'!y4-!s9'!#XT0m!y88q!#XT$n!y;&q!y;&S8!}N$p!yA0!sR&q!yD&q!yD&S8rO2S8sO2S8tO2S8u!tT$!#X_38!%7b-8v!#U_&v!sN67k!sN+w!sE3!#X~48JO1S8xO2S8yO3S8z!#Y%-{!t6'!s/+w!s83!tH,z!#YD-|!tp3!s`,!siA!%~i'8}!sN'!s/5w!s/Xv!s/={!s\@!#YbR!s$1!#Yp~!#YpQ}!#Yp,~!#Yp$90!tAW8N!#Yp$91!#Gi+QO8S92!#Yp`}!#Yp&93!s>,3!#Z0$3]O3S94!s>,4!#Z0,95!s>,5!#Z0,9!,Z,'cf6!#Z0,97!s>,7!#Z0,98!s>,8!#Z0,99!s>,9!#Z0,9!%~{,:!#Z0,9!%~{,;!#Z0,9!%~{,<!#Z0,9!%~{'!#Z0&=O2Q1Rf=!#Z0/9!,J$,=!#610f=!#Z,1=!#Z,-=!#5z2!#KLm!#KR1f0fsQ18frO1fl!#K88f`!#K:&Q2NQ8mQ8t!#IxD!'hvVB!{c$!,IpB!sjG!+ED+!sSF!+Cl-!#KT<m!'i]-8pQ8s!s/$nQ8o!#WQ~yQ!~RE!~6/`O8S9?!#WQ]93Q94Q95Q96Q97Q98Q99Q9:Q9;Q9<Q9=Q9>!#<G,f=!z[~!#WZ2r!#=I%fs!s4&!#\D:f`O@!ws%!#W\~!waSaO8S9@!#W\]!waIf=!#W_r!w\?!#B>+rO1!waP!#Wg%qQ8r!wl`P!wlp!#\lD!sH:!$7^,!sH;D!sHC!%Iz-HO!&``+9A!yL\R!~/LA!~&~!~&3J!~&%K!yG%!s4$fc!~&~!&%sE!y<~!y<~I!y</B!y<\U!#3bMK!y<~!y<1A!y1&!y<P!#ac:qO!#Ws5!s;$:!s;7;!#Ql3!#Ws+8u!#a;6lO1S9C!t229C!t-29C!t&/9C!#a;>!sx$D!#Rj69D!#Re-9D!#a;F!st$E!#XP$9E!#a;7!sI$F!sI&F!#a;1p!#a;AN!#G:%8j!#a;Ao!#`g1n!#^%5o!#^%9!#YS$8i!#]z>Q8kO3Q8h!sy$!#`Y,q!tF$!#`Y3s!s=-!#`Y?21fsO1O2S9G!t|2t!t|$S9H!u#5sO!#[T+s!#`&@!sL&rO2S9IO!#_t3s!{#7s!{#7s!{#4sO!#_t>!sD$!#_t7!s@$!#_t/!s8$!#_tCs!#_t,!sX$!#_t4!sI,!s2$!#_t7O4Eb1!+n[$O!#_t-r!#d^$9J!#_t921!#3=$!vp&qO2S9K!#_lNt!u=%!s,$J!s,%>!s,$2:!s,%;!s,%5!#_g=9GQ9I!#_g,!yU%fr!u#&!s7$t!y8$!#_c&21fuO!&`66uO!#_X5!sQ$O!s;7!#_X/uO!$9'Cu!xn<u!xn4!su4S9L!xq8u!|9%M!xt&u!xt&S9NO2S9!-TX0!sR&P!x}&u!x}&S9QO2S9RO2S9SO2S9T!tS$0!#\x6!$96'9U!sE&!s/+!#_6>xO1S9VO2O3S9W!#_3,9X!t36!#`:+9Y!t33!s/,!s`49W!#_R,9Z!sW4Y!siI!#_R'9[!sN'!s/5U!s/=Y!s/=!s\>X!sn=U!#_R~!#_R~!#_R420!#_R+9\!#_R%]!tAW8~!#_R%^!sd+92O8S9_!#_R_20!#_R'`!s>,3!#_j$!#\[$a!s>,4!#_j-b!s>,5!#_j-c!s>,6!#_j-d!s>,7!#_j-e!s>,8!#_j-f!s>,9!#_j-g!s>,:!#_j-!&#x,;!#_j-!&#x,<!#_j-!&#x,=!#_j-!&#x'!#_j&>O2Q1Rf>!#_j0l!#5#'f>!$:t$9m!s9/!#_m0>!#_m->!$:t,9nO!#_px!#G#1f0fwQ18fvO1fp!#Fj:fd!#Fl&Q2NQ9LQ9S!#5p/!$F|77>!#3G'o!sN3!#lp+|!sA3!sS?!sJ8!~rA!$;co!}YE!}=-!#O<D!$<$$S9p!}aSDQ9`Q9aQ9bQ9cQ9dQ9eQ9fQ9gQ9hQ9iQ9jQ9kQ!zI2!#<_-9mQ!yw%!yu~!yu->!yu$l!yuJOQ9R!s/$MQ9N!#cr~!x?R9?O8S9q!#cr^!w|J!#cu+>!wi~!wi&!#Ra/Dfv!#Ao%fw!s4&!$Fw:!w~$A!w~%!#c}~!wlS@O8S9r!#c}^!wlKf>!#d$x!wg?!#Fo+vO1!wlR!#d0$9PQ9Q!#d0~!wwSAO8S9s!#bP^!|eMA!|`~!|`9J!|`%K!wr%!s4$fg!|`~!#b[H!wgPBO8S9t!#`{^!|`OK!wg~!wg7A!w\&!wgR!#a-:uO!#Y,5!s;$:!s;7;!#SB3!#Y,+9T!#a-5!#Tc$O1S9u!#a22u!#a22u!#a2/u!#a2=!s|,v!#a67v!#a6/v!#a6E!sx,!%S|%9w!#a:6!sM,x!sM&x!#a>1t!#a>AO!td$\Q9J!#a>As!#`r9r!w3%I!#^\19KO3Q9H!sk$!#`d,u!sl$!#`d3w!s=-!$B?C!tG&wO2S9yO2S9z!#\$%!s8${!#`57vO2S9|O!#`53w!z-7w!z-7w!z-4wO!#`5>!sD$!#ZE7!s@$!#ZE/!s8$!#`5Cw!#`5,!sX$!#`54!sI,!s2$!#`57P4Eb1!s4%P!#`5-v!#dE%}!$A'=!wA&vO!#dU+uO2S9~!#`=Nx!uE%!s,$J!s,%!s~%Q2:!s5$2;!s,%<fx!$A'?9zQ9|!#`B,9yfv!u0&!t}0xO2fwO!$A'-!s?&yO2S:0!#`Q5yO!#`Q5yO!#`Q5!s;$!#`Q/y!x;3O2S:!-rn1!uf&!y604aQ!+v_$S:!xn9yO1O2S:!-fm$!s5$!#`2$:4O2S:5!xw0!sR&!s8%!s5$!#`2$:7O2S:8O2S:9O2S::!t]$!#`239WQ8y!#Q7&:;!sE&!s/b!#`h=9VO!'@x$:<!#`e,:=!tf6!#Rw+:>!sE3:<!#`J,:?!tO'=!t|O>!s\4!s/+?!t>7!#`w':@!si4!s/5;!s/~!s/3=!tLR!#aU`!s$?!#aq~!#aqQ2!#aq+:A!#aq$:B!tAW9\!#aq$:!#XF+9_O8S:D!#aq`!~_$E!#at$:!&&m/20!#^e&:!&&m0!#b4':!&&m0!#b4':!&&m0!#b4':!&&m0!#b4':!&&m0!#b4':!&&m0!#b4':!&&m'cf:!#b4,:N!s>,;!#b4,:O!s>,<!#b4,:P!s>,=!#b4,:Q!s>,>!#b4,:!$xR'!#b4&?!#b4$?!#b4/:S!#6y'f?!#b4$:T!s9/!#b40?!#b4-?!#b4,:UO!#b4uS:V!#H8:f0f{Q18fzO1ft!#G{<fhOAS:W!#H$$Q2NQ:2Q:9!$C<x7!$C<G4mQ!,+y$!$B@;:2!$B@-:5Q:8!s/$3Q:4!#]L~yQ!~ME!~1/qO8S:X!#]L]:FQ:GQ:HQ:IQ:JQ:KQ:LQ:MQ:NQ:OQ:PQ:QQ:RQ:S!#>+,f?!y{uY!y{;!#]X1z!#?=%f{!s4&!#bX>fhOBS:Z!x7%!#]]~!w}SrO8S:[!#]]]!w}Of?!#]`uS:\!wxH!#DN+zO1!w}P]!w}%!#]n$:6Q:7!#]n~!x0SsO8S:^!#]n]!}/QA!}&w_!x0HJ!}&%K!x'%!s4$fk!x'C`!}&fS!wxqtO8S:!$}>\U!}&T!#^&sS:b!wxHA!wm&!wxPc!|}'!#^88yO!#W05!s;$:!s;7;!#Q%3!#W0'S:dQ::!#^;5:0O1S:e!t52:e!t12:e!t,/:e!#^7=!sx%f!#X76:f!#X3-:f!#^3E!st%g!#Wh$:g!#^/6!sI%h!sI&h!#^'1x!#^'A!#E5&9}!#^'39|Q!#WlIfx!#W7<{!#W7/fw!#W6+fx!#W%+fy!#Vq%!#Um2>!x8%!#[|7!#W9+!s80!$7C/:iQ!#U,$j!|c&!#OC%?!s/~!s/~!s/D=!s/~!s/<!tL+@!s/4!tg5!sA>!sw>!sAt!tUY!u3}!s/~!#Wn~!s$w!#Xj~!s=$:A!#WO%k!sd+!#WJ\:E!#SY%lQ!#Qm<Q!#QB/iQ:9!#4=/!$AK+!s/~!s/~!s/~!s/G!{Eq!$7Ho!yy-!#D^Ep!$]`$!$6yP:l!#DRK!#[9,!#<@-:TQ!#Zg$!#Ddj!s+8!#Zb1>fz!$=y@fh!#{a&!#X^~!#X^7!~v-!#X7_lQ!#VcBQ!#V%~!#V%,!uH-!#UZ_lQ!#T3BQ!#SL~!#SL8!uS-!#R}_lQ!#QVBQ!#Pt~!#Pt,!uH-!#PM_lQ!#N~BQ!#ND6:dQ:jO2S:meQ:m!#JdEi2Q1bn0112Q01020101!/Q+$!sQ$P!s+$Q!sW-O!sR<O!sR4N!sR<N!sR4M!sR<M!sR4L!sR<L!sR4K!sR<K!sR4J!sR<J!sR4I!sR<I!sR4H!sR<H!sR4G!sR<G!sR4F!sR<F!sR4E!sR<E!sR4C!sR<C!sR41!sR4?!sR&!z'%Qi2R2Hs!sR$Ri2S2Hl!s2$S!/>9>012@i2T2Hd!s2$T!sREU2H!/gs$U!sR+1!sR3Q!0BX$ei2V2Hp!sT$V!u@-5i2W1!s=%Wi2X1c!s1$Xo").
Qed.

Lemma parse_mode_ok : forall m p p', parse_mode m p = Some p' -> pm_ok p -> pm_ok p'.
Proof.
  induction m as [|c m IH]; intros p p' E Hp.
  - cbn in E. injection E as <-. exact Hp.
  - rewrite parse_mode_cons in E. destruct (pm_step c p) as [p''|] eqn:Ep; [|discriminate E].
    exact (IH p'' p' E (pm_step_ok c p p'' Ep Hp)).
Qed.

(** The state block during the loop: the fields the loop writes as 4-byte cells, the rest as gz_open
    left it (size 0, want 8192; 1.4: err 0 at 120 and msg NULL at 128, level / strategy at 96 / 100). *)
Definition go_cells (p : gzmode) (j0 j1 j2 j3 j4 j4b j5 : list byte) : list cell :=
  [CB 24 j0; C4 (wz (pm_mode p)); CB 12 j1; C4 (wz 0); C4 (wz 8192); CB 16 j2; C4 (wz (pm_direct p));
   CB 28 j3; C4 (wz (pm_level p)); C4 (wz (pm_strategy p)); CB 16 j4; C4 (wz 0); CB 4 j4b; C8 (wz 0); CB 112 j5].

(** 1.4: open()'s 'e' / 'N' flags, OR-ed into s4 (O_CLOEXEC 0x80000, O_NONBLOCK 0x800). *)
Definition pm_flags (p : gzmode) : Z :=
  Z.lor (if pm_cloexec p then 524288 else 0) (if pm_nonblock p then 2048 else 0).

(** The machine during the loop (1.4): a0 the state, a1 / a3 / a4 the direct word, the mode and 'x', s4 the 'e' /
    'N' flags; t0 = 3, t1 = O_CLOEXEC, t2 = 2, a2 = 1, a5 = 9, a6 = 77, a7 = 4, s2 = GZ_WRITE, s5 = O_NONBLOCK,
    t3 the jump table, t4 = GZ_READ; s1 the next mode byte.  [s4] / [s5] stay in the binder list, unused. *)
Definition go_ms (pc : Z) (p : gzmode) (ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 : word) (A : Z)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp (wz 3) (wz 524288) (wz 2) s0 s1 (wz A) (wz (pm_direct p)) (wz 1) (wz (pm_mode p))
          (wz (b2z (pm_excl p))) (wz 9) (wz 77) (wz 4) (wz 31153) s3 (wz (pm_flags p)) (wz 2048) s6 s7 s8 s9 s10
          s11 (wz 67604) (wz 7247) t5 t6)
     F (wz pc) fc None m (seg_rom psegs).

Definition go_char_post (c : Z) (p : gzmode) (ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (A : Z)
    (j0 j1 j2 j3 j4 j4b j5 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => match pm_step c p with
  | Some p' => exists t5 t6 m', ms' = go_ms 0x1723c p' ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 A F fc m'
                 /\ rw_cells psegs m' A (go_cells p' j0 j1 j2 j3 j4 j4b j5)
                 /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
  | None => exists t5 t6, ms' = go_ms 0x173c4 p ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 A F fc m
  end.

Ltac go_run :=
  repeat lazymatch goal with
         | |- evt _ _ (MS _ _ (Z_to_bv 64 94780) _ _ _ _) => fail
         | |- evt _ _ (MS _ _ (Z_to_bv 64 95172) _ _ _ _) => fail
         | _ => zstep
         end.

(** One byte at the loop head 0x170fc. *)
Lemma go_char : forall c p ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 A j0 j1 j2 j3 j4 j4b j5 F fc m,
  0 < c < 256 -> 0 <= A -> A + 248 < 2 ^ 64 ->
  rw_cells psegs m A (go_cells p j0 j1 j2 j3 j4 j4b j5) -> mem_inv psegs m ->
  evt psegs (go_char_post c p ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 A j0 j1 j2 j3 j4 j4b j5 F fc m)
    (go_ms 0x17248 p ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz c) t6 A F fc m).
Proof.
  intros c p ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 A j0 j1 j2 j3 j4 j4b j5 F fc m Hc HA0 HA1 Hcells Hmi.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold go_cells in Hcells.
  (* 1.4: the 'e' / 'N' flags are bits of s4; with them concrete, every arm's s4 is a literal *)
  destruct (pm_cloexec p) eqn:Ec1, (pm_nonblock p) eqn:Ec2;
  unfold go_ms, pm_flags; rewrite ?Ec1, ?Ec2;
  (zstep; zstep; brf K;
   [ (* a digit: the level *)
     assert (Hd : 48 <= c <= 57) by lia;
     zstep; zstep; zstep;
     apply evt_done; unfold go_char_post; cbv beta; rewrite (pm_step_digit c p Hd);
     do 3 eexists; split;
     [ unfold go_ms, pm_flags; cbn [pm_set_level pm_cloexec pm_nonblock]; rewrite ?Ec1, ?Ec2; reflexivity |];
     lazymatch goal with H : rw_cells _ _ A _ |- _ => rewrite (land255 c ltac:(lia)) in H end;
     split; [eassumption|]; split; [eassumption|]; split; eassumption
   | zstep; zstep; brf K2;
     [ (* below '+' or above 'x': ignored *)
       apply evt_done; unfold go_char_post; cbv beta; rewrite (pm_step_other c p ltac:(lia));
       do 3 eexists; split; [ unfold go_ms, pm_flags; rewrite ?Ec1, ?Ec2; reflexivity |];
       split; [eassumption|]; split; [eassumption|]; split; eassumption
     | (* '+'..'x' through the jump table: one case per byte *)
       assert (Ec : c = 43 + Z.of_nat (Z.to_nat (c - 43))) by lia;
       assert (Hk : (Z.to_nat (c - 43) < 78)%nat) by lia;
       remember (Z.to_nat (c - 43)) as k eqn:Ek; clear Ek;
       do 78 (destruct k as [|k];
              [ vm_compute in Ec; subst c;
                first [ exfalso; lia
                      | go_run; apply evt_done; unfold go_char_post; cbv beta;
                        lazymatch goal with
                        | |- context [pm_step ?c0 ?p0] =>
                            let v := eval cbn -[pm_set_level pm_set_mode pm_set_cloexec pm_set_excl pm_set_strategy
                                               pm_set_direct pm_set_nonblock] in (pm_step c0 p0) in
                            change (pm_step c0 p0) with v
                        end;
                        cbv iota;
                        unfold go_ms, pm_flags;
                        cbn [pm_set_level pm_set_mode pm_set_cloexec pm_set_excl pm_set_strategy pm_set_direct
                             pm_set_nonblock pm_cloexec pm_nonblock pm_mode pm_direct pm_excl];
                        rewrite ?Ec1, ?Ec2;
                        first [ do 2 eexists; reflexivity
                              | do 3 eexists; split; [reflexivity|];
                                split; [eassumption|]; split; [eassumption|]; split; eassumption ] ]
              | ]);
       exfalso; lia ] ]).
Qed.

(** Where the loop leaves: 0x17148 with the parsed mode, or the free at 0x172d0 after a '+'. *)
Definition go_loop_post (o : option gzmode) (ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (A : Z)
    (j0 j1 j2 j3 j4 j4b j5 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => match o with
  | Some p' => exists s1 t5 t6 m', ms' = go_ms 0x172dc p' ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 A F fc m'
                 /\ rw_cells psegs m' A (go_cells p' j0 j1 j2 j3 j4 j4b j5)
                 /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
  | None => exists p'' s1 t5 t6 m', ms' = go_ms 0x173c4 p'' ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 A F fc m'
                 /\ munch [(A, A + 136)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
  end.

Lemma u8_lit : forall c, 0 <= c < 256 -> bv_unsigned (Z_to_bv 8 c) = c.
Proof. intros c Hc. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. Qed.

Lemma munch_agree1 : forall (m m' : mem) A S n, munch [(A, A + 136)] m m' -> (S + n <= A \/ A + 136 <= S) ->
  agree_on m m' S n.
Proof. intros m m' A S n MU Hd x Hx. apply MU. cbn [outside]. split; [lia| exact I]. Qed.


(** The rest of the mode string survives the loop's stores: it lies outside the head, or in rodata. *)
Lemma str_transport : forall (m m1 : mem) A S1 l, munch [(A, A + 136)] m m1 -> mem_inv psegs m1 ->
  bytes_at psegs m S1 l -> ((S1 + Z.of_nat (length l) <= A \/ A + 136 <= S1) \/ ro_bytes psegs S1 l) ->
  bytes_at psegs m1 S1 l.
Proof.
  intros m m1 A S1 l MU Hmi Hb [Hd|Hro].
  - apply (bytes_at_agree psegs m m1 S1 _ Hb). apply (munch_agree1 m m1 A); [exact MU| exact Hd].
  - destruct Hb as (H0 & Hl & _). apply ro_bytes_at; assumption.
Qed.

(** The loop from its head 0x170fc with the byte [c] in t5 and the rest of the mode string at [S1]. *)
Lemma go_loop : forall rest c p ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 A j0 j1 j2 j3 j4 j4b j5 F fc m S1,
  0 < c < 256 -> Forall (fun x => 0 < x < 256) rest -> 0 <= A -> A + 248 < 2 ^ 64 ->
  bytes_at psegs m S1 (gz_bytes (rest ++ [0])) ->
  (S1 + zlen rest + 1 <= A \/ A + 136 <= S1) \/ ro_bytes psegs S1 (gz_bytes (rest ++ [0])) ->
  rw_cells psegs m A (go_cells p j0 j1 j2 j3 j4 j4b j5) -> mem_inv psegs m ->
  evt psegs (go_loop_post (parse_mode (c :: rest) p) ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 A
               j0 j1 j2 j3 j4 j4b j5 F fc m)
    (go_ms 0x17248 p ra sp gp tp s0 (wz S1) s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz c) t6 A F fc m).
Proof.
  induction rest as [|c' rest IH];
    intros c p ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 A j0 j1 j2 j3 j4 j4b j5 F fc m S1
           Hc Hr HA0 HA1 Hb Hd Hcells Hmi;
    (eapply evt_cut; [apply go_char; eassumption|]);
    intros ms1 Hp; unfold go_char_post in Hp; rewrite parse_mode_cons;
    destruct (pm_step c p) as [p'|] eqn:Ep.
  - (* the last byte, then the NUL *)
    destruct Hp as (t5 & t6' & m1 & -> & Hc1 & MU1 & WM1 & MI1). cbn [parse_mode].
    pose proof (str_transport m m1 A S1 _ MU1 MI1 Hb) as Hb1.
    assert (Hb1' : bytes_at psegs m1 S1 (gz_bytes ([] ++ [0]))).
    { apply Hb1. destruct Hd as [Hd|Hd]; [left| right; exact Hd].
      unfold gz_bytes. rewrite length_map. cbn [length app] in *. unfold zlen in Hd. cbn [length] in Hd. lia. }
    clear Hb Hb1. cbn [gz_bytes app map] in Hb1'.
    pose proof (u8ro_read psegs m1 S1 _ 0 _ (wz S1) Hb1' eq_refl ltac:(lia)
                  ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RD.
    unfold go_ms. zstep. zstep. zstep.
    apply evt_done. unfold go_loop_post. do 4 eexists. split; [reflexivity|].
    split; [exact Hc1|]. split; [exact MU1|]. split; [exact WM1| exact MI1].
  - destruct Hp as (t5 & t6' & ->). apply evt_done. unfold go_loop_post.
    exists p, (wz S1), t5, t6', m. split; [reflexivity|].
    split; [apply munch_refl|]. split; [apply wmono_refl| exact Hmi].
  - (* the next byte *)
    destruct Hp as (t5 & t6' & m1 & -> & Hc1 & MU1 & WM1 & MI1).
    apply Forall_cons_iff in Hr. destruct Hr as [Hc' Hr].
    pose proof (str_transport m m1 A S1 _ MU1 MI1 Hb) as Hb1.
    assert (Hb1' : bytes_at psegs m1 S1 (gz_bytes ((c' :: rest) ++ [0]))).
    { apply Hb1. destruct Hd as [Hd|Hd]; [left| right; exact Hd].
      unfold gz_bytes. rewrite length_map, length_app. unfold zlen in Hd. cbn [length] in *. lia. }
    clear Hb Hb1. cbn [gz_bytes app map] in Hb1'.
    pose proof (u8ro_read psegs m1 S1 _ 0 _ (wz S1) Hb1' eq_refl ltac:(lia)
                  ltac:(unfold wa; rewrite Z.add_0_r; reflexivity)) as RD.
    unfold go_ms. zstep. zstep. zstep.
    rewrite (u8_lit c' ltac:(lia)). brf K3.
    { exfalso. lia. }
    apply (proj1 (bytes_at_app psegs m1 S1 [Z_to_bv 8 c'] _)) in Hb1'. destruct Hb1' as [_ Hb2].
    cbn [length Z.of_nat Pos.of_succ_nat] in Hb2.
    assert (Hd2 : (S1 + 1 + zlen rest + 1 <= A \/ A + 136 <= S1 + 1)
                  \/ ro_bytes psegs (S1 + 1) (gz_bytes (rest ++ [0]))).
    { destruct Hd as [Hd|Hd]; [left; unfold zlen in *; cbn [length] in Hd; lia| right].
      cbn [gz_bytes app map ro_bytes] in Hd. exact (proj2 Hd). }
    eapply evt_mono.
    { apply (IH c' p' ra sp gp tp s0 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6' A j0 j1 j2 j3 j4 j4b j5 F fc m1 (S1 + 1));
        [lia| exact Hr| exact HA0| exact HA1| exact Hb2| exact Hd2| exact Hc1| exact MI1]. }
    intros ms2 Hp2. unfold go_loop_post in *. destruct (parse_mode (c' :: rest) p') as [p''|].
    + destruct Hp2 as (s1' & t5' & t6'' & m2 & -> & Hc2 & MU2 & WM2 & MI2).
      exists s1', t5', t6'', m2. split; [reflexivity|]. split; [exact Hc2|].
      split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption| exact MI2].
    + destruct Hp2 as (p3 & s1' & t5' & t6'' & m2 & -> & MU2 & WM2 & MI2).
      exists p3, s1', t5', t6'', m2. split; [reflexivity|].
      split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption| exact MI2].
  - destruct Hp as (t5 & t6' & ->). apply evt_done. unfold go_loop_post.
    exists p, (wz S1), t5, t6', m. split; [reflexivity|].
    split; [apply munch_refl|]. split; [apply wmono_refl| exact Hmi].
Qed.
