(* SPDX-License-Identifier: MIT *)
(** * GzU.UPReadKit — U4: the helpers of GzR/PRead that gzgetc's and gzgets' walks use and that PRead states at the
    plain image

    [pr_u8arr_split] (with [pr_wr_at_split]), [pr_bytes_sub], [pr_u8arr_app] (with [pr_wr_at_app]) and [pr_rel_hd],
    with PRead's text, at [usegs].  PRead's other
    helpers ([pr_upd_ok], [pr_upd_fields], [pr_rd_same], ...) do not name the image and are used as they are;
    gz_read's walk itself is redone separately. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzHead14.   (* 1.4: pad0_14, the 184-byte head *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UPReadKit () := KReplay.lz_vm "##ZBI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Arr5u8arr!s{kGzU6UImage5usegs!uC25Logic3and!u>qMem8bytes_at!s~r5wr_atC56Stdlib6ZArith6BinInt1Z6of_natC!xc<length!sf<2le!zW>Z01!uEn4Step8rw_cellsK!y~A2I!tGm5Cells4cell00K!s~y5!wi=to!wi15Lists7ListDef6firstn!v,B1!t,<3add!t&;5skipnC!{k78eq_ind_r!yQ<3appC4!tD&!s~%4List<!u#%_!t&$I4ELinuxProcessSemantics?!s<2<Mem!}N$Type7Segment!};t<!};'_!u2$!um66!um%!#5;;3nat00!sa23Nat3min!v+7=!|o%_!v3%!sH+9micromega;ZifyClasses;rew_iff_rev!#4I72eq00!xY+5!xX$8PeanoNa!tU,!xy<!sCAax!tmB5mkrel!yE9!u+%flK!u,;1!t'E!yg/!sK96!sK$2!u;34Znat5Nat2Z7inj_!wR/!so,8ZifyInst@!#5k$_!}/%_eq!sv>9is_nonneg!vX<8max_spec!wy9or!wy-!#6^4!#7b<8min!s~&!uB4:ZM!v>,!s]$!|+$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!|F@!sEB1!u2N1!taK4!sO67EnvRing3Pol01!#:~?3!se66VarMap1t!sDB2!sD@1I!sD?!x675Tauto8GFormula08I!uzC7!sQ'0C!su;5eK!#5F>4uni!t\?4kind!wT8!t|36!sJF5!sJF3!sJF4K!v8L1!y6>5PExpr!|6F3Op2!y_/!vc81!#HmF1!t:I3!t:<!#I<&2!uNE1!y'<8B!v=&!sH6!}H-CZ!sT$Checker_sou!y`?bool!#LU-!sF81!t@A=!t@0!sR6!|P&4find!#JSm9UPReadKit>pr_wr_at_spli!#7c<3sub!#;R73and01!#<377iff_sym!#:}Biff!sf,7!#;a%9MorphismsNReflexive_partial_app_m!sF&!sa?:respectfu!#=},7Program6Basics4flip!sD=impl!t1?@r!tl,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#TcqA!#O'&_of_!#To$!{V13Nat3sub!#FI?!sF/!{p5;inj_sub_max!#5BD4!#Kp7!#Hj%skipn".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Lemma pr_wr_at_split : forall (m : mem) a n k, wr_at usegs m a n -> 0 <= k <= n ->
  wr_at usegs m a k /\ wr_at usegs m (a + k) (n - k).
Proof.
  intros m a n k (H0 & H1 & H) Hk. split.
  - split; [lia|]. split; [lia|]. intros i Hi. apply H. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. replace (a + k + i) with (a + (k + i)) by lia. apply H. lia.
Qed.

(** The first [k] bytes of an array as a cell for memcpy, and the rest. *)
Lemma pr_u8arr_split : forall (m : mem) a (l : list byte) k, u8arr usegs m a l -> 0 <= k <= Z.of_nat (length l) ->
  rw_cells usegs m a [CB (Z.to_nat k) (firstn (Z.to_nat k) l)] /\ u8arr usegs m (a + k) (skipn (Z.to_nat k) l).
Proof.
  ltac2:(KReplay.run1z (kr_t_UPReadKit ()) [] "#$Kop%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s$'g002;Q10Q11Q!s>%S16O1pB1!t'$7g002]S18g003;S19Q16O1S1:Q!s9%[S1;g0050S1<f3f2f1O4g006HS1=g006cS1>Q1<f4f3f2!sA$8;S1?!s9&g009PS1@g00:0S1AQ16f2O2O1S1BO4Q!si$:PS1Cg00:lS1Df2O2S1EQ1Cf2Q1@Q!sY%3!sY%FO2O2!s[%;JS1GQ1<f6f5g00<cS1Hg00=CS1Ig00>[S1Jg00@3S1Kf3!u|$@SS1LQ16Q!s8%f4O3O2g00A2S1MQ1IO1O3O4Q1;!s}$g00ARS1Nf5f!sM&oS1O!se24O2!vf%f0Q!u}%6f5f4O4Q!ux%7f6!u;,5O2O1!uk$Q1CQ1Df5O2Q1Cf5!sI,6!sI$2!t>$BMS1PQ1:f7Q1:!t+&:f9f0O4i201lpB0120f!sQ$kS1Q!ti$!uV'6O1f7O3Q!u$+!s7&O3S1Rg00CH!s>26!t0&9f8Q1RO4Q19g00CiS1SO1Q17Q18!tU$:!u5$>!x]%Q!tD$f1f0!vX%!s@$5!xy'!s3&Q1Nf3Q1BO!yQ$!vO'S1T!sp/f!v7$!s3$Q1N!xi/1!v1%f0O4O2!t-+!tH&2f!wz$S1U!s|%Q1U!s|&!wN$f!td$!s3$Q1Nf4Q1FO2f2!tT,g00Dh!tP'f0O5f1n20010!s#$12!s-%0i213bs2!w8$1i223bs1!s3$2i231a!s1$3i241m!s1$4i254segs!s4$5Q19Q!vd5TpB1121!s+$2!s+$3!s+$4!s+$5f0Q1<f;f:!xB,8O1f9O3S1V!xE,!s:+Wf1O6!ur%!s_+V!ut$!s5$Q1Nf:!vs+Q1V!vt%Q1W!vu%!s^'!sQ$!t?'9O1f:O3S1X!so+<Q1Nf;!so-X!so'O!s[1!x}&!}Y$=f<Q1HQ1IQ1JQ1Kf:O1!t3,:O1f;O3O2Q!};5=Q1Nf<f:!t-/!sV'4O2!}'+>f=!sw,;O1f<!sk%!sC$?Q1Nf>!u%-!sO'<O1f=O3!u73!s='4g00FDS1Yg00F`S1Z!sf3=O1f>!u0%Z!t:&AQ1Nf@Q1@f0!s{1>O1f?O3O4i261n!y-$6f0g00G?S1[!st&!{X&>O2O2S1\g00GVS1]!t=2!}`'@Q1Nf?!uN$\!t;1!sP'4g00H8S1^g00HcS1_Q18!v$$g00I=S1`!th&!tF&?O2S1aO2S1bO1S1cO3S1dQ!s\&g00I]S1eg00J:S1fQ1Df>O2S1g!tP$aO1S1hO2S1iO3g00JWS1j!{T$8!sh%O1Q18f0i271x!uu$7!s>-!#9a$K<!t;&!#3V$1i281y!sR$8!sX%S1kf>!tY$KZS1l!tf$O2S1mQ1cQ1ig00L4S1n!wU$8!s%'@!s%$8f0!tD'!s1-ZQ!sl$!wv+!t5'oQ1b!sw&YS1p!sO$Z!s}1`!t$'@Q!v3$M?S1q!vn+gQ1n!sM$!sY+K!tG0@!s:$!vc$0!tE,rg00MbS1sf>f>Q1mO<Q1aQ1h!tt'hO2OBO<O<g00NOS1t!w>$!#9C$!sD$g00O4S1uQ1Df?!s5%VS1v!#;x$P0S1w!s@&!w/%!tP&!xf$x!z]$!~h%Cf?Q1D!sL,xQ1D!|6$2!sX&@O2!wy%PLS1yf0!#7T+B!#=?$zO2Q!tF$Q1wf0Q!s6%!ss%e!s6&S1{!xU$!tA&Q1zf0!sL,{Q1z!tA'ef1!t/,C!}e'8p-0p-0!wY-8Q1Hg00PnS1|g00QZS1}g00RFS1~!t}%RoS20!s1%SXS21Q!s%4g00T7S22O1O1S23O1S24O1S25O1S26O1S27O1O2S28Q!s{$Q!sv$Q27O2S29!s:15O2S2:!s:13O2S2;!s4'2O2S2<O3O3S2=O3S2>!|K$TVS2!wk$HQ1|Q1}Q!u6'UBS2@!s1&k!s-%VLQ13!ta%AQ29O3S2B!tA16O2S2C!s:14O2S2DQ!tJ'EO3Q!t@6Q!t;$Q2AQ2CO3S2F!sk11Q!vF$2!sm$S2G!sk;!v5+!tS+:!sY&HO3S2I!s^42I!s7$S2J!sr4F!th4:O3S2K!sw&L!tR;!v2+CQ2LO3S2M!tD5>!s7&MQ1|O1O3!s$1Q19!s>$g00VjS2N!st$N!wK%WHS2OQ18f4O2f2g00WfQ18O1O4f1Q!s@%3O2O4S2Pg00XDS2Q!sF$g00XbS2Rg00YFS2S!s;'Z1S2Tg00ZPS2UQ2Ug00[0S2Vg00[PS2WQ!sQ&Q2TQ!sG$Q!sB$\4S2X!sB;XS2Y!sB7f6O6S2Zg00]<S2[!se:]`S2\!uc%^KS2]Q18Q12!z9+^g00^nS2_Q!sA&!yw$`O4g00_US2aO7O7Q!tk9Q!tC9Q!t>$!sv%g00`5!t;+bg00`ZS2cQ2`O4Q2aO7S2d!smB^Q2_Q2b!sV+eO7O7g00aAS2fQ2UO1Q2R!sg9!w58!uC<!w'97O6S2g!trB`Q!v_,3O2S2h!t}&!vZ[hQ2cg00ac!sy$DO2S2i!sy&!tYH!sS'S2j!tS%!vHB!sy@iQ2c!wH/k!suDX!t4\!vW'S2l!vAF!td,!uZ/!s]C_Q2^!t5+mO8!s$%g00bF!s`,VO2S2ng00bhf0f2Q1lg00cZS2og00d:S2p!#;:$!s6%Zf0f2O2Q2pO3dg00eF!x#%!#LT%2qi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#Kr$<i2=4__x!#?U$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%AS2r!#<h6vQ1=f4!#CG'3!#?3,2f3!#=o&f1f2!#=m&!sX$6!s>&4!uY$!sX'1!#?e,f4Q1DO3S2s!s]%CQ1Df4O2S2t!#SP+!sa$Cf3f5!sK%!sz&5O3!#ON$!s+812<!s+$=!s+$>!s+$?!s+$@!s+$AS2uf0Q!#Ak$!t^$wf3!#?p+EO2O1S2vO2f3Q2vf1fDf2f4f5f>O:i2B7__arith!wQ$Bi2C2z1!s2$Ci2D2H!s2%Di2E2z0!s2$Ei2F2H!s2%Fi2G4cstr!s4$GO4Q1dQ1P!w1$@Q!#I0$?!#I0'@O2O2!#Gp%>Q1<fCQ1NfB!#B/$!#J4&@O1fA!#KI$H1z!x;$Hf1f?f0!#Jq'BQ1NfA!#DO$!s]'?O1f@!#Jk%eefCfB!uy,A!uy%wf@f;f:!#Q6%?!tO$fBf@!#XU'!t]&@O2g00gIS2xQ2w!u+$!#Q3&!sM$DfCfA!s[+DQ1N!s7$2Q2xQ1z!t<$!#Pd,EfD!#Pd/B!#Pd-BO1fC!#Pd9EQ1NfDfB!u\/!sV'!#Pd%!tO$FfEfC!t]+GQ1NfF!xv$2xQ2vfDO!#^,$gfS2y!tb&HfG!tb0E!tb/EO1fFO3S2z!te8HQ1NfGfEO2S2{!th,!s\+|O4!xp$ZQ!#P?$E!xm+FO2S2}O2S2~!sE$_Q1Zf0Q1KfFO1O!~@%6Q1^!s@%Q2~!se&O3!#Hc'!#IO%EO2S30Q1@Q2}O1S31O2S32Q30O3Q1j!#L=&_Q1ZO!#Hb$!#O%&ZQ1Zg00hA!sx'@f1!sI$f0!t6+Z!#O?$g00h^!s1$2!tj&!#OE%Q2~Q32Q!#N-EQ!#N%$EO1Q30!#N%DrQ1sfEfE!#M^$!}o$<S33Q2}Q31!#Ms%!ua%4OB!t#-33O<Q1t!v&&5!#N#%!sP%6Q!#M}$FO2S37!#L['!s9&Q!#Mv-!sI$8fF!#57,F!#Mv-38!#Mv'S39!s[&GO2S3:!sk$!#Mw/I!}%$3;O!#Mw/!s6%!#Mw+3;O2S3<!#Mw/3;!#Mw,3<Q3;!#Mw7J!t/%=O!#Mz+!#M}4Q1|Q!#Hl5K!s/'D!s/';Q2G!#Gf%!#Hf7!sX-!sO%!sM/!t0/2L!#J2$3>!s:&3>!#Hx6!#Ht&Q2PQ!#H3%!#C^iZQ2m!#BfZ`Q2c!#>l+!#?AG!#FX&!#BVG!u@QgQ2e!u@>!#F?88O6!#H0Gi!u-O!tP:kQ2d!sd/!#B;%Q2nQ2q!#A1$!#@}$!#@t$!#@l$!#@d$!#@\$!#@T$!#@L$!#@D$i2I4__p!#3v$I!{=:!#@R/0!#?x/3f1!|J'f0!#@l$O!#@R22!#A+'f!#]s%f2!#@J$3?!#nw%Q2tQ1Cf4!#@6/3f4!#@69!#@0C!s+$If0Q1CfK!#3Z%wQ1DfKO2S3@!#@@1L!~9%AO2Q3AfKf3f1f2f4fEO!vh%B!#@,$!#@#$!#?y$!#?s$!#?k+AQ16Q2zO2S3BQ!#by'!#:B%O!v$%ZQ3B!#9X0!#di3FO1fGO3S3CO2S3D!#:I'g00iAS3E!wU$9Q1IO1p-0i2J2cs!ub$JS3F!#9l&g00j<S3G!sP-!sA$!s4%O1S3Hg00jc!x\+g00kAS3IO4S3JO4S3K!#=M%JO2Q3E!#kf%3F!#n`%3L!su$7O1S3MQ3G!sC%!tL'Q3KO4S3N!si%O1!sg$!#lW+3L!sl'O!tc'S!tc%P!sq$7Q3LQ3MQ3NO4S3QQ1Gg00k_S3R!sl+3O!si'SQ!u\&!s=%Q3PQ3QO4S3Tg00lLS3UQ3SQ!s4$mBS3V!sR0QQ3V!t>'N!s2$!u=$3KQ!sO&!vY&3Jg00n9!s1$Ig00njO3O4!s$&3Q1!xn$<g00o[S3W!ub,<O2O8fJQ3WQ17fJ!s4$I!s4$8fI!#7r%!#AF&G!#AF-GO1fHO3S3XO2S3Y!#AI+!sY-!yM$!sG%Z!s-&[!sO-3R!sO$!u;%!uC+B1120S3\!s/$3S3]!v]$IQ3\!wQ$IO1Q!yL,!s-+3HQ3HO4S3^O4S3_Q3UQ3]Q3_!vE$!sc$3^!vQ-!s^-g010GS3`!z9,!vR'H!sI&YQ3[!t{$ZQ1:Q1Ii2K2b!{8%KS3a!s/$6S3b!tf$ZQ3a!|E%!tw&:!u[$_Q1:O1!u8'O4S3cO4S3d!tw$bQ3d!tk$!sc$3c!s2$!s^+!tR$`!s^&!th%!wU+3Zg0116!#Dg'O1g011a!tL&Z!wo'0O6Q3X!s%$WQ1:!wR$O:!wQ'!s-+!y/&!s9-O2O:O;i2L5lemm!#v&$Lf0g012PQ1<fIfHQ3CQ2y!#KJ%!s6%!#HE'IfHQ1@Q3DO1O4f:!#G$/F!#G$'GO2S3eO2S3f!sE$!sa$JfI!#EW&4!#G&08fF!s{$fO1S3gO3S3h!s>,eQ38!sD$eO1S3iO2S3j!#F}%!#8u$!#Fr&!#E;,!s9'kfFfF!#E=%FO2S3kQ3gQ3jQ!#nTNoQ3f!sZ$!#G/KFO1!u'$!#G/GFfFQ3kO<Q3eQ3i!#F}&i!#mr&Q1t!uq$!#Fl&iO2!#Fi%GO2!#Ff/G!#D|+:fG!#;s,G!#F\/:!#mT2HO2!tm$yf0Q!#E>$!#FG,=O!#FG0=O2S3l!#FG0=!#FG-lQ3=!#FG7K!#m@'Q2rQ!#Ty,LO!#Ty2M!#;_$mO2f3Q3mf1fL!#Ty%F!#;aK3hQ1YQ18fG!u3$!z@$KfJf0!z;&H!t?&[!#5^'!tI$H!#Ti$f0O6i2M1H!sv$MQ3D!#<L+!#;s%O6O4O5O2!sH&!|?+HQ2{Q!#P+$?!s6+!uQ'Q2|O2S3n!|L$5!|L%g0141S3oQ2}!#==&2S3p!|G,IQ1NfH!#L6$!|N9Q2xQ31!#P=$q!|;$pO1S3rO3S3s!w`'q!x^%!sR%Q30!#LO$t!|ZLQ3q!sk$!z_%qO2Q3rQ3t!|ZSp!sZ$!|Z6g014H!|\-!s=%!u%&!#QW%!#^3$!uu&g014h!#PD%34!#P70!|J%35Q36Q37Q39Q!#N|%u!uy';f0O2S3u!|T1Q!s7%_!tJ,3uO2S3vQ3u!{Z/u!|b0v!|b2!t/$=f1!s8%8!#Nr;!#qK-!#rT<!#u2'BQ2=O3S3w!#r9CFQ2HO3S3x!sP;CQ!#s#52M!s723x!s73w!tG;!#qx,!#qg@!#Oqw!#Lx?bQ2_g015OS3yQ!#O9%`O3S3z!#l>`3zQ2cQ!#l1Jb!#NNT!#PVS!#mZE^!#o&a^!uj2!#nHHl!#ms}!#TvI^!#nH/!#mpJ!yH,^O3!#tb/!#mx&!#Re^!#RTC2Q2xf0f3O2S3{!#4--{!#4-$!#R$&!#l'12!#><,2!sP%!#kv&E!#RU-3!#RU+Q2x!#Rf$f6!#kl`f0Q3@!#6K%2xQ3A!t4%f3f1fKQ3A!#=`%!#RCL3s!#=`$!st$i!#;M$!#=h&JQ1NfIfG!$?7$!#=o%1Q1@Q3oQ3e!#R#&!#=h%!#=c&ng0162!#S32O4O4i2N3Hw!#9\$Ni2O3Hw!#q+$O!#9w$!$?4/!s/&i2P2a!#m=$Pi2Q3Hb!#>R$Q!t=%!s2'012Qi2R3Hb!sx%R!sx?S2Hb!s_$S!sk-Si2T2Hk!sd$Ti2U2Hw!s2$U!s+$S!sv21!sv,!sF$Mi2V1!sc%V!s+$!s=%!#Yy$4o").
Qed.

(** For gzgets' walk: a window of a byte range, and two arrays end to end. *)
Lemma pr_bytes_sub : forall (m : mem) a (l : list byte) off k,
  bytes_at usegs m a l -> 0 <= off -> 0 <= k -> off + k <= Z.of_nat (length l) ->
  bytes_at usegs m (a + off) (firstn (Z.to_nat k) (skipn (Z.to_nat off) l)).
Proof.
  intros m a l off k H Ho Hk Hl.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Z.of_nat (Nat.min (Z.to_nat off) (length l))) with off in H by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn (Z.to_nat off) l)) in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

Lemma pr_wr_at_app : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 -> wr_at usegs m a n1 -> wr_at usegs m (a + n1) n2 ->
  wr_at usegs m a (n1 + n2).
Proof.
  intros m a n1 n2 H1 H2 (Ha & Hb & Hc) (Ha' & Hb' & Hc'). split; [lia|]. split; [lia|].
  intros i Hi. destruct (Z_lt_le_dec i n1) as [L|L]; [apply Hc; lia|].
  replace (a + i) with (a + n1 + (i - n1)) by lia. apply Hc'. lia.
Qed.

Lemma pr_u8arr_app : forall (m : mem) a (l1 l2 : list byte), u8arr usegs m a l1 ->
  u8arr usegs m (a + Z.of_nat (length l1)) l2 -> u8arr usegs m a (l1 ++ l2).
Proof.
  intros m a l1 l2 [B1 W1] [B2 W2]. split.
  - apply bytes_at_app. split; assumption.
  - rewrite length_app, Nat2Z.inj_add. apply pr_wr_at_app; [lia| lia| exact W1| exact W2].
Qed.

Section ReadKit.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** The head cells change (inside [(A, A + 128)]) to those of [g']: the handle is [g']. *)
(* GzR/PRead's 1.4 pr_rel_hd, at usegs. *)
Lemma pr_rel_hd : forall (st : St) (m m' : mem) (g g' : G) A nxt nxt' inp outp start skip skip' ni no no' ti to how eof
    past past' rst ao ao' pad0 pad1 p1 p2,
  A = addr (g_self g) -> gz_ok g' -> 0 < A -> A + GZ_STATE_SIZE < 2 ^ 63 ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A, A + 184)] m m' -> wmono usegs m m' ->
  rw_cells usegs m' A
    (gz_head (x_have (g_x g')) nxt' (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past'
             (g_level g') (g_strategy g') rst skip' (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  rw_cells usegs m' (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no' ao' to p1 p2) ->
  gz_fields addr g' inp outp nxt' start skip' ni no' how eof past' rst ao' ->
  s_ain (g_strm g') = 0 ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g -> gz_live g' = gz_live g ->
  gzh st m' A (Some g').
Proof.
  intros st m m' g g' A nxt nxt' inp outp start skip skip' ni no no' ti to how eof past past' rst ao ao' pad0 pad1 p1 p2
         Hfile Hok' HA HA63 Hf Hmem Hz Hdisj Hrng MU WM GH Hzs Hf' Eain' Eself Ein Eout Epath Emsg Ez Esize Emode
         Edir Elive.
  split; [split; [rewrite Eself; exact Hfile|]|].
  2: { intros g1 E. injection E as <-. exact (conj Hok' (conj HA HA63)). }
  rewrite Hfile in GH, Hzs, Hz, MU |- *.
  refine (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
            m m' g g' nxt' inp outp start skip' ni ni no' ti to how eof past' rst ao' pad0 pad1 p1 p2
            nxt start skip no how eof past rst ao Hf Hmem Hz Hdisj Hrng _ WM GH Hzs Hf' Eain' Eself Ein Eout Epath Emsg Ez
            Esize Emode Edir Elive).
  eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv in Hx. cbn [outside] in Hx |- *.
  destruct Hx as [Hx _]. split; [unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx; lia| exact I].
Qed.

End ReadKit.
