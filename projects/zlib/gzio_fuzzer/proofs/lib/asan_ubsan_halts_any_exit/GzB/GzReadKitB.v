(* SPDX-License-Identifier: MIT *)
(** * GzB.GzReadKitB — the read side's handle lemmas at the ASan image

    The lemmas of GzR.PRead / projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzR/PApi.v / PFetch / projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainE0/GzR/PGetc.v that the read side's A proofs use, without those files' cone
    (their walks are the plain image's). The model-only ones are copied as they are; the image-bound ones
    ([pr_u8arr_splitA], [pg_cb1A], [pr_rel_hdA]) take [bsegs] for [psegs]. Their proofs are unchanged. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzReadKitB () := KReplay.lz_vm "##YjI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Arr5u8arr!svi6ImageA5bsegs!u925Logic3and!u4lMem8bytes_at!sym5wr_atC56Stdlib6ZArith6BinInt1Z6of_natC!xO<length!sf<2le!zC>Z01!u@i4Step8rw_cellsK!yeA2I!tBh5Cells4cell00K!syt5!wZ=to!wZ15Lists7ListDef6firstn!u{B1!t,<3add!t&;5skipnC!{R78eq_ind_r!yB<3appC4!tD&!s~%4List<!u#%_!t&$I4ELinuxProcessSemantics?!s<2<Mem!}6$Type7Segment!|zo<!|z'_!u,$!uh66!uh%!#4k;3nat00!sa23Nat3min!v#7=!|[%_!v-%!sH+9micromega;ZifyClasses;rew_iff_rev!#4'72eq00!xT+5!xS$8PeanoNa!tU,!xt<!sCAax!tmB5mkrel!y@9!u+%flK!u,;1!t'E!yb/!sK96!sK$2!u;34Znat5Nat2Z7inj_!wR/!so,8ZifyInst@!#5W$_!}&%_eq!sv>9is_nonneg!vX<8max_spec!wy9or!wy-!#6J4!#7N<8min!s~&!uB4:ZM!v>,!s]$!|#$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!|F@!sEB1!u2N1!taK4!sO67EnvRing3Pol01!#:j?3!se66VarMap1t!sDB2!sD@1I!sD?!x675Tauto8GFormula08I!uzC7!sQ'0C!su;5eK!#5F>4uni!t\?4kind!wT8!t|36!sJF5!sJF3!sJF4K!v8L1!y6>5PExpr!|6F3Op2!y_/!vc81!#HEF1!t:I3!t:<!#Hl&2!uNE1!y'<8B!v=&!sH6!}H-CZ!sT$Checker_sou!y`?bool!#L,-!sF81!t@A=!t@0!sR6!|P&4find!#>veGzB:GzReadKitB?pr_wr_at_splitA!#<:<sub!#;O73and01!#<077iff_sym!#:zBiff!sf,7!#;^%9MorphismsNReflexive_partial_app_m!sF&!sa?:respectfu!#=z,7Program6Basics4flip!sD=impl!t1?@r!tl,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#T8lA!#Nl&_of_!#TD$!{Q13Nat3sub!#FA?!sF/!{k5;inj_sub_max!#5:D4!#Kc7!#Hb%skipn".
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma pr_wr_at_splitA : forall (m : mem) a n k, wr_at bsegs m a n -> 0 <= k <= n ->
  wr_at bsegs m a k /\ wr_at bsegs m (a + k) (n - k).
Proof.
  intros m a n k (H0 & H1 & H) Hk. split.
  - split; [lia|]. split; [lia|]. intros i Hi. apply H. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. replace (a + k + i) with (a + (k + i)) by lia. apply H. lia.
Qed.

(** The first [k] bytes of an array as a cell, and the rest. *)
Lemma pr_u8arr_splitA : forall (m : mem) a (l : list byte) k, u8arr bsegs m a l -> 0 <= k <= Z.of_nat (length l) ->
  rw_cells bsegs m a [CB (Z.to_nat k) (firstn (Z.to_nat k) l)] /\ u8arr bsegs m (a + k) (skipn (Z.to_nat k) l).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzReadKitB ()) [] "#$Kop%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s$'g002;Q10Q11Q!s>%S16O1pB1!t'$7g002]S18g003;S19Q16O1S1:Q!s9%[S1;g004kS1<f3f2f1O4g006>S1=g006YS1>Q1<f4f3f2!sA$7lS1?!s9&g009<S1@g009\S1AQ16f2O2O1S1BO4Q!si$:<S1Cg00:XS1Df2O2S1EQ1Cf2Q1@Q!sY%3!sY%FO2O2!s[%;6S1GQ1<f6f5g00<JS1Hg00<jS1Ig00>=S1Jg00?PS1Kf3!u|$@0S1LQ16Q!s8%f4O3O2g00@OS1MQ1IO1O3O4Q1;!s}$g00@oS1Nf5f!sM%ALS1O!se24O2!vf%f0Q!u}%6f5f4O4Q!ux%7f6!u;,5O2O1!uk$Q1CQ1Df5O2Q1Cf5!sI,6!sI$2!t>%jS1PQ1:f7Q1:!t+&:f9f0O4i201lpB0120f2g00BHS1Q!ti$!uV'6O1f7O3Q!u$+!s7&O3S1Rg00Be!s>26!t0&9f8Q1RO4Q19g00CFS1SO1Q17Q18!tU$:!u5$>!x]%Q!tD$f1f0!vX%!s@$5!xy'!s3&Q1Nf3Q1BO!yQ$!vO'S1T!sp/f!v7$!s3$Q1N!xi/1!v1%f0O4O2!t-+!tH&2f!wz$S1U!s|%Q1U!s|&!wN$f!td$!s3$Q1Nf4Q1FO2f2!tT,g00DE!tP'f0O5f1n20010!s#$12!s-%0i213bs2!w8$1i223bs1!s3$2i231a!s1$3i241m!s1$4i254segs!s4$5Q19Q!vd5TpB1121!s+$2!s+$3!s+$4!s+$5f0Q1<f;f:!xB,8O1f9O3S1V!xE,!s:+Wf1O6!ur%!s_+V!ut$!s5$Q1Nf:!vs+Q1V!vt%Q1W!vu%!s^'!sQ$!t?'9O1f:O3S1X!so+<Q1Nf;!so-X!so'O!s[1!x}&!}Y$=f<Q1HQ1IQ1JQ1Kf:O1!t3,:O1f;O3O2Q!};5=Q1Nf<f:!t-/!sV'4O2!}'+>f=!sw,;O1f<!sk%!sC$?Q1Nf>!u%-!sO'<O1f=O3!u73!s='4g00E\S1Yg00F8S1Z!sf3=O1f>!u0%Z!t:&AQ1Nf@Q1@f0!s{1>O1f?O3O4i261n!y-$6f0g00FWS1[!st&!{X&>O2O2S1\g00FnS1]!t=2!}`'@Q1Nf?!uN$\!t;1!sP'4g00GPS1^g00H;S1_Q18!v$$g00HUS1`!th&!tF&?O2S1aO2S1bO1S1cO3S1dQ!s\&g00I5S1eg00IRS1fQ1Df>O2S1g!tP$aO1S1hO2S1iO3g00IoS1j!{T$8!sh%O1Q18f0i271x!uu$7!s>-!#9a$JT!t;&!#3V$1i281y!sR$8!sX%S1kf>!tY$K2S1l!tf$O2S1mQ1cQ1ig00KLS1n!wU$8!s%'@!s%$8f0!tD'!s1-ZQ!sl$!wv+!t5'oQ1b!sw%L1S1p!sO$Z!s}1`!t$'@Q!v3$LWS1q!vn+gQ1n!sM$!sY+K!tG0@!s:$!vc$0!tE,rg00M:S1sf>f>Q1mO<Q1aQ1h!tt'hO2OBO<O<g00MgS1t!w>$!#9C$!sD$g00NLS1uQ1Df?!s5%nS1v!#;x$OHS1w!s@&!w/%!tP&!xf$x!z]$!~h%Cf?Q1D!sL,xQ1D!|6$2!sX&@O2!wy%OdS1yf0!#7T+B!#=?$zO2Q!tF$Q1wf0Q!s6%!ss%e!s6&S1{!xU$!tA&Q1zf0!sL,{Q1z!tA'ef1!t/,C!}e'8p-0p-0!wY-8Q1Hg00PFS1|g00Q2S1}g00Q^S1~!t}%RGS20!s1%S0S21Q!s%4g00SOS22O1O1S23O1S24O1S25O1S26O1S27O1O2S28Q!s{$Q!sv$Q27O2S29!s:15O2S2:!s:13O2S2;!s4'2O2S2<O3O3S2=O3S2>!|K$SnS2!wk$HQ1|Q1}Q!u6'TZS2@!s1%UC!s-&dQ13!ta%AQ29O3S2B!tA16O2S2C!s:14O2S2DQ!tJ'EO3Q!t@6Q!t;$Q2AQ2CO3S2F!sk11Q!vF$2!sm$S2G!sk;!v5+!tS+:!sY&HO3S2I!s^42I!s7$S2J!sr4F!th4:O3S2K!sw&L!tR;!v2+CQ2LO3S2M!tD5>!s7&MQ1|O1O3!s$1Q19!s>$g00VBS2N!st$N!wK%V`S2OQ18f4O2f2g00W>Q18O1O4f1Q!s@%3O2O4S2Pg00W\S2Q!sF$g00X:S2Rg00X^S2S!s;'YIS2Tg00YhS2UQ2Ug00ZHS2Vg00ZhS2WQ!sQ&Q2TQ!sG$Q!sB$[LS2X!sB:\0S2Y!sB7f6O6S2Zg00\TS2[!se:]8S2\!uc%]cS2]Q18Q12!z9+^g00^FS2_Q!sA&!yw$`O4g00^mS2aO7O7Q!tk9Q!tC9Q!t>$!sv%g00_M!t;+bg00`2S2cQ2`O4Q2aO7S2d!smB^Q2_Q2b!sV+eO7O7g00`YS2fQ2UO1Q2R!sg9!w58!uC<!w'97O6S2g!trB`Q!v_,3O2S2h!t}&!vZ[hQ2cg00a;!sy$DO2S2i!sy&!tYH!sS'S2j!tS%!vHB!sy@iQ2c!wH/k!suDX!t4\!vW'S2l!vAF!td,!uZ/!s]C_Q2^!t5+mO8!s$%g00a^!s`,VO2S2ng00b@f0f2Q1lg00c2S2og00cRS2p!#;:$!s6$d2f0f2O2Q2pO3dg00d^!x#%!#LT%2qi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#Kr$<i2=4__x!#?U$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%AS2r!#<h6vQ1=f4!#CG'3!#?3,2f3!#=o&f1f2!#=m&!sX$6!s>&4!uY$!sX'1!#?e,f4Q1DO3S2s!s]%CQ1Df4O2S2t!#SP+!sa$Cf3f5!sK%!sz&5O3!#ON$!s+812<!s+$=!s+$>!s+$?!s+$@!s+$AS2uf0Q!#Ak$!t^$wf3!#?p+EO2O1S2vO2f3Q2vf1fDf2f4f5f>O:i2B7__arith!wQ$Bi2C2z1!s2$Ci2D2H!s2%Di2E2z0!s2$Ei2F2H!s2%Fi2G4cstr!s4$GO4Q1dQ1P!w1$@Q!#I0$?!#I0'@O2O2!#Gp%>Q1<fCQ1NfB!#B/$!#J4&@O1fA!#KI$H1z!x;$Hf1f?f0!#Jq'BQ1NfA!#DO$!s]'?O1f@!#Jk%e=fCfB!uy,A!uy%wf@f;f:!#Q6%?!tO$fBf@!#XU'!t]&@O2g00f^S2xQ2w!u+$!#Q3&!sM$DfCfA!s[+DQ1N!s7$2Q2xQ1z!t<$!#Pd,EfD!#Pd/B!#Pd-BO1fC!#Pd9EQ1NfDfB!u\/!sV'!#Pd%!tO$FfEfC!t]+GQ1NfF!xv$2xQ2vfDO!#^,$g;S2y!tb&HfG!tb0E!tb/EO1fFO3S2z!te8HQ1NfGfEO2S2{!th,!s\+|O4!xp$ZQ!#P?$E!xm+FO2S2}O2S2~!sE$_Q1Zf0Q1KfFO1O!~@%6Q1^!s@%Q2~!se&O3!#Hc'!#IO%EO2S30Q1@Q2}O1S31O2S32Q30O3Q1j!#L=&_Q1ZO!#Hb$!#O%&ZQ1Zg00gV!sx'@f1!sI$f0!t6+Z!#O?$g00h3!s1$2!tj&!#OE%Q2~Q32Q!#N-EQ!#N%$EO1Q30!#N%DrQ1sfEfE!#M^$!}o$<S33Q2}Q31!#Ms%!ua%4OB!t#-33O<Q1t!v&&5!#N#%!sP%6Q!#M}$FO2S37!#L['!s9&Q!#Mv-!sI$8fF!#57,F!#Mv-38!#Mv'S39!s[&GO2S3:!sk$!#Mw/I!}%$3;O!#Mw/!s6%!#Mw+3;O2S3<!#Mw/3;!#Mw,3<Q3;!#Mw7J!t/%=O!#Mz+!#M}4Q1|Q!#Hl5K!s/'D!s/';Q2G!#Gf%!#Hf7!sX-!sO%!sM/!t0/2L!#J2$3>!s:&3>!#Hx6!#Ht&Q2PQ!#H3%!#C^iZQ2m!#BfZ`Q2c!#>l+!#?AG!#FX&!#BVG!u@QgQ2e!u@>!#F?88O6!#H0Gi!u-O!tP:kQ2d!sd/!#B;%Q2nQ2q!#A1$!#@}$!#@t$!#@l$!#@d$!#@\$!#@T$!#@L$!#@D$i2I4__p!#3v$I!{=:!#@R/0!#?x/3f1!|J'f0!#@l$O!#@R22!#A+'f!#]s%f2!#@J$3?!#nw%Q2tQ1Cf4!#@6/3f4!#@69!#@0C!s+$If0Q1CfK!#3Z%wQ1DfKO2S3@!#@@1L!~9%AO2Q3AfKf3f1f2f4fEO!vh%B!#@,$!#@#$!#?y$!#?s$!#?k+AQ16Q2zO2S3BQ!#by'!#:B%O!v$%ZQ3B!#9X0!#di3FO1fGO3S3CO2S3D!#:I'g00hVS3E!wU$9Q1IO1p-0i2J2cs!ub$JS3F!#9l&g00iQS3G!sP-!sA$!s4%O1S3Hg00j!#4s+g00jVS3IO4S3JO4S3K!#=M%JO2Q3E!#kf%3F!#n`%3L!su$7O1S3MQ3G!sC%!tL'Q3KO4S3N!si%O1!sg$!#lW+3L!sl'O!tc'S!tc%P!sq$7Q3LQ3MQ3NO4S3QQ1Gg00k4S3R!sl+3O!si'SQ!u\&!s=%Q3PQ3QO4S3Tg00kaS3UQ3SQ!s4$lWS3V!sR0QQ3V!t>'N!s2$!u=$3KQ!sO&!vY&3Jg00mN!s1$Ig00n?O3O4!s$&3Q1!xn$<g00o0S3W!ub,<O2O8fJQ3WQ17fJ!s4$I!s4$8fI!#7r%!#AF&G!#AF-GO1fHO3S3XO2S3Y!#AI+!sY-!yM$!sG%Z!s-&[!sO-3R!sO$!u;%!uC+B1120S3\!s/$3S3]!v]$IQ3\!wQ$IO1Q!yL,!s-+3HQ3HO4S3^O4S3_Q3UQ3]Q3_!vE$!sc$3^!vQ-!s^-g00o\S3`!z9,!vR'H!sI&YQ3[!t{$ZQ1:Q1Ii2K2b!{8%KS3a!s/$6S3b!tf$ZQ3a!|E%!tw&:!u[$_Q1:O1!u8'O4S3cO4S3d!tw$bQ3d!tk$!sc$3c!s2$!s^+!tR$`!s^&!th%!wU+3Zg010K!#Dg'O1g0116!tL&Z!wo'0O6Q3X!s%$WQ1:!wR$O:!wQ'!s-+!y/&!s9-O2O:O;i2L5lemm!#v&$Lf0g011eQ1<fIfHQ3CQ2y!#KJ%!s6%!#HE'IfHQ1@Q3DO1O4f:!#G$/F!#G$'GO2S3eO2S3f!sE$!sa$JfI!#EW&4!#G&08fF!s{$fO1S3gO3S3h!s>,eQ38!sD$eO1S3iO2S3j!#F}%!#8u$!#Fr&!#E;,!s9'kfFfF!#E=%FO2S3kQ3gQ3jQ!#nTNoQ3f!sZ$!#G/KFO1!u'$!#G/GFfFQ3kO<Q3eQ3i!#F}&i!#mr&Q1t!uq$!#Fl&iO2!#Fi%GO2!#Ff/G!#D|+:fG!#;s,G!#F\/:!#mT2HO2!tm$yf0Q!#E>$!#FG,=O!#FG0=O2S3l!#FG0=!#FG-lQ3=!#FG7K!#m@'Q2rQ!#Ty,LO!#Ty2M!#;_$mO2f3Q3mf1fL!#Ty%F!#;aK3hQ1YQ18fG!u3$!z@$KfJf0!z;&H!t?&[!#5^'!tI$H!#Ti$f0O6i2M1H!sv$MQ3D!#<L+!#;s%O6O4O5O2!sH&!|?+HQ2{Q!#P+$?!s6+!uQ'Q2|O2S3n!|L$5!|L%g013AS3oQ2}!#==&2S3p!|G,IQ1NfH!#L6$!|N9Q2xQ31!#P=$q!|;$pO1S3rO3S3s!w`'q!x^%!sR%Q30!#LO$t!|ZLQ3q!sk$!z_%qO2Q3rQ3t!|ZSp!sZ$!|Z6g013X!|\-!s=%!u%&!#QW%!#^3$!uu&g0148!#PD%34!#P70!|J%35Q36Q37Q39Q!#N|%u!uy';f0O2S3u!|T1Q!s7%_!tJ,3uO2S3vQ3u!{Z/u!|b0v!|b2!t/$=f1!s8%8!#Nr;!#qK-!#rT<!#u2'BQ2=O3S3w!#r9CFQ2HO3S3x!sP;CQ!#s#52M!s723x!s73w!tG;!#qx,!#qg@!#Oqw!#Lx?bQ2_g014_S3yQ!#O9%`O3S3z!#l>`3zQ2cQ!#l1Jb!#NNT!#PVS!#mZE^!#o&a^!uj2!#nHHl!#ms}!#TvI^!#nH/!#mpJ!yH,^O3!#tb/!#mx&!#Re^!#RTC2Q2xf0f3O2S3{!#4--{!#4-$!#R$&!#l'12!#><,2!sP%!#kv&E!#RU-3!#RU+Q2x!#Rf$f6!#kl`f0Q3@!#6K%2xQ3A!t4%f3f1fKQ3A!#=`%!#RCL3s!#=`$!st$i!#;M$!#=h&JQ1NfIfG!$?7$!#=o%1Q1@Q3oQ3e!#R#&!#=h%!#=c&ng015B!#S32O4O4i2N3Hw!#9\$Ni2O3Hw!#q+$O!#9w$!$?4/!s/&i2P2a!#m=$Pi2Q3Hb!#>R$Q!t=%!s2'012Qi2R3Hb!sx%R!sx?S2Hb!s_$S!sk-Si2T2Hk!sd$Ti2U2Hw!s2$U!s+$S!sv21!sv,!sF$Mi2V1!sc%V!s+$!s=%!#Yy$4o").
Qed.

(** A one-byte array cell is a byte cell. *)
Lemma pg_cb1A : forall m a b, rw_cells bsegs m a [CB 1 [b]] -> rw_cells bsegs m a [C1 b].
Proof. intros m a b [[_ Hb] Hw]. split; [split; [exact (conj I I)| exact Hb]| exact Hw]. Qed.

(** The bytes of a list from [k] on. *)
Lemma pg_skipn_cons : forall (l : list Z) k, (k < length l)%nat ->
  skipn k (gz_bytes l) = Z_to_bv 8 (nth k l 0) :: skipn (S k) (gz_bytes l).
Proof.
  unfold gz_bytes. induction l as [|x l IH]; intros k Hk; cbn in Hk; [lia|].
  destruct k as [|k]; [reflexivity|]. cbn [map skipn nth]. apply IH. lia.
Qed.

(** Every element of a list of bytes is a byte (and so is the default). *)
Lemma pg_nth_byte : forall (l : list Z) k, Forall (fun c => 0 <= c < 256) l -> 0 <= nth k l 0 < 256.
Proof.
  induction l as [|x l IH]; intros k H; [destruct k; cbn; lia|].
  inversion H as [|? ? Hx Hl]; subst. destruct k as [|k]; [exact Hx| exact (IH k Hl)].
Qed.

Section ReadKitA.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** [not_reading g] in the code's terms. *)
Lemma pi_not_reading : forall g : G, not_reading g = true -> g_mode g <> GZ_READ \/ (g_err g <> 0 /\ g_err g <> -5).
Proof.
  intros g H. unfold not_reading in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E, Z.eqb_refl in H. discriminate H.
  - right. unfold read_blocked in H. apply andb_true_iff in H. destruct H as [H _].
    apply andb_true_iff in H. destruct H as [H _].
    apply negb_true_iff in H. apply orb_false_iff in H. destruct H as [H1 H2].
    apply Z.eqb_neq in H1, H2. unfold Z_OK, Z_BUF_ERROR in H1, H2. split; assumption.
Qed.

(** 1.4 (gzread.c's entry check, [Gz.GzRead.read_blocked]): past the check the handle reads, and is not blocked: its
    error is Z_OK / Z_BUF_ERROR, or a stall is pending ([again]), or data read before the error is still buffered
    ([x.have]).  1.3.1's text ended at the first disjunct, which 1.4 no longer implies; [pi_unblocked] splits it. *)
Lemma pi_reading : forall g : G, not_reading g = false -> g_mode g = GZ_READ /\ read_blocked g = false.
Proof.
  intros g H. unfold not_reading in H. apply orb_false_iff in H. destruct H as [H1 H2].
  apply negb_false_iff in H1. apply Z.eqb_eq in H1. split; [exact H1 | exact H2].
Qed.

Lemma pi_unblocked : forall g : G, read_blocked g = false ->
  (g_err g = 0 \/ g_err g = -5) \/ g_again g <> 0 \/ x_have (g_x g) <> 0.
Proof.
  intros g. unfold read_blocked.
  destruct (Z.eqb_spec (g_err g) Z_OK) as [E|E]; [intros _; left; left; exact E|].
  destruct (Z.eqb_spec (g_err g) Z_BUF_ERROR) as [E2|E2]; [intros _; left; right; exact E2|].
  destruct (Z.eqb_spec (g_again g) 0) as [E3|E3]; [|intros _; right; left; exact E3].
  destruct (Z.eqb_spec (x_have (g_x g)) 0) as [E4|E4]; [|intros _; right; right; exact E4].
  cbn. intros H. discriminate H.
Qed.

(** A read handle in the empty-read state meets [api_ok]. *)
Lemma pf_api_read : forall g : G, gz_er (Some g) -> g_mode g = GZ_READ -> api_ok (Some g).
Proof.
  intros g Her Hm g1 E. injection E as <-. destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  split; [intros Ha; exfalso; exact (Ha Eain)|].
  split; [intros Hw; exfalso; rewrite Hm in Hw; discriminate Hw| exact (Her g eq_refl)].
Qed.

(** A copy or skip of [k] bytes out of [out]. *)
Definition pr_upd (g : G) (k : Z) : G :=
  set_pos (x_pos (g_x g) + k) (set_have (x_have (g_x g) - k) (set_xnext (x_next (g_x g) + k) g)).

(* 1.4's gz_state (Gz/GzDefs.gzst): [g_junk] after [g_direct], [g_again] after [g_how]. *)
Ltac pr_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast
                 glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [pr_upd set_pos set_have set_xnext set_x set_seek set_past g_self g_x g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm
       s_src s_ain s_nout s_aout s_z x_have x_next x_pos] in *.

Lemma pr_upd_ok : forall (g : G) k, gz_ok g -> gz_er (Some g) -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (pr_upd g k).
Proof.
  intros g k H Her Hm Hk Hp. destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & Hhv & _).
  unfold gz_ok, out_live in *. pr_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & Hag).
  specialize (Hhv ltac:(lia)).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 Hag))))))))))))))))))))))))); lia.
Qed.

Lemma pr_upd_er : forall (g : G) k, gz_er (Some g) -> g_mode g = GZ_READ -> 0 < k <= x_have (g_x g) ->
  gz_er (Some (pr_upd g k)).
Proof.
  intros g k H Hm Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12). clear H. pr_rec g.
  specialize (H5 ltac:(lia)).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 H12))))))))))). intros _. lia.
Qed.

Lemma pr_upd_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) ->
  gz_fields addr (pr_upd g k) inp outp (nxt + k) start skip ni no how eof past rst ao.
Proof.
  intros g k inp outp nxt start skip ni no how eof past rst ao H Hm Hk.
  unfold gz_fields, out_live, comp_live in *. pr_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
  intros Hol _. rewrite (F3 Hol (fun _ => ltac:(lia))). lia.
Qed.

Lemma pr_rd_same : forall (g g' : G) st, rd_ok rd_eof (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_ok rd_eof (Some g') st.
Proof.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

(** The head cells change (inside [(A, A + 136)]) to those of [g']: the handle is [g']. *)
Lemma pr_rel_hdA : forall (st : St) (m m' : mem) (g g' : G) A nxt nxt' inp outp start skip ni no ti to how eof past past' rst ao pad0 pad1
    p1 p2,
  A = addr (g_self g) -> gz_ok g' -> 0 < A -> A + GZ_STATE_SIZE < 2 ^ 63 -> s_ain (g_strm g) = 0 ->
  rw_cells bsegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A, A + 136)] m m' -> wmono bsegs m m' ->
  rw_cells bsegs m' A
    (gz_head (x_have (g_x g')) nxt' (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past'
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  gz_fields addr g' inp outp nxt' start skip ni no how eof past' rst ao ->
  s_ain (g_strm g') = 0 ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gzh st m' A (Some g').
Proof.
  intros st m m' g g' A nxt nxt' inp outp start skip ni no ti to how eof past past' rst ao pad0 pad1 p1 p2
         Hfile Hok' HA HA63 Eain Hzs Hf Hmem Hz Hdisj Hrng MU WM GH Hf' Eain' Eself Ein Eout Epath Emsg Ez Esize Emode
         Edir.
  split; [split; [rewrite Eself; exact Hfile|]|].
  2: { intros g1 E. injection E as <-. exact (conj Hok' (conj HA HA63)). }
  rewrite Hfile in GH, Hzs, Hz, MU |- *.
  refine (gz_rel_hz bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
            m m' g g' nxt' inp outp start skip ni ni no ti to how eof past' rst ao pad0 pad1 p1 p2
            nxt start skip no how eof past rst ao Hf Hmem Hz Hdisj Hrng _ WM GH _ Hf' Eain' Eself Ein Eout Epath Emsg Ez
            Esize Emode Edir ltac:(eapply gz_live_fields; [exact Hf| exact Hf'| exact Emode])).
  - eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv in Hx. cbn [outside] in Hx |- *.
    destruct Hx as [Hx _]. split; [unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx; lia| exact I].
  - rewrite Eain'. rewrite Eain in Hzs. eapply rw_cells_transport; [exact Hzs| exact MU| exact WM|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
Qed.

End ReadKitA.
