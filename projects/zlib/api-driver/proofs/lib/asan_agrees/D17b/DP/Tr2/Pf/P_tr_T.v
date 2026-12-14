(*                       (api r2          PLAIN, lps         ): D17b/DP/Tr2/Pf/P_tr_T.v = the r2 walk of target_run's
   prologue (segment P_S01_T),                 11-15                      r2 changes: frame 1328 (scratch [SPF, +80),
   band A = 23 words at SPF+80, the op spill word and the FNV prime at SPF+264 / +272, line @280, V @520, locals @1168,
   saves @1224: relative to the entry sp every cell but the band end sits where 11-15 had it); cfgA in s6 and L in s10
   (11-15: s2 / s3); the band words pay / pay_len / seed are words 11 / 12 / 13, c0 & 3 is word 14, L is stored at
   word 0 by the tail; the r2 tail writes the r2 loop register file. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_P_tr_T () := KReplay.lz_vm "##_+I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib4Step8rw_cellsC:!skT4D17b2DP5DPImg5psegsK!tzA2I!tzY5Cells4cell00K!sje5!tv<3nat!xF/!sE71!u\B1!wx25Logic3and!ws\!u3%8!wq$_at!slZ3Mem5wr_atC56Stdlib6ZArith6BinInt1Z6of_n!t/\!tu%:!tu%size!v$82eq!{<>!w%$0C!|C<length!vfgwf!vf^8byte!wR^!tX%;!tX%!sr$C!vJ77and_ind!vg84True!vJ/5Lists7ListDef5skipn!tnZ7InitMem?!#3$&_recast!w_<3app!tX;6firstn!sb23Nat3mul!uo88eq_ind_r!s[8i!sr8subK!}1<1C4!{Z&9micromega;ZifyClasses;rew_iff_rev!|,<3min!#9-=Z!#8aH!tYC5mkre!v597iff_sym!tp34Znat5Nat2Z7inj_iff!t3B6mkapp2!so+5!sn$8PeanoNa!w-,!t7B!v/0!~C2!u^C7!w9&!t2>9is_nonneg!wZ<2le!wY@1!s`<8min_spec!#4U8or00!tD>tI!uT5:ZM!u_,!sW$!}$$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#;A-!w063!u\N1!sR66VarMap1t!sp8!sD,2!sD@1I!sD?!wP75Tauto8GFormula08I!vNC7!sQ'0C!su;5eK!#7^4!#>i,uni!t\?4kind!vD8!t|36!sJF5!sJF3!sJF4K!v8L1!yb>5PExpr!zVF3Op2!spG!#Bq=!w-$1!t8I3!sm<!#Hz&2!x^<8B!up&!sH6!{k-CZ!sT$Checker_sou!y;?bool!#Kp-!sF81!t@A=!t@0!sR6!|'&4find!#;@=ax!sC=sub!#9??!sF/!#834;inj_sub_!t2?8max_spec!x9I5!yKE4!#:W7!#B3$!vr,!#@X$4List<!#ER$_!#B6$!sG6=!sG&!#@}&!si6!sA%!si=9app_nil_rC;!#NQ[3Tr28PSpFrameA!#CH'cb_words!t$k6z!#PJ$!suljunk!#G-86!#D=$!vP<assoc!s`85proj!#>B<3add!#GIU6Common;Startup_kit<!w-+app!#Lg9x00C<!vL`2Pf6P_tr_T7band_of!#Rne1C!#X}?7Z_to_bv!#HB6!v]Y!tO,>!#P;+_app!ybk;z!s~,!szk=!z^%_!~C%!#Ft9x01!t>k5!t>$!#4vD3!yil>!yi&_!v\%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


(** ** Band A [SPF+80, SPF+264) while the prologue fills it: 23 arbitrary words, word i = slot 80 + 8 i *)
Definition band_of (zs : list Z) : list cell :=
  [C8 (Z_to_bv 64 (nth 0 zs 0)); C8 (Z_to_bv 64 (nth 1 zs 0)); C8 (Z_to_bv 64 (nth 2 zs 0)); C8 (Z_to_bv 64 (nth 3 zs 0));
   C8 (Z_to_bv 64 (nth 4 zs 0)); C8 (Z_to_bv 64 (nth 5 zs 0)); C8 (Z_to_bv 64 (nth 6 zs 0)); C8 (Z_to_bv 64 (nth 7 zs 0));
   C8 (Z_to_bv 64 (nth 8 zs 0)); C8 (Z_to_bv 64 (nth 9 zs 0)); C8 (Z_to_bv 64 (nth 10 zs 0)); C8 (Z_to_bv 64 (nth 11 zs 0));
   C8 (Z_to_bv 64 (nth 12 zs 0)); C8 (Z_to_bv 64 (nth 13 zs 0)); C8 (Z_to_bv 64 (nth 14 zs 0)); C8 (Z_to_bv 64 (nth 15 zs 0));
   C8 (Z_to_bv 64 (nth 16 zs 0)); C8 (Z_to_bv 64 (nth 17 zs 0)); C8 (Z_to_bv 64 (nth 18 zs 0)); C8 (Z_to_bv 64 (nth 19 zs 0));
   C8 (Z_to_bv 64 (nth 20 zs 0)); C8 (Z_to_bv 64 (nth 21 zs 0)); C8 (Z_to_bv 64 (nth 22 zs 0))].

Lemma band_of_zcells : forall zs, length zs = 23%nat -> zcells zs = band_of zs.
Proof. intros zs L. do 24 (destruct zs as [|? zs]; [cbn in L; try lia|]); [| cbn in L; lia]. reflexivity. Qed.

(** the band after tr_T0 (payload @168 = word 11, payload_len @176 = 12, seed @184 = 13) *)
Definition t0_band (zs : list Z) (payA PL seed : Z) : list Z :=
  [nth 0 zs 0; nth 1 zs 0; nth 2 zs 0; nth 3 zs 0; nth 4 zs 0; nth 5 zs 0; nth 6 zs 0; nth 7 zs 0; nth 8 zs 0; nth 9 zs 0; nth 10 zs 0;
   payA; PL; seed; nth 14 zs 0; nth 15 zs 0; nth 16 zs 0; nth 17 zs 0; nth 18 zs 0; nth 19 zs 0; nth 20 zs 0; nth 21 zs 0;
   nth 22 zs 0].

(** ** The freshly carved 1,328-byte frame re-read in target_run's r2 layout (Tr2/PSpFrame header) *)
Lemma frame_recast : forall m A junk, rw_cells psegs m A [CB 1328 junk] ->
  exists (scr : list byte) (zs : list Z) (hn pr : Z) (line vjunk loc : list byte) (svj : list Z),
    rw_cells psegs m A [CB 80 scr] /\ rw_cells psegs m (A + 80) (band_of zs) /\ length zs = 23%nat
    /\ rw_cells psegs m (A + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)] /\ rw_cells psegs m (A + 280) [CB 240 line]
    /\ rw_cells psegs m (A + 520) [CB 648 vjunk] /\ rw_cells psegs m (A + 1168) [CB 56 loc]
    /\ rw_cells psegs m (A + 1224) (zcells svj) /\ length svj = 13%nat.
Proof.
  ltac2:(KReplay.run1z (kr_t_P_tr_T ()) [] "#,C$p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17!s<%8O1g002;Q10Q11Q15!s=%9O1pB1000g002]S1:g003;S1;Q19O1S1<g003[S1=g004`S1>f2f1g005gS1?g006GS1@g007KS1Ag008OS1BQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Fg008nS1C!#UF$DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1!sf%P!s/%!s$'S1Q!s71!s$WS1R!sKE!s$1S1S!sKE!s$1S1T!sKE!s$~!s$FS1U!sKE!s$qS1V!sKE!s$1S1W!sIEX!sIC!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$fS1Y!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$=S1Z!sKE!s$~!s$vS1[f0O2g009MS1\Q1@O1O3O4g009mS1]g00:HS1^Q1>f3f2Q1?Q1@Q1AQ1[f1O2Q!sY+S1_!s\$;NS1`!sT&g00<OS1ag00<oS1bQ1_!tD$4g00>7S1cg00>QS1dg00?0S1eQ19f2O2Q1[O3f0Q!tE%5f4!tE03!tE/O4Q!ts$?PS1f!sM04!tl1gO1g00@VS1hQ1>f6f5g00AZS1iQ1gO1O4Q!u,%7f6Q1aQ1b!ss05!tB0!u:$Q1cQ1dQ!u'%6!u'&!#x%$f0Q!t[26!sf1Q!tS%9f8Q1i!sO07!t72!te':f9!te68!uZ1jO1S1k!w#&Bc!tp09O2S1l!ts$S1mg00C@S1nQ1m!s%$nf1i202H0pB0120i211H!s1$1f2O5i223_!sB&2i232_!sC%3i241W!s1$4f1f0O2n211100001012!s/$0!s]%1!sF=!tu01!vg&g00C\S1oQ19Q1Sf2O3Q1<Q!s6&Uf0!s60P!s62V!s62Y!s62R!s6&g00D:!v|+jg00EIS1p!v~$!w++Sg00EfS1q!tY&8O3S1r!w?1s!sV+g00FES1tQ1JQ1QO2S1uQ!sa&Uf5O3S1vO2Q!t2&!sg%!t:-!s]%DO2S1w!s]'Pf4O3S1x!s],!sU+V!sJ'Vf3O3S1yO!}W/Y!sD'Yf2O3S1z!sD0R!sD'Rf!u9${!z703O3!te4OO2S1|f0!sO3!s$%S1}f7g00F\S1~Q!~1$G:S20Q1S!xI&8O2S21O2S22!x^$]!xg%f0Q1SO3!s6+!sT%!vS+!wz'Sf9O3S23O!~]$U!sW<P!y;+Q23O3S24!sX%P!sX<V!y]+Q24O3S25!sX%V!sX<Y!z#+Q25O3S26!sX%Y!sX<R!zI+Q26O3S27!sX%R!sX6!zb&Q!sJ'TO3Q1nO2S2!v`$9O2S2:O2S2;O2S2<O2O2i251n!|v$5Q!wD$Q20!vZ$!sx/!zy%2=O2S2>O!wJ0Q!wn&lO2!wS$S2?!wf0UO3Q!t8%!t34P!t31UQ2=O3S2@O2S2A!t4+!sv-!ti023O2!x>&S2B!tB0PO3Q2;O2!tD8V!tD1PQ2@O3S2CO2S2D!tD2!s~-!u$024!tJ%PO3S2E!tJ0VO3Q2:!tJ%!tL6Y!tL1VQ2CO3S2FO2S2G!tL8!t--!u6025!tR%VO3S2H!tR0YO3Q29!tR'!tT6R!tT1YQ2FO3S2IO2S2J!tT>!t6-!uD026!tZ%YO3S2K!tZ0RO3Q28!tZ,!t\1g00GQS2LQ21Q1SO2S2M!xe;!#3D$!}t&!t]/!t?-!uS027!tc%!tP'S2NO2S2OO2S2P!v77LQ2>Q1UO2S2Q!z;<2LQ1l!tz&R!z>+S!sM1P!t{%!zF$!t98!u\1!se4Q2L!|J%2S2T!spALQ2AQ1PO2S2U!s{DQ2R!s|&V!z}+W!sM1V!u1%!{,$O!yW9Q!t66!sm4!u9&!tg$X!sxCM!sxJQ2T!sy&Y!syCLQ2DQ1VO2S2Z!t+LV!t+&[!|g+\!sM1Y!v<%!|o$NO!|o:U!t><!su4!vD&!tu$]!t$EQ!t$PQ2X!t%&^!t%EM!t%RY!t%&_!t%ELQ2GQ1YO2S2`!t4R[!t4&a!#3d'b!sM1R!wW%!#3l@Q!xq>!tF%!s}4!w_&!u'$c!t0GU!t0VQ2]!t1&d!t1GQ!t1X^!t1&e!t1GM!t1X_!t1&f!t1GLQ2JQ1RO2!t9Xa!t9$!t6&S2g!sJ+f0!#@}+!tK=`!tCH!s}-!xv&!t}$!t,EZ!t,VQ2c!t-LU!t-Xd!t-LQ!t-Xe!t-LM!t-Xf!t-Dg00GhS2h!s['!#Ea&iQ!yY0UQ2MO2S2j!#=L%k!sE1!#;h$M!#;h%lO2S2m!#;k%n!sP1!#8|$l!#8|%oO2S2p!#9#%qQ!#4u5o!#4u%rO2S2s!#4x%tQ!{F6r!|Y&uO2S2v!{L&w!v-1u!v-$S2x!v1$S2y!#IZ%zO2S2{O2S2|O2S2}O2S2~O2g00HCS30Q2i!sk$:g00HnS31g00IKS3!$Pm2IiS33!s4$!$Ps$34!s,%5O1S36!s2%7Q1aQ2!s1$8O2S39Q37O3g00JNS3:!xT$:!u$%O1Q1a!tF%O1!s?$dg00K3!s9%Q1af1!sI$f0O1O!s<%df1f0!st$KP!#UR$O3i261y!x[$6i271x!s1$7S3;Q22Q39g00L3S3<!t/%!tN':!uc%LYS3=!tT$!s%$!uo$M9S3>Q1SQ37g00M\S3?Q1:Q37O2S3@Q21Q38Q!s:&!uX$AOB!sU%Q3@O<g00N6S3B!w\'1Q1[!u4&:!s`$!$Te033!s%$5!#_#13CO3S3DQ!vP?3;!t['AQ1[Q3C!td'CO2S3EO<f6O4S3FQ3Dg00N]S3GQ1lO1S3Hg00OBS3Ig00O^S3J!s}$lO1O2S3Kg00P<S3LQ!x:%1eQ19f:O2O1S3M!yK$P^S3N!#^a$Q8S3O!ur$MO2!u\'1!s7'S3P!xm$O2Q1]Q3IQ3M!vg$!sO'PQ3MO!#Nl$!s[%!t>+;!t>%QO2Q1:p-0!w|'?g00QTS3Rg00R@S3Sg00RlS3T!x?%SUS3U!sO$EO2S3Vg00T>S3W!sD%Tg!s-%UH!{$%2S3XQ!sV&BQ1C!s9%YO3S3Z!y|$UfS3[O2S3\Q1?Q3RQ3SQ!t9$Q!sy$Q!se,DO2S3]O3S3^!sH'Z!sB'!wV$_O3O3S3`Q3[O2!st4^Q3_O3!sB&\Q3R!#Y#+;!s4$g00VRS3a!u7%W0S3bQ1:f2O2S3cf1g00WNS3d!y0$O4g00WlS3e!s5$g00XJS3fg00XnS3g!s;'YYS3hg00Z8S3iQ3ig00ZXS3jg00[8S3kQ!sQ&Q3hQ!sG$Q!sB%\S3l!sB:\@S3m!sB7f4O6g00\dS3n!sb:]HS3o!uU%^3S3p!vY$3O2S3qg00^VS3rg00_=S3sQ!}F+t!ub$_`S3uO7S3vO7Q!tk9Q!tF9Q!tA$Q!t<&2!y,+wg00`@S3xQ3tO4Q3uO7!shBqQ3rQ3w!sS&O7O7g00`gS3yQ3iO1Q3f!teVw!s{$!uf%CO2!t'&S3zQ!s}+vO8O8g00aI!so,jO2S3{g00akf0f2Q3?g00b]S3|g00c=S3}!}9%!s6%]f0f!}8$}O3dg00dI!t>$Jf1O3O4S3~i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x!#<}$<i2=4__p!sB%=!~6,3NQ1]f!~v&f0!#3;/f1!#3:,f0!te$2!s6+2Q3C!#6^&f2!s_$!#jN$!s++12;!s+$<!s+$=f0Q!#4`$!#3r'=O2O1S40O2Q40f1f2f4O5i2>7__arith!uM$>i2?2z0!s2$?!s+$0i2@4cstr!s4$@i2A2L!sF%AO4Q2hQ2kQ2~Q30Q2k!#5p,!#8K44!#8I/41g00dhS42Q3Jg00eES43Q38!u{$O2S44O2S45Q41O3!#8nCjQ45Q!#;C6Q!#;>0Q3>Q1UQ41!#9:%41O2S46Q2MQ44Q!#<+9ebS47!sl,!s@%!u,$Q43!#=5%2i2B1m!x]$B!#Bp$S48g00fBS49!#:^,!#<-&BS4:OB!tZ&46O<Q3FQ3DQ3HQ3Kg00fiS4;!t0%!#9C&S4<O2S4=!y[%!xK$JQ4<!#9\'!t`&!sK$>Q4<!#:,,4<Q3J!sO,>Q3J!ys%S4?!u@+Q3Q!wB+@!vY$LQ4!uT$!t@,!s6&!xT+!s6%S4A!wm$!{0+0!vw$!t='Af0!#;C+41!#ne$!#;3-:!#8v&\!s/4!#90'!#9Y$FO2!#9A,ZO3S4B!#9F%S4C!s[&!s/+!#:d5VO3S4D!#9|:!#:$-Q3!xY$3cf1Q!#9{$3O2S4EO4Q!#9g%!#5B;!#9I7!#7WXsQ!zd+Fg00gKS4G!#7m%33!#7m&4H!#7bM4F!#6]&4I!#9=Y4HQ3x!so,!tDHH!#9$,Q!#8{B!v_Q!#<x85O6!u<Erg00h2S4J!tx$wQ3tO3S4K!v@+L!v@[KQ3x!#:p&JO2S4M!vKH!tb$Q!sS+O7S4N!vNF!#;n+4IO8O8O8Q3{Q3~!#:h$!#:\$!#:S$!#:K$!#:C&C4__x3!s4$C!#:I2!#:L&!~U&!#:$+0!~J12!~J-f0f2!~I'NQ1]f!#~#$:f3Q43!#:T$2S4O!#4H-O!#4H,f3!#4G'!s7,!#;<+3!tG$!#;<1!#;B6C!#;H/JQ43!#;K+?!#;K$P!#5A%f3Q4P!#;R$f6O7!#;I&D2z1!s2$Di2E2H!s2%E!#;[-!#;S$!#;M/nQ2}Q30Q2n!#;M06O1S4Q!#6f+44!vQ$O2S4RO2S4SQ4Q!#;&EmQ4S!#;&KPQ4Q!#;&&QO2S4TQ2lQ4R!sg9!#:}-48Q49!#;W%4:!#:@+BS4UOB!t$&4T!#:P0Q4=Q4?Q!#9-$!#:W&!#8U%S4VO2S4W!#:V0V!#:V2!sK$XQ4V!y4/V!#:V/X!#:V,Y!#<p,!vm+ZQ!#:U%Q!#:U1Q!#:U1!s6$S4[!w@$!#:U-Q!t<,[!#:U/Q!#:U7!#:X<!#:+>!#:j$H!#:j'4DQ4BO3S4\!#:j']!#NGBGO2S4^O3S4_!sl,3`O3O3S4!#N<84_!#;>>!#;B6!s+%bQ1:f4O2S4af2Q!#N;'S4bf1Q!#;W~!#;W<!{9$cQ!#;R'1!tm$d!#:/Nc!#83'e!#83ZdQ3x!so,!tDHd!#;M|!ty@MQ4GQ!#;,$4HQ4FO3S4f!#:1Hd!u/$!sS'!vJ[f!vJ$M!tAO!#;L+O7S4g!#>t~!#>t'6O6Q4LO7Q!#<fRe!#<f$!#<hH!#<`$i2F4__x4!s4$F!#<n5!#<q/Q!$<j$!#<q&!#4f-3!#4f,f0f3!#<q-!#;I'!#<,$2S4h!sQ+4Q4h!#6l-h!#<z-4Q3JO3S4i!#=e,6!s_,3f3!#=e%j!si/j!si%!s\&!sp+!#=[+4!u1$!#=[7!#=a<F!#=g=A!#=g$k!#=g'f5Q4k!#=i&f8O9!#=k&G2z2!s2$Gi2H2H!s2%H!#=}$!#=wGqQ2|Q30Q2q!#=w0!#RI4!#Hi%1S4l!#RS0m!#>E,R!w}$O2S4nO2S4oQ4m!#>EEpQ4o!#>EKVQ4m!#>E&mO2S4pQ2oQ4n!#>EKl!tu$U!#>5+BS4qOB!t$&4p!#>E>WQ4YQ!#=&$!#>Q-QO2S4rO2S4s!za1rO!#>Q1!sK$tQ4r!yx/r!#>Q/t!#>Q,u!#>Q/!vy&vQ!#>Q%m!#>Q1m!#>Q1!s6$S4w!wL$O!#>Q,m!t<,w!#>Q/m!#>Q:!#>TN!#>$'!#>15!#>$$J!#>f+_Q4\O3S4x!#>f'y!sd'y!#>oBIO2S4zO3S4{!#>EB!#>I54bf1!#>N/5O2S4|f3!#>N-}!#>I~!#>I:!{=$~!#>I+34O2S50!#='N~!#>I&51!#:}Y50Q3x!so,!tDG!tq+!#>I~!#>IBdQ4cO3S52!u/H50!u/$2!#>I`52!#>IM!tA%!#>I053!vMC!#>k~!#>k,7!#>kY51!#>k&!#>mN!#>e$i2I4__x5!s4$I!#>s8!#>v/m!$T;$!#>v&!#53-4!#53,f0f4!#>v84!#7Y$5!sm,5Q54!#79,54!#>v-5!#>v$55!sr:1O2S56!sr/6!sr/6!sr%!se/f8!sR+!si$37O2S5!#vm-57!s\0!tW+!#?]+5!up$!#?]=!#?cBI!#?i=CO2O1S58!#?i,f7Q58!#?k+f:O;!#?m&J2z3!s2$Ji2K2H!s2%K!#@#$!#?yStQ2{Q30Q2t!#?y833Q!$$@$!#?g%59!#?g,n!xn$O2S5:O2S5;Q59!#?gEsQ5;!#?gKYQ59!#?g%59O2S5<Q2rQ5:!#?gKo!tu$q!#?W+BS5=OB!t$&5<!#?gJsQ4uQ!#>L$!#?s-mO2S5>O2S5?!zj05>O!#?s0!sK%@Q5>!z6/>!#?s-5@!#?s+5A!#?s/!w,&B!vD$LQ59!#?s0!s6&!x0+!s6%S5C!wX$!}f+0!vb$!t<'C!#?s-59!#?s=!#?v`!#?J>!#?A$L!#@0+{Q4xO3S5D!#@0&5E!#@#BKO2S5FO3S5G!sl-!#Wp$5H!#Wp75G!#@QFO!#Wx:!#Wn$bQ1:f6O2O4S5If1Q!#@M~!#@M;!{{%J!#Wp,2!#J\,5!v:$L!#?<NJ!#@Z'M!#=6ZLQ3x!so,!tDHL!#@Z~!#@ZH50Q4~O3S5N!#??HL!u/$N!#@ZaN!#@ZNL!#@Z5O!vMC!#@|~!#@|O8!#@|ZM!#@|+!#@~T!#@v$i2L4__x6!s4$L!#A+;!#A/-59!$mO$!#A/%!#6G/5!#6G,f0f5!#A/85!#8m%P!sQ+6Q5P!#8M-P!#A/-6!#A/%Q!sr:QO2S5R!sr/R!sr/R!#@Q%!se;1O2S5S!se/S!se/S!se5f:!sR+!si$!#An$T!s\/T!s\0!u>+!#An+6!vW$!#AnC!#AtHL!#Az=E!#Az$U!#Az/f9Q5U!#A|-f<O=!#A~&M2z4!s2$Mi2N2H!s2%N!#B8$!#B2_wQ2zQ30Q2w!#B28!#Zr+S5V!#B,+5!#7t$O2S5WO2S5XQ5V!#B,EvQ5X!#B,KRQ5V!#B,&VO2S5YQ2uQ5W!#B,Kr!tu$=!#Au+BS5ZOB!t$&5Y!#B,U5?Q5AQ!#@j$!#B9,!#:x$[O2S5\!#B90[O!#B91!sK$]Q5[!zY/[!#B9/]!#B9,^!#B9-!w9'_Q!#B9%V!#B91V!#B91!s6$S5`!wd$O!#B9,!#t@+5`!#B9/V!#B9@!#B<r!#Ah'!#Aq5!#Ah$N!#BN'5GQ5DO3!#BK'a!sa'a!#BTBMO2S5bO3S5c!#B&J!#B-55I!#[]'!#[S$bQ1:f7O2O4O4S5d!#B-~!#B-8!{|$e!#B-+4lO2S5f!#@[Ne!#Ay'g!#>UZfQ3x!so,!tDHf!#Ay~!#AyILQ5JO3S5h!#@^Hf!u/$h!#Ayah!#AyNf!#Ay5i!#AyC!#BC~!#BCp9!#BC-S5j!#BFNg!#BF-!#BHZ!#B@$i2O4__x7!s4$O!#BN>!#BQ/Vf!#Zw+0!#6_06!#6_,f0f6!#BQ86!#9,%k!sQ+7Q5k!#8e-k!#BQ-7!#BQ%l!#8R$m!su5!#CH$n!su/n!su/n!#A7%!sh&o!sh6QO2S5p!sh/p!sh/p!sh1q!sh61O2S5r!sh/!#o8-5r!sh1!#o|%f<!sU+!sl$!#CD$t!s_/t!s_1u!v4,CO3S5v!t>,V!#CJK!#CPNO!#CV=G!#CV$w!#CV1f;Q5w!#CX0f>O?S5x!#C]&P2z5!s2$Pi2Q2H!s2%Q!s+$M!s+$!#CifyQ1nQ30!s/$!#?p,43Q5W!zg$O2S5y!#_025K!#_0-z!#CcExQ5y!#BzKu!tK$Z!#Bj+BQ1TQ5z!#Cw&zO2!#B}a5\Q5^Q!#Ab$!#C1-VO2S5{!}E2!s7$!v</5{O2S5|Q5{!zC/{!#C-/|!#C-'!#C'/!vp$!#AyM!#Ag5!#AU4!#@r35b!s/'F!#\8&z!s/'!$\]'V!s/']!s/'YQ!$\d$!#@t,!#\c7cQ5H!#A_A!#AU'!#A1~!#A13!#=Z/fQ5eO3S5}!#?cN}!#=Za}!#=ZM!#vs%M!#@~M!#=y~!#=yN!#<~O!u{F!#F2%z!$]I'!#=Xl!#=PP!#<l'!~h$~O!#=[,~!~K/~!#<l-0!~J,5mQ5oQ5qQ5sQ5uQ!#9q-z!#9q~Q!#9-&!s+$P!s+$!#8zmg00hUO4!s$/Q2>g00i1S60!%=/,61O6Q2AQ!s;&!%<7%62O6Q2D!s<'!%;/%63O6Q2G!s<'!%9w%64O6Q2J!s<'!%8_%65O6!%8x0RQ2IO3S66O2!sR'!s9%O6Q2>Q!tW+!tI'!t;'!t,'5!sNG!sF;!s>3!s6&!to&q!to07O2g00iRS68!tt1!sT0!u^'9O2Q!sO&!s9%!sO3!vE':!sO,!s9%!sO3!w+';!sO,!s9%!sO3!wk'<!sO,!s9%!sO,r!sA,!xV$O6Q1f!%I@&!%JV+Q1uQ!sm$!%J9:wQ!t]$!%Iy4!uE$!%Il-!v#$!%I_-6!%Pc0!%IR0|Q66O!%IH7O1eQ1~Q1<f0Q1!#Dx$<!tN$!uu+!%Hb$6=!s<1Uf6O3S6>!s<1Pf5O3S6?!s<1Vf4O3S6@!s<1Yf3O3S6A!s<1Rf2O3S6Bf0!#;u0pQ19f9!u8$9O1S6CO3O3i2R1lpB012R!u;&8!u;3!u-+!ty+!tl+!t_+!tR+6Bf!v;0f0O3!t,01!t,Y!uC/f9!sz22!szP!sq,!so43!soG!sf'!sd44!sd>!s[%!sY45!sY5f0!sN6!w[,f0!sC-3?!sC$!{V&9Q1r!|d$g00j4S6DQ!|\0!sH%v!%KH'f5O3O3Q!sM&!s5%!sM+x!%JQ'f4!sM/!s5%!sM+y!%IR'f3!sM/!s5%!sM+z!%HK'f2!sM/!s5%!sM+{!#6x'!y[%!sM'!s5%!sM&f8Q6C!uZ%US6E!%S8%!sD+0!sD$Q!s?%0!s?%!v~%iQ1}O1!s-$jO1O3e!v]$dQ1kO2O9Q1=!%X0'}O4g00k3S6Ff;f:!~d-SQ6=!~d/S6GQ1Q!y4'!#4>9?!#4>8@!#4>2A!#4>2B!#4>>!%b50!s$%S6Hf0O7!uB&!u1$!tF$6G!s/%g00lMS6Ig00m\S6J!u2%O2O1Q6H!si$4g00nkS6KQ1;!uA&!%[-2!#5++:!#@>$!v',L!t>'IQ!t'%!#5A'7O3O2O1S6M!vH>!#5Y'!$3m%!%Ze<!%Vy%!v\-!#5i'4!sA2!%Z_,3!t~1!vp42!vp7N!sM%!v+'!vx$=f<f0O!$Ot$Rf0!tx'!ur%LQ6MO3Q6NO3S6Og00oGS6P!sA+Q6NO4O6!sp&<f;Q6OO4Q6Ff=f<!w4?;!u41!w'68!w'%O3S6QQ1D!vn,7O3S6R!vo?6!vo=5!vo=4!voB!sD2S6S!z]-!ue,6Q!yN1DQ6R!zS%S!zS%Q!zN5!vF=<!vFD9!vF,T!tH3!vR+!vk&S6U!vV?7!vV=6!vV=5!vVB4!vV3V!zC6?f>!zC=TQ6UO3Q6VO3S6WQ!z>&TQ6UQ6V!z>->f=Q6W!w$>!w-==!w-D:!w-'!v}6!wJ-X!w#?8!w#=7!w#=6!w#5S6Y!w&0!%ni/S6Z!w$6@f?!w$=XQ6YO3Q6ZO3S6[!w$'XQ6YQ6Z!w$-?f>Q6[!~@%@f?!v|K>!v|D;!v|>!w@,!vs89!vs=8!vs=7!vs5O3S6\Q1Of6!s>'!~?-!ud,6\!|u1Of6!~>$!sr/!zA6!sT+7!}@%]!v--!wp1BfA!vw7!v}=@!v}D=!v}><!v}A;!v}=:!v}=9!v}9^f0O3!zC-6]Q6E!v<$]!#@l$!uw$Af@!uwQ?!uwD<!uw>;!uwA:!uw=9!uw=8!uw7Q6]!#?}%oeS6_!x^46^!y=,8!y=%`!%{5%!sR&CfB!v3KA!v3D>!v3>=!v3A<!v3=;!v3=:!y+9aO4S6b!uX'g010@S6cfBQ1aQ1bQ6aO1O1O2!v:,9!v:%dO4S6eO2!#[J$!vC,BfAQ6^O4!s5'Q6cfA!ss'^!ss'`O4O2S6f!vx46aQ6d!ze%1000g010]S6g!t$,Q6`O5f0O4Q6fQ1]Q6bQ6eg0120S6hQ1<Q1<Q6h!~4$:O1!s-+6h!#^}%!s/0!sT+!s/5!sf2!uV+LfK!xa/!%~~0S6i!yG/LQ6cfKQ37O2g012JS6jf6!&#J$!%QP&1eQ!$Eh$Q1QO3S6k!sd5!#o601!$O@-6l!x\'g013[S6mg014_S6nQ18f5!#5q$!t{$6mQ!s;%4!#6-0S6oO3S6p!u,7!$iY31!%NI/S6q!z&0V!#C+0S6r!s{E!&|j$!sv's!{=1!#Gm0S6t!svB!sy&!s/+4O1S6u!u%/!t5%v!|11!&/}16w!u,F!s/'!t,7x!|<$f0!&-21:!$4B$OO3S6yO!%Z,/O2i2S3svjpB012SO2i2T3loc!s5$TO2i2U5vjunk!s7$UO2i2V4line!s6$VO2i2W2pr!s4$WO2i2X2h!%z<$XO2i2Y2zs!s4$YO2i2Z3sc!sQ%ZO2f0!u^&EfD!#52JC!#52C@!#52=?!#52@>!#52<=!#52<<!#526!#42'FQ6cfE!#42%!u[JD!u[DA!u[>@!u[A?!u[=>!u[==!u[81!#7D0<!tF$4Q!#;#'GfF!ujKE!ujDB!uj>!v-+S6z!um9@!um=?!um=>!um5S6{!#=00HfG!uUEF!uUDC!uU>!uq+S6|O4S6}!tI'Q6cfG!#;#&|!wV&!uv8A!uv=@!uv=?!uv7~O4S70!#<l4GfFQ6z!{`+GQ6cfF!tk'z!yC'{O4O2S71!v\46|Q6~!#<l+Q!#<g$!s{%Q6{O5f1O4Q71Q1]Q6}Q70Q!#<b~!#<b'QfPQ!#<H0QQ6cf!%<~$Q!#<C-!#<--!sJ&6lO2Q!#;#0!s@'qO2Q!#:D0!s@'sO2Q!#9f0!s@'vO2Q!#8q0!s@'!#8F/!#814!#8&&!#7{&!#7r&!#7j&!#7d&!#7^&!#7X&!#7Q3JfI!{SEH!{SDE!{S>D!sB'!y`+KQ6cfJ!#6B6!tL7I!tLDF!tL>!th+!|[?D!|[=C!|[=B!|[5!#6'-LfK!uSEJ!uSDG!#32'72!uV6!ur&S73!#4t0MfL!tF?K!tFDH!tF,4O4S75!t#'Q6cfL!x'&74!#9&0!tg-!u-&S76O4S77!#3e4LfKQ72!y'+!#AS%!s~&2!s~&73!#3e$8!uM474Q76!#3e3!s{%Q73!#3e&8Q1]Q75Q77!#3e~!#3e+VfU!#3e1VQ6cfU!#3e@!sJ&!#3e5!s@'!#3e4!s@'!#3e4!s@'!#3e4!s@'!#3e~!#3e-OfN!zD?M!zDDJ!#3C3PQ6cfO!#3C0!t&7N!t&DK!~y2!{&5!tL'!~4-QfP!tD?O!tD1S79!tG6L!|%':!}j1RfQ!s|9P!s|3;O4S7<!s]'Q6cfQ!|H';!uD1!tE-M!tE'=O4S7>!}H5QfPQ79!w0+!#:&%!s~&9!}H':!}H%?!u'/!}H%;Q7=!}H4!s{%Q7:!}H'?!}H$<Q7>!}H~!}H-[fZ!}H2[Q6cfZ!}HA!sJ&!}H6!s@'!}H5!s@'!}H5!s@'!}H5!s@'!}H~!}H0TfS!yz9R!#:l1!xt'UQ6cfT!|~'!s`7S!s`2!z>;P!|\,KQ1d!#MWMT!~&DQO!#>A<P!#:h+@!#>>8!}l&!#>>6NO!#>>;!#4l1O3O3S7A!&[$$d!v\&WQ6cfV!&&;&!#Mr,M!}A%B!#dr%5f?g015ES7C!||$@O1!s-$AO1O2S7Dg015\S7EQ7@Q7A!#e9,!#7x%1aQ7D!t01L!w3@!w,7U!w,DR!vi,F!w06!wL&S7G!u|1XQ6cfW!ts$Cf0!y_1!wM-Q!wM=P!wM=O!wM5O1S7H!tw$!v--N!ti%I!w8+0Q!w3&F!w3&G!w3%JQ7EQ7FQ7G!w--!x7+Q7CQ7J!u:<P!u:=O!u:=N!u:7!u7&7B!x36!x,7V!sk1S7K!x06S!wi'L!wi1YQ6cfX!uV'!wl&!xP5!se&O1S7MO2!u|<R!u|=Q!u|=P!x89N!x83O!u8%O!x85K!x8&L!x8%P!x8$KQ7L!x8-!zK/!s%$P!ua9!{R'!wJ$!yd'7I!wS/!v}5TO3O2S7QO1!v{/ZQ6cfY!tA-C!#6K;X!uz21S7!&GG%!tr7!t=&S!wX%T!wX>S!wX=R!wX=Q!wX9U!wX3P!wX%V!wX-!&an%eQ1:Q7!%Lz$7Wg016hS7XQ!v@$6!z:9!v=?W!v=3Q7WO2Q!zK$!y?+7O!wk+7T!wL,!#<Y%!t5GY!wL5Y!uH0!xe2VO3S7Z!u[%[O2O2!wy'!wR8T!wR=S!wR=R!wR9\!wR3Q!wR%]!wR;S!tu%^Q7XQ!yP$6!zd=7R!ul?U!|0$!s$$Q7^O2Q!y/+7V!wH,[!wH,\Q6cf[!wHHZ!wH5_!tZ%f0O2S7`O2!ti4!|#-!wW$a!u`%b!to$!wS;U!wS=T!wS=S!wS9c!wS3R!wS%d!wS/Qg018<S7eQ1QQ!yL$6!z`=7YQ1u!ubA!wM0!x}'7]!wH,b!wH,]Q6cf\!wHH[!uY1S7fO1!tZ%!wC%!vn:V!vn=U!vn=T!vn5S7g!#;J'!vn+S!s7$!vk-DQ7e!s+$a!vf-!y~67_!vf&wO2Q!wn+7d!#AW:7f!#8+5XO!#A5'h!#745W!sE%S7i!#<J0^Q6cf]!#D3+!vV8W!vV=V!vV=U!vV7j!v?+A!xO&7h!#;_%i!#;_$kQ7EQ7hQ7i!vT-!y2-k!v<%g!#?`I\!yA3l!v[6Y!v<'m!v<1_Q6cf^!#DK-!vx5!sb&O1S7n!x%&!vc8X!vc=W!vc=V!vc7o!#?D4l!vc&m!vc%p!vc$lQ7m!vc-!xZ+!z3$p!uE9!y^'!#Ci'j!#?<@ZO3O2S7q!#?<0`Q6cf_!{L,!~#;^O!#6I3r!#?9<!t:&s!w4%t!w4?Y!w4=X!w4=W!w47u!#:L:q!#7j$vQ7XQ!uw$6!yM6!ut?]!ut3Q7vO2Q!y^+7o!#6#+t!v{,aQ6cf`!t,E_!v{5w!#;z>\O3S7x!uK%y!#>h&!w%=Z!w%=Y!w%=X!w%7z!w%;s!t\%{!w%$s!w%-!yw37r!uP?[O!#9},{!v|'u!v|,y!v|,bQ6cfa!v|E`!v|5|Q!#>:B!w%$}!uK%~!t_$!v}<[!v}=Z!v}=Y!v}680!#=y/Q!#=t%x!~y-!yi37w!#=qC!vr-!vm%z!vm,~!vm,cQ6cfb!vmEa!u/1S81O1S82!#=l+!vH=\!vH=[!vH=Z!vH5!#=S7}!vE-!y237|!#=P+!tn$80!#:5481!#655^!v\$1S83!#9h0dQ6cfc!#Z33!w>-!s`+4!t}+BQ7CQ82Q1bQ8!&@D$85Q7EQ81Q83!u5-!wR,85!t+:]!t+%!#8B@_O3O2S86!#8B0eQ6cfd!v;&!xU;c!|D487!#3m'!t]5_!uc'8!#3$986!|[$89Q7XQ!t`$6!vh3!t]?b!t]3Q89!x9'4!u{,!#3Z6`O3S8:O2O2!uy,fQ6cfe!tBBd!tB4!{E+!uw5`!wV'!}w5!tK$6!wC787!zU$!u=%8O!#m9,!to,1XO1S8;O2S8!$XS4!|k-!#9;1S8=!|x9^!|x=!#;,23S8>!#mt0gQ6cffQ!t]%?!tW9!#6n1S8@O4S8A!sh-Q8?!uP$bQ8@!#|A3!ty-_!ty=^!ty5BO4S8C!#nP4fQ8<Q8=!#h['f!tP$<!tP'=!tP&8>O4O2S8D!tw+8!$Nc&8@Q8B!#nS3!s~&Q8>O5f3O4Q8DQ1]Q8AQ8C!#nT~!#nT+pfo!#nT1pQ6cfo!%6e$8E!#nW;!sM&6lO2S8F!#nZ1!sC'qO2S8G!#n]1!sC'sO2S8H!#n`1!sC'vO2S8I!#nc1!sC'xO2S8J!#nf~!#nf'iQ6cfh!zl$!zi9!#3\2!y9'jQ6cQ6cfi!sb&!#nv1!sh-!#5}3!{4=b!{4=!#<B1!$+20k!t[&j!t[,VO1S8KO2S8!$'#4!t@-!tk2S8M!tM9!u}2S8N!~T1l!tP&k!tP%!tH%O!tB9!#631S8PO4S8Q!sp/8!#|h&8P!vN4!td-!u44RO4S8S!~?5kQ8LQ8M!x++!vO$8!$,5&8M!~?'N!~?%T!tZ+8O!~?'PQ8R!~?4!s~&Q8N!$N_%8T!~?$QQ8S!~?~!~?-uft!~?2uQ6cft!~?&U!~?<!sM&!~?%V!~?2!sC'!#ys4!s@'!#ys4!s@'!#ys4!s@'!#ys9S8W!~6tn!zN&m!zN,!zK9f!~>:o!sg%Q6cfn!sj/!~F2!sp-g!~FB!zv-!tC4g019RS8X!yG~!yG'xfw!yG2xQ6cfw!$$6@!sJ&!$$65!s@'!yA5!s@'!yA5!s@'!yA5!s@'!$$6~Z!wO'SfnO3S8YQ8X!w6}wfv!xs-!#Dj,u!z85!sZ+Q6cfv!wXA!sJ&!wX6!s@'!wX5!s@'!wX5!s@'!wX5!s@'!wXx!#HW2kO3S8ZO2S8[!w[$!wHhvfu!wH9t!wH=vQ6cfu!wH'!tu3qO3O2S8\!w^'!$X@,Q8\O!$]o$!ss4!wq6!s@'!wq5!s@'!wq5!s@'!wq5!s@'!wqpg019lS8]!ut'J!s/'PfjO3S8^!#O`$_!wv1!#:hY!wm8s!wm=uQ8U!wf6p!wf%`!wf8`!wf4uQ8V!tI&!$aj&Q!ug8oO3O!$%h%Q6o!tY$!#:ZR!t#1!%1$$JQ!vd$!vf$aQ!#8T/!v]Mtfs!v]9r!v]=tQ6cfs!{L;o!vd%b!vd8b!vd4!ss&!$ev+!vkBnO3S8c!vn+!sY?!vE+c!wG-!#G20!tU4!|a5!s@'!|a5!s@'!|a5!s@'!|a`!u@'VfiO3S8d!xQ:!xH;sfr!xH9q!xH=sQ6cfr!xH;n!xH%e!xH8e!xH4!ss&!xHLmO3S8f!xHQf!xHE!tU'!$kI1!v|,l!v-D!xj6!s@'!xj5!s@'!xjX!td'YfhO3S8gQ!#Cc>!tA+rfq!xY9p!uQ=rQ6cfq!xY;m!xY%h!xY8h!xY4!ss&!xYLlO3S8i!xYQi!xY9S8j!uM6!x\=k!#Oc2k!se7!$pn1!w],j!se3l!se7!y+5!s@'!y+P!tE'RfgO3S8m!#EH6!t0+qfp!xs9o!xs=qQ6cfp!#O[%n!xv6!|&$S8o!xv8o!xv4!sv&!#P+$p!xyHkO3S8q!xyQq!~TE!tX'qO2S8r!xy9j!v7D!#\|$s!xy9i!seEvO2S8!#@--!#O4,h!seExO2S8u!yFE!w|$OffO2S8vQ2h!sm&pfo!y$08Y!t?;pQ8EQ6jQ8[O1S8wO4S8x!x]4[!x]&S8y!s`0F!w{4_!x98a!wv5S8z!sq0G!wo08d!t~1S8{!sT0H!w^08g!sT3|!sT0I!wM08m!sT3}!sT0JQ6IQ8vO1O4S8~!v#1vO!$z<%90O2S91O2S92O2S93O2S94O2S95O2S96O2fKQ2hQ8xQ96Q6!%6&+6I!w1$!s6+!xe'8n!%:[+Q!'N|'1eQ19fnO2S97!'O--1aQ97O1S98!%u%$99!%q$B97Q9!'PE&98O2!'Np&EO<flO4S9:Q99Q3G!tA&oO2S9;O1S9<Q3IQ!'N`$9;O!uh$=!t5$!%lW$Q!&-v'bQ1:f!sF$>!%lQ+!%fi=g01;:S9!'PA$q!'2@$9@Q3rQ9@!%jN'!%ff>!uc':Q6c!'C9$2S9AQ9AO3!%d]$f0frO!',9$>!%cF-!s\,o!vD$SO1S9BO2Q8EO3!ws$!sC$pQ!s;$1:!#7o&f0!x,$hO1O4i2[1z!tV$[fK!x+%6!%dX$Q8wg01;]Q8[!#qc&ZO2S9CO2O6!y&$yQ95Q9C!s2$zQ94Q!wC%9<Q!vy9!voJQ!vj,s!u9$lO2O3S9D!vr$D!vrW6lO2S9EQ9E!vrSWO1S9FO2Q8F!vr2F!vr38!$7~&[f;Q8p!vh-2hQ8{Q93!v?{q!v?%G!v?$G!v?XqO2S9HQ9H!v?O8;O2S9IQ8G!v:1!s>%J!v=2k!v=+7Q8r!v=2|Q92!v=q9G!&OV$9K!v5$!vQ2sO2O3!vHTQ9H!&,H$9L!vV&!sn$!vPJQ9I!#m7$9MQ8H!vQ-Q9J!s?&N!vR2l!vR+2Q8s!vR2}Q91!vRrKQ5JO3!vO7v!vOZL!&Ma$!vL%v!vLPM!}8$YO1S9OO2Q8I!vQ0NQ!s<$!vN0!#@57!#@t3!vp&1Q8t!vp2~Q90!}[{x!}[%P!v{$P!}[XxO2S9QQ9Q!#4tRZO1S9RO2Q8J!#4t1R!#8h5!#Bj$h!$':,[fDQ8u!vK-7e!#C5%!%v;0!s$5i2\2R!&TE$\i2]2R!&nW$]!+>p<i2^3R5!t7%^!sS$^i2_2R!tX%_!s_?`4R4!s`&`i2a2R!&jZ$a!s+4`!s+Ai2b2R!'C2$b!s+Gi2c2R!#FH$ci2d2R!'Z6$d!tz?e1R!sc$!%=-$a!s+$e!+BF>!sR+`!sRNb!sRK!s+Qi2f2s!w/%fi2g2s!&7+$gi2h2s!&So$hi2i2s!wG%ii2j2s!'/v$ji2k2s!zr%ki2l1L!s1$!%rm$1i2m4!%@K'mi2n1A!s1$!%@0$Bo").
Qed.

(** c0 and the seed as target_run computes them from the config bytes (su's names; [zbyte_at] = DU/Sp/USpTac) *)
Definition t0_c0 (L : Z) (cfg : list byte) : Z := if L =? 0 then 0 else zbyte_at cfg 0.
Definition t0_seed (L : Z) (cfg : list byte) : Z := if L <? 2 then P_RNG_XOR else Z.lxor (zbyte_at cfg 1) P_RNG_XOR.

Lemma t0_c0_range : forall L cfg, 0 <= t0_c0 L cfg < 256.
Proof. intros. unfold t0_c0. destruct (L =? 0); [lia| apply zbyte_at_range]. Qed.

(** ** tr_T0: target_run's entry -> tramp_alloc_extend's entry (r2: cfgA in s6, L in s10) *)
Lemma tr_T0 : forall (Q : machine_state -> Prop) (psp lo cfgA L payA PL : Z) (cfg : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  AddrP.img_hi + 1328 <= psp -> psp <= 2^47 -> psp mod 16 = 0 -> stk psegs m lo psp -> lo + 1328 <= psp ->
  0 < cfgA -> cfgA + L < 2^64 -> 0 <= L -> 0 <= payA < 2^64 -> 0 <= PL < 2^64 ->
  u8ro psegs m cfgA cfg -> Z.of_nat (length cfg) = L -> (cfgA + L <= lo \/ psp <= cfgA) -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (scr : list byte) (zs : list Z) (hn pr : Z) (line vjunk loc : list byte) (y12 : word),
     length zs = 23%nat ->
     rw_cells psegs m' (psp - 1328) [CB 80 scr] ->
     rw_cells psegs m' (psp - 1328 + 80) (band_of (t0_band zs payA PL (t0_seed L cfg))) ->
     rw_cells psegs m' (psp - 1328 + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)] -> rw_cells psegs m' (psp - 1328 + 280) [CB 240 line] ->
     rw_cells psegs m' (psp - 1328 + 520) [CB 648 vjunk] -> rw_cells psegs m' (psp - 1328 + 1168) [CB 56 loc] ->
     rw_cells psegs m' (psp - 1328 + 1224) (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
     stk psegs m' lo (psp - 1328) -> u8ro psegs m' cfgA cfg ->
     munch [(psp - 1328, psp)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_T1_ENTRY) (Z_to_bv 64 (psp - 1328)) gp tp t0 t1 t2 (Z_to_bv 64 (t0_c0 L cfg)) (Z_to_bv 64 (Z.shiftr (t0_c0 L cfg) 2))
                        (Z_to_bv 64 (if L <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 PL) a4 a5 a6 a7
                        s2 s3 s4 s5 (Z_to_bv 64 cfgA) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6)
           F (Z_to_bv 64 P_AEF_EXTEND) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra (Z_to_bv 64 psp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 cfgA) (Z_to_bv 64 L) (Z_to_bv 64 payA) (Z_to_bv 64 PL) a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 P_TARGET_RUN) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros SP0 SPB SP16 ST LO CA0 CB0 LR PR PLR PB PLEN SEP MI K. unfold P_TARGET_RUN, P_AEF_EXTEND, P_T1_ENTRY in *.
  pose proof (munch_refl [(psp - 1328, psp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  (* addi sp,-1328 ; carve the frame and lay it out *)
  zstep. carve_frame 1328%nat ST.
  destruct (frame_recast m _ junk FR) as (scr & zs & hn & pr & line & vjunk & loc & svj & SC & BD & ZL & HN & LN & VJ & LC & SV & SVL). clear FR.
  do 14 (destruct svj as [|? svj]; [cbn in SVL; try lia|]); [| cbn in SVL; lia]. unfold zcells in SV. unfold band_of in BD.
  replace (psp + -1328 + 80) with (psp + -1248) in BD by lia. replace (psp + -1328 + 264) with (psp + -1064) in HN by lia.
  replace (psp + -1328 + 280) with (psp + -1048) in LN by lia. replace (psp + -1328 + 520) with (psp + -808) in VJ by lia.
  replace (psp + -1328 + 1168) with (psp + -160) in LC by lia. replace (psp + -1328 + 1224) with (psp + -104) in SV by lia.
  (* 13 saves ; sd a3,176 ; sd a2,168 ; mv s10,a1 ; auipc ; ld rng const ; sd 184 ; mv s6,a0 *)
  do 13 zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  assert (TAIL : forall (mA : word -> option byte) (c0v seed : Z) (y10 y11 y12 : word),
    c0v = t0_c0 L cfg -> seed = t0_seed L cfg ->
    rw_cells psegs mA (psp + -1248) (band_of (t0_band zs payA PL seed)) ->
    rw_cells psegs mA (psp + -104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegs mA lo (psp + -1328) -> u8ro psegs mA cfgA cfg -> munch [(psp - 1328, psp)] m mA -> wmono psegs m mA -> mem_inv psegs mA ->
    rw_cells psegs mA (psp + -1328) [CB 80 scr] -> rw_cells psegs mA (psp + -1064) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)] ->
    rw_cells psegs mA (psp + -1048) [CB 240 line] ->
    rw_cells psegs mA (psp + -808) [CB 648 vjunk] -> rw_cells psegs mA (psp + -160) [CB 56 loc] ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 (psp + -1328)) gp tp t0 t1 t2 (Z_to_bv 64 c0v) s1 y10 y11 y12 (Z_to_bv 64 PL) a4 a5 a6 a7
                       s2 s3 s4 s5 (Z_to_bv 64 cfgA) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x7c))) fc None mA (seg_rom psegs))).
  { intros mA c0v seed y10 y11 y12 -> -> BD1 SV1 ST1 PB1 MU1 WM1 MI1 SC1 HN1 LN1 VJ1 LC1.
    pose proof (t0_c0_range L cfg) as C0R.
    assert (KM : forall y12' : word,
      evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (psp + -1328)) gp tp t0 t1 t2 (Z_to_bv 64 (t0_c0 L cfg)) (Z_to_bv 64 (Z.shiftr (t0_c0 L cfg) 2))
                        (Z_to_bv 64 (if L <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12' (Z_to_bv 64 PL) a4 a5 a6 a7
                        s2 s3 s4 s5 (Z_to_bv 64 cfgA) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_tramp_alloc_extend) fc None mA (seg_rom psegs))).
    { intros y12'. replace (psp + -1328) with (psp - 1328) by lia.
      eapply (K mA scr zs hn pr line vjunk loc y12' ZL);
        [ replace (psp - 1328) with (psp + -1328) by lia; exact SC1
        | replace (psp - 1328 + 80) with (psp + -1248) by lia; exact BD1
        | replace (psp - 1328 + 264) with (psp + -1064) by lia; exact HN1
        | replace (psp - 1328 + 280) with (psp + -1048) by lia; exact LN1
        | replace (psp - 1328 + 520) with (psp + -808) by lia; exact VJ1
        | replace (psp - 1328 + 1168) with (psp + -160) by lia; exact LC1
        | replace (psp - 1328 + 1224) with (psp + -104) by lia; unfold saves_cells; exact SV1
        | replace (psp - 1328) with (psp + -1328) by lia; exact ST1| exact PB1| exact MU1| exact WM1| exact MI1]. }
    (* li a0,3 ; srli s1,c0,2 ; bltu L,3 *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec L 3) as [L3|L3].
    - br_t Br. clear Br. (* li a0,0 ; li a1,0 ; jal *) zstep. zstep. zstep. apply KM.
    - br_f Br. clear Br. (* addi a0,s6,2 ; addi a1,L,-2 ; j ; jal *) zstep. zstep. zstep. zstep.
      replace (L + -2) with (L - 2) by lia. apply KM. }
  (* beqz L *)
  zstep.
  destruct (Z.eq_dec L 0) as [L0|L0].
  - br_t Br. clear Br. (* +0x78: li s0,0 ; then +0x7c *) zstep.
    eapply (TAIL _ 0 P_RNG_XOR); [unfold t0_c0; rewrite (proj2 (Z.eqb_eq _ _) L0); reflexivity| unfold t0_seed; rewrite (proj2 (Z.ltb_lt L 2) ltac:(lia)); reflexivity
      | unfold band_of, t0_band, P_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact HN| exact LN| exact VJ| exact LC].
  - br_f Br. clear Br.
    (* lbu c0 *)
    destruct (nth_error_in cfg 0 ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegs _ cfgA cfg 0 b0 (wa (cfgA + 0)) PB NB0 ltac:(lia) eq_refl) as RD0.
    replace (wa (cfgA + 0)) with (wa cfgA) in RD0 by (f_equal; lia).
    zstep.
    (* li 1 ; beq L,1 *)
    zstep. zstep.
    destruct (Z.eq_dec L 1) as [L1|L1].
    + br_t Br. clear Br.
      eapply (TAIL _ (bv_unsigned b0) P_RNG_XOR); [unfold t0_c0; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity| unfold t0_seed; rewrite (proj2 (Z.ltb_lt L 2) ltac:(lia)); reflexivity
        | unfold band_of, t0_band, P_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact HN| exact LN| exact VJ| exact LC].
    + br_f Br. clear Br.
      (* lbu c1 ; ld const ; xor ; sd 184 ; j *)
      destruct (nth_error_in cfg 1 ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegs _ cfgA cfg 1 b1 (wa (cfgA + 1)) PB NB1 ltac:(lia) eq_refl) as RD1.
      zstep. zstep. zstep. zstep. zstep.
      eapply (TAIL _ (bv_unsigned b0) (Z.lxor (bv_unsigned b1) P_RNG_XOR));
        [unfold t0_c0; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity| unfold t0_seed; rewrite (proj2 (Z.ltb_ge L 2) ltac:(lia)), ZB1; reflexivity
        | unfold band_of, t0_band, P_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact HN| exact LN| exact VJ| exact LC].
Qed.

(* ===================================================================== *)
(** ** tr_T1: +0xa0 (tramp_alloc_extend's return) -> +0x1a0 (the repeat head) *)
(* ===================================================================== *)

(** the run inputs the band is a function of from here on (Tr2/PSpFrame.pconst): pay / pay_len / seed are band words 11 12 13 (tr_T0 wrote them) *)
Definition t1_k (c0 cfgA L : Z) (zs : list Z) : pconst := PCONST c0 cfgA L (nth 11 zs 0) (nth 12 zs 0) (nth 13 zs 0).

(** the common tail from +0xcc (after the [dsl_alloc_armed] test): s0 = c0 & 3, s1 = c0 >> 2, a1 = (c0>>2)&6, a2 = 1024, s8 = PDSL_STATICS;
    band word 14 (c0 & 3) already stored *)
Lemma tr_T1_tail : forall (Q : machine_state -> Prop) (SPF c0 cfgA L hn pr : Z) (zs : list Z) (stc : list cell)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> SPF mod 16 = 0 -> 0 <= c0 < 256 -> 0 <= cfgA < 2^64 -> 0 <= L < 2^64 ->
  nth 14 zs 0 = Z.land c0 3 ->
  rw_cells psegs m (SPF + 80) (band_of zs) ->
  rw_cells psegs m (SPF + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)] ->
  rw_cells psegs m PDSL_STATICS stc -> cells_size stc = 88%nat ->
  stdout_ptr_cells m -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
     rw_cells psegs m' (SPF + 80) (const_cells (t1_k c0 cfgA L zs) 0 (nth 17 zs 0)) ->
     rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 P_FNV_PRIME)] ->
     rw_cells psegs m' PDSL_STATICS stc ->
     stdout_ptr_cells m' ->
     munch [(SPF + 80, SPF + 280)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 (Z.land c0 3)) (Z_to_bv 64 0x4010) (Z_to_bv 64 0)
                y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 0x2010) x19
                (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfgA) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS)
                (Z_to_bv 64 L) (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_REPEAT_HEAD) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 (Z.land c0 3)) (Z_to_bv 64 (Z.shiftr c0 2)) x10 (Z_to_bv 64 (Z.land (Z.shiftr c0 2) 6)) (Z_to_bv 64 1024)
                       x13 x14 x15 x16 x17 x18 x19 x20 x21 (Z_to_bv 64 cfgA) x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 L) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xcc))) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP16 C0 CA LR Z14 BD HN ST STS SO MI K.
  pose proof (munch_refl [(SPF + 80, SPF + 280)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  destruct SO as [GOT SOP]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOT, SOP. unfold PDSL_STATICS, P_REPEAT_HEAD in *.
  unfold band_of in BD.
  (* sd 0,88 ; li a0,0 ; ld a3,192 ; addi ; sd 160 ; andi s1,1 ; sd 152 ; sll *)
  zstep. zstep. rewrite Z14 in BD. zstep. zstep. zstep. zstep. zstep. zstep.
  first [ rewrite (Z.mod_small (Z.land (Z.shiftr c0 2) 6) 64) by (pose proof (cfg_scale2_cases c0 C0) as CC; unfold cfg_scale2 in CC; lia)
        | replace (Z.land (Z.land (Z.shiftr c0 2) 6) 63) with (Z.land (Z.shiftr c0 2) 6)
            by (pose proof (cfg_scale2_cases c0 C0) as CC; unfold cfg_scale2 in CC; destruct CC as [E|[E|[E|E]]]; rewrite E; reflexivity) ].
  change (Z.shiftl 1024 (Z.land (Z.shiftr c0 2) 6)) with (cfg_step_max c0).
  (* sd 144 *)
  zstep.
  (* lui a1 ; lui a2 ; auipc a3 ; li s5 ; lui a4 a5 a6 ; addi s4 ; auipc a7 ; addi s7 ; lui t0 t1 ; auipc t2 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* addiw a1 ; sd 232 ; addiw ; sd 200 ; ld s9 basis ; slli ; addiw a4 ; sd 136 ; addiw s1 ; addiw s2 ; ld a3 GOT *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* addiw t0 ; sd 112 ; addiw a2 ; sd 248 ; addiw t1 ; sd 104 ; addi a2 ; sd 240 ; addi a1 prime ; sd 272 ; ld a1 stdout ; sd 96 ;
     addi a1 ihdr ; sd 224 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* li s11 ; sd s10,80 ; sd s6,208 ; sd s8,256 ; sd s1,128 ; sd s2,120 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [ | | exact ST| split; [exact GOT| exact SOP]| exact MU| exact WM| exact MI].
  - unfold const_cells, t1_k, cfg_repeats, cfg_terse, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP, P_IHDR, PDSL_STATICS, P_FMT_SHORT.
    cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. exact BD.
  - unfold P_FNV_PRIME. exact HN.
Qed.

(** the band with word 14 := c0 & 3 *)
Definition t1_band (zs : list Z) (c0 : Z) : list Z :=
  [nth 0 zs 0; nth 1 zs 0; nth 2 zs 0; nth 3 zs 0; nth 4 zs 0; nth 5 zs 0; nth 6 zs 0; nth 7 zs 0; nth 8 zs 0; nth 9 zs 0; nth 10 zs 0;
   nth 11 zs 0; nth 12 zs 0; nth 13 zs 0; Z.land c0 3; nth 15 zs 0; nth 16 zs 0; nth 17 zs 0; nth 18 zs 0; nth 19 zs 0; nth 20 zs 0; nth 21 zs 0;
   nth 22 zs 0].

Lemma tr_T1 : forall (Q : machine_state -> Prop) (SPF c0 cfgA L hn pr : Z) (zs : list Z) (armed far scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> SPF mod 16 = 0 -> 0 <= c0 < 256 -> 0 <= cfgA < 2^64 -> 0 <= L < 2^64 -> 0 <= armed < 256 -> 0 <= far < 256 ->
  length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
  rw_cells psegs m (SPF + 80) (band_of zs) ->
  rw_cells psegs m (SPF + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)] ->
  rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
  stdout_ptr_cells m -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
     rw_cells psegs m' (SPF + 80) (const_cells (t1_k c0 cfgA L zs) 0 (nth 17 zs 0)) ->
     rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 P_FNV_PRIME)] ->
     rw_cells psegs m' PDSL_STATICS (statics_cells (if armed =? 0 then armed else 0) (if armed =? 0 then far else 1) pad1 pad2 scin scout scdict scwin ihdr) ->
     stdout_ptr_cells m' ->
     munch [(SPF + 80, SPF + 280); (PDSL_STATICS, PDSL_STATICS + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 (Z.land c0 3)) (Z_to_bv 64 0x4010) (Z_to_bv 64 0)
                y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 0x2010) x19
                (Z_to_bv 64 (SPF + 712)) (Z_to_bv 64 1) (Z_to_bv 64 cfgA) (Z_to_bv 64 (SPF + 1096)) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS)
                (Z_to_bv 64 L) (Z_to_bv 64 255) x28 x29 x30 x31)
           F (Z_to_bv 64 P_REPEAT_HEAD) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 c0) (Z_to_bv 64 (Z.shiftr c0 2)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                       x20 x21 (Z_to_bv 64 cfgA) x23 x24 x25 (Z_to_bv 64 L) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_T1_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP16 C0 CA LR AR FR L1 L2 L3 BD HN ST SO MI K.
  pose proof (munch_refl [(SPF + 80, SPF + 280); (PDSL_STATICS, PDSL_STATICS + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof SO as [GOT SOP]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOT, SOP. unfold PDSL_STATICS, P_T1_ENTRY in *.
  unfold band_of in BD. unfold statics_cells in ST.
  (* auipc ; addi s8 ; lbu armed ; andi c0&3 ; sd 192 ; andi a1 ; li 1024 ; beqz armed *)
  zstep. zstep. zstep. cbv beta. rewrite (unsigned_lit8 armed) by lia. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eqb_spec armed 0) as [A0|A1].
  - br_t B. clear B. subst armed.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (tr_T1_tail Q SPF c0 cfgA L hn pr (t1_band zs c0) _ mx) end;
      [lia| lia| lia| lia| lia| lia| reflexivity| unfold band_of, t1_band; cbn [nth]; exact BD| exact HN| exact ST| reflexivity| split; assumption| exact MI|].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 BD' HN' ST' SO' MU' WM' MI'.
    eapply K; [unfold t1_k, t1_band in *; cbn [nth] in *; exact BD'| exact HN'| exact ST'| exact SO'| | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
    eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
  - br_f B. clear B.
    (* li a0,1 ; sb 0,0(s8) ; sb a0,4(s8) *)
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (tr_T1_tail Q SPF c0 cfgA L hn pr (t1_band zs c0) _ mx) end;
      [lia| lia| lia| lia| lia| lia| reflexivity| unfold band_of, t1_band; cbn [nth]; exact BD| exact HN| exact ST| reflexivity| split; assumption| exact MI|].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 BD' HN' ST' SO' MU' WM' MI'.
    replace (armed =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact A1).
    eapply K; [unfold t1_k, t1_band in *; cbn [nth] in *; exact BD'| exact HN'| exact ST'| exact SO'| | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
    eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
Qed.
