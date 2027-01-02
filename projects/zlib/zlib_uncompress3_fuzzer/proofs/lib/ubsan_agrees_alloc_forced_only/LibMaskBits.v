(* Written by the OSS-Fuzz proof collaborators. *)
(** * LibMaskBits — word-level arithmetic facts for the mallocng summaries.
    Image-independent; pure Z / bv lemmas:
      masks ([land] with 2^k-1 / with -4096 / with 126), shifts as mul/div,
      the packed-word field extractions, and the 32-bit mask test
      [lw mask; sllw 1 idx; and] = 0  <-  bit idx of mask clear. *)
From Stdlib Require Import ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec SeqExec StepTac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LibMaskBits () := KReplay.lz_vm "##N4I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!tS<9bits_inj'!sI<4land!u<=sub!sC<6moduloC!w:78eq_ind_r!wX29Datatypes4bool00C!sF<and!tJ=7testbit!x_82eq00K!s@;!x>=6shiftl!w:G!sk=3mul!sC=div!sC<>pow_pos_nonneg!uQ84True!{3>:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW2!wd<div_mod!y183no!|E>ad!zL==mod!v?$boun!sMBneg!sM25!uH$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!zk<list02I!v`5:ZM!s1';!tv%Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#4j?3!t6K2!vP<3nat!sEC1!vBN1!wbB1I!sFA!wV76VarMap1t!ug8!sD,!xf7!sD,!t$75Tauto8GFormula08I!voC7!sQ'0C!su;5eKind!u^=uni!t\?4kind!w:8!t|37!sJF4K!uHL1!zK>5PExpr!sI8!st13Op2!xs?!us$!sF=6option!|y8!tZ2!sIF3!sIE5!sIE4!xX<8B!vZ&!sH6!|/-CZ!sT$Checker_soundK!#<~@1!sxA=!sx0!sR6!{]&4f!zH5!#8L$5Fals!#:`>?!#<s$_mul_pow2!}0@!y-J!#AX<;lt_ge_cases!#?28or!#?23!vS32!v#+4Bool!s'$<andb_false_r!ucDspec_low!sO<<eq_decidable!ukI5!ss<4ones!#=276!#C=$!#<I<ones!t|+!~eF5C35stdpp7tactics<f_equal_help!t6=div!xl$_bits!v}6;!v}$true_rC89OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only;LibMaskBits<!#EA%_high!#E+73and!#D@=7!uC%s!sG<Bdiv_lt_upper!#@D$!~|E7!#=8=N02!t;<@!z1/high!sP<9land!sN$".
Open Scope Z_scope.

(* Here we WANT lia to see div/mod. *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

(* ------------------------------------------------------------------ *)
(** ** testbit toolbox                                                  *)
(* ------------------------------------------------------------------ *)

Lemma testbit_high : forall n a k, 0 <= n -> 0 <= a < 2^n -> n <= k -> Z.testbit a k = false.
Proof. intros. eapply Z_testbit_high; eauto. Qed.

Lemma testbit_pow2 : forall n k, 0 <= n -> 0 <= k -> Z.testbit (2^n) k = (n =? k).
Proof.
  intros n k Hn Hk. rewrite <- (Z.shiftl_1_l n), Z.shiftl_spec by lia.
  destruct (Z.eqb_spec n k) as [->|Hne].
  - rewrite Z.sub_diag. reflexivity.
  - destruct (Z.lt_ge_cases (k - n) 0) as [Hl|Hg].
    + apply Z.testbit_neg_r. lia.
    + rewrite Z.bits_above_log2; [reflexivity | lia |]. apply Z.log2_lt_pow2; [lia|].
      apply Z.lt_le_trans with (2^1)%Z; [simpl; lia|]. apply Z.pow_le_mono_r; lia.
Qed.

(** Adding a multiple of 2^32 does not change the low 32 bits. *)
Lemma testbit_add_high : forall a m k, 0 <= a < 2^32 -> 0 <= m -> 0 <= k < 32 ->
  Z.testbit (a + 2^32 * m) k = Z.testbit a k.
Proof.
  intros a m k Ha Hm Hk.
  rewrite <- (Z.lxor_spec a (2^32 * m) k) || idtac.
  assert (Hd : Z.land a (2^32 * m) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 32) as [Hl|Hg].
    - replace (2^32 * m) with (Z.shiftl m 32) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
      rewrite Z.shiftl_spec_low by lia. apply andb_false_r.
    - rewrite (testbit_high 32 a i) by lia. reflexivity. }
  rewrite (Z.add_nocarry_lxor a (2^32 * m) Hd). rewrite Z.lxor_spec.
  replace (2^32 * m) with (Z.shiftl m 32) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  rewrite Z.shiftl_spec_low by lia. apply xorb_false_r.
Qed.

Lemma testbit_add_high2 : forall a m k, 0 <= a < 2^32 -> 0 <= m -> 32 <= k ->
  Z.testbit (a + 2^32 * m) k = Z.testbit m (k - 32).
Proof.
  intros a m k Ha Hm Hk.
  assert (Hd : Z.land a (2^32 * m) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 32) as [Hl|Hg].
    - replace (2^32 * m) with (Z.shiftl m 32) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
      rewrite Z.shiftl_spec_low by lia. apply andb_false_r.
    - rewrite (testbit_high 32 a i) by lia. reflexivity. }
  rewrite (Z.add_nocarry_lxor a (2^32 * m) Hd). rewrite Z.lxor_spec.
  rewrite (testbit_high 32 a k) by lia.
  replace (2^32 * m) with (Z.shiftl m 32) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  rewrite Z.shiftl_spec_high by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Masks                                                            *)
(* ------------------------------------------------------------------ *)

Lemma land_ones_mod : forall x k, 0 <= x -> 0 <= k -> Z.land x (2^k - 1) = x mod 2^k.
Proof. intros x k Hx Hk. rewrite <- (Z.land_ones x k) by lia. unfold Z.ones. rewrite Z.shiftl_1_l. f_equal; lia. Qed.

(** [and] with 0xffff_ffff_ffff_f000 rounds a 64-bit value down to a page. *)
Lemma land_pagemask : forall x, 0 <= x < 2^64 -> Z.land x (2^64 - 4096) = x - x mod 4096.
Proof.
  ltac2:(KReplay.run1z (kr_t_LibMaskBits ()) [] "#$hIp%1p%2p%3p%4p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q18!s%4!sE$!s$'S1;O1S1<O2S1=O2S1>O2g004Dg004gS1?f1g005ES1@Q1=!sx:;!sx/O1S1AO2S1BO2Q1@!sf%bS1Cf1Q1AO2O2Q10Q!uE$6BS1Dg006`S1Eg007@S1Fg007^S1Gf3f1O2Q1GQ1Bf1!s^%Eg008?S1HQ1Ef0!sB$@f4Q1Cf4!t&&S1If2O2O3i201bpB0120g008YS1JQ!w%$93S1KQ1@Q16Q!vB-g009SS1L!s4$L!vD&S1M!uI'NO1S1OO2S1P!sZ$9O1O2S1Q!sg'!sO$S1RO2S1SO2Q1H!u]$BQ1SO3Q1D!s4$S!s+$HQ1EQ1FQ1Gf5f3!uZ$f0f3!uY%!uI$5Q1Cf5!uI+T!sC$3i211z!uI$1!sw%g00:8S1Ug00:US1Vf4!uK'!tU$WO2S1XQ1W!w9&!t`%Tf0O3!sl%g00;2S1Y!sY$!uR$ZQ15Q13Q1:O2S1[Q12!s4$!sB$\!sB'PO2pB1000!s+%S1]!sN'!s\$^g00;ZS1_g00<6S1`!t,%f1!tE$000i222Ha!tQ$2S1aQ1^Q1_!si'!t'/!sF$bg00<ZS1cf6!v/$!sO%f6O2S1d!s\'!z/$e!s4'Cf8!vZ&!tv/g00=KS1ff7!sn/7O2Q!s`,Vf9!s`6Q!vA&!|4$gQ!v6,!s7$h!v6'=!v63i!uQ'!uy%<!uy,!us'j!us1=!us3kg00><S1lf:!tf$g00>]S1m!x;'AQ13O3S1nO1S1o!s<%f;g00?6S1pQ1U!sI$Vf;!vA&qO2Q1C!s5&O2O3!v9+?SS1r!s?&!uG'!sY$sQ11!vw,<!s<&t!sL&t!vM0g00@:S1u!sM&!sH$!tq$2S1v!sn$!s7%Cf=!sn&w!wO&w!sL$!sn/aS1x!sM&Q1n!ug'Vf>!s9&3!u3-AGS1y!s@+!sS+Cf?!t5&zf?!sU'Q1V!s=&!sJ&@!s3,!u_&f!sZ${Q15fA!w[$!sw'@fB!#4C$Uf2!uo%3f@!sZ&C!uf$fD!sW$f=f1O1!yo$d!x|'|f?f2O1Q1|!sr$0!}w%Amg00BMS1}g00C9g00Ce!s@%DN!s-%E7!s-&X!#3|%g00F6S1~!s=%F_g00G>S20O1O2O3Q!s?$Q20O2O3g00G]!sX$HIS21Q1}O1!s<$HiS22!s5$g00II!sq%IgS23Q10f2O2f1Q!s2%3O2O4g00JES24Q10!sX$JcS25g00KGS26!s;'L2S27g00LQS28Q28g00M1S29Q25Q!sL&Q27Q!sB$Q29g00MQ!s?:N5S2:!sB;YS2;!u#%ODS2<!{o%O2S2=g00OgS2>Q!s<&3O2S2?!u5$PNS2@O7O6g00PnS2AQ28O1Q!t49Q!t/'QPS2B!sq$9O2S2CQ2>g00R3S2!#6~%RVS2E!w6$=Q!sP&!#93%2S2FO3!s;'8!s;+GO3O4Q!tZ$8Q!tUJS9S2!z@$2CQ2GO3Q2>Q!tE&FQ2=!sx-g00S\!sr,!u+$Ig00T>f0f2Q1J!#<3$U0S2J!{>&!s6$Pf!xd$Q2JO3dg00V!v_&f1O3O4S2Ki234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x!#9{$8!{s+Q1ng00V[!}]'HQ10f1Q!#4u&f3O2f!#4b,!}J,1!u0$1Uf!#4a$!sG'pB1126!s+$7!s+$8f0f8f7fHf=O4i297__arith!u$$9i2:6__sat3!s6$:i2;!s6%2!s6$;i2<2H5!u&$<i2=2H4!s2$=f1f0O2n20010!s#$12!s/&i2>1r!sc$>i2?1q!s1$?i2@2H!t2%@i2A2H!t-%Ai2B2H1!s2$Bi2C2H0!s2$Ci2D1H!s1$Di2E!ta%!sA%Ei2F!s6%!s]%F!tw%!u5'G!sB%4!s6$Gi2H!s6%5!s6$HQ1KQ1X!#>h$2Lg00W8!s6%Q!#3,%Q!~~,WaS2M!yh&!~a%!zo@Q2?g00X?S2N!}?'!t4$O!zd&Q2IQ2K!tU$!u~%!tq%5!#9\&!sS$Pf!u[%9S2QO3O6!x]'IQ2L!#B/+KQ1Vf5!#@q%RO!#@v'!#B>&6f4O!#B3$Sf4!#B?%f0!s1$!#A:+XfS2Rf!tG%g00YKS2SQ15!s8&!td$R!#B}%!s?%4!s?/4!|U'!tA&7f5!tA+5!#CZ'!tw$7!tw,!sA$3f0Q15f5!su&D!}B%YeS2T!sv$!s|-9f7O2S2Uf0!sw/9!sw-7!uJ+0S2V!st%Q!so22UQ2TO2!#D0'0g00ZEQ1Gf8f6O2O1!t%,8!t%$S2W!t+%6O2S2Xg00ZeS2YQ!s=$f6Q1f!sO+Z!#;N%8!v8&3!s>&!#Ac'Vf:!s9&\!#A_12]Q1ZQ1]Q1aQ1b!#BL&!xu$^Q1[Q2P!#?x&!se$_!sc1`!#BD0R!#BD32!#E9&2[!#B</2bQ1c!#?p&2c!u6&=O!#D?-z!ty3dQ1gQ1iQ1jQ1kQ1lf@!td&eQ!#Bu+W!#Bu$2fO1S2g!#4y%A!#4y&WQ1VfA!s]$O2Q1C!s2+!#4h&S2hQ1r!s=&S2iQ2_!#Bc/B!s?&jO2Q15Q2j!sf&!sd'kQ1u!sK+l!vZ$W!#;S%m!#Bd&WQ1CfC!sJ&n!wz%2n!#Bd/S2oQ1x!sK+pQ2f!#Be+D!s<&q!#Bh,S2rQ1y!sA+s!sW-CfE!s<&tfE!sV,uQ1V!s@+v!sP&F!s6&w!s6$lfG!wh&xQ!#Fa'HQ!#F\-H!#E[%Q1C!s2+!t2,yQ1r!s=&S2zQ!#FO1I!s?&{!vj&{!sf&!sd'|Q1u!sK+}Q!#FE1J!s?&~!v_&~!v_130Q1x!sK'31!#FF/K!s<&!#FI-S33Q1y!sA+4!#FJ/L!s<&5fL!sV,6Q1V!s@+7!sP&M!s6&!#<J$!#FS&NO2S39Q15fNQ1=O2S3:Q15fM!~?%M!sL&PO2S3;Q15fQ!sL&<fD!#FK'!sI$5!uV,=fJf2O1Q!~D'f>!sB,>g00[Nf>f7!#67%!x$$>f7O3S3?Q1mQ3?O1O2S3@eS3AQ3@Q10!#9t2!#E[%!sM$B!#9t+!#E#7!#:3ACg00\4S3CQ!#:$'S3D!#Ba'3DO8!#:8:!#@T$!vl$5f!#:m$Q15f1!s0$!#3Z,6f0fT!w/%E!#:\$i2I3H1!#=6$Ii2J!#<r$7!s6$J!#=F$i2K3H1!#4[$Ki2L2H9!s2$L!#?@>M2r!#;f$Mi2N2q!s2%Ni2O2H8!s2$Oi2P2H!t7%Pi2Q2H6!s2$Q!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$!uJ%!#?M/!s+$G!s+$Hi2R!uU%!t8%R!s+$JS3FO4O6!#;X%6O2S3GQ2YQ1Q!#99$!sE%i2S2Hl!un$Sf0O!zr%R!#<9$DQ1E!se$QQ1@f6!#8h$3HO2Q!#;-'1GQ2WQ!s:$!#;61!s^+7!s^$O2!#;E-Q2Rf6Q1<!#=p'!s3&12Q1<f6!#>1,7!s?/7O!#>10:!#;;$!t8'8!tp&I!#><&2\Q!s3$!#>-%8!sr&J!yg$Q!ss&0g00\[Q1OO1S3JQ1QO3g00]9Q10Q3J!#@g,Gf0Q1@f;!t4&K!#I+%!#@]']UQ1OQ1@f!#<2%3LQ1ff<!#6S$3!~F'!uj$!#=2,>!#9:/!}z'N!#=//2^Q2`Q2aQ!#<$$A!#3m%OQ1{!#;y,CfC!#6B/!sr'P!#<$2!#8v%3QQ!#;j'E!#;j+2vO2Q2t!#7p,3RQ1r!#8|&3S!#;\/2w!#7f%w!#;R03TQ1u!#9H&3UQ!#;G1G!s?&V!xJ%3V!#7f1WQ1x!sK+X!#;G/H!s<&Y!#7f/ZQ1y!sA+[!#;G/I!s<&\fI!sV,]Q1V!s@+^!sP&J!s6&_!#;G%!#8^&`!#;G+L!#;G+37O2Q35!vG/aQ1r!#8d'b!#;9/3!zi$5Q3!#^a0S3cQ1u!#90'd!#;/2N!s?&e!vG&e!vG2fQ1x!sK+g!#;//O!s<&h!vG0iQ1y!sA+j!#;//P!s<&kfP!sV,lQ1V!s@+m!sP&Q!s6&n!#;//!{[$oQ15fR!#:a%p!#>1,@fQ!{~&qO2S3r!v'$qQ1O!~y$Q!sj&TO2S3sQ15fU!sj&t!#;M%!#;:'3>Q!#:T;!#:JcQ3C!#MR&<O2S3u!#MR'!#V0&!s}WOQ2NQ2C!#;D'v!su'g00^<S3w!szV?!sz$H!u,&2OO3S3x!t0+y!sdA3x!u_-OO2S3z!#Wq&7O8!#=#L!#7B&R!#>h${!x^0!#M7$S3|!{`&|!x[&!#4M-!#=U'XfOfRO!t;%9!s+$Ii2T7!#Sm$!#<U$T!#;5$!#=G$!#=AB!sR$M!s+$N!s+$O!s+$P!s+$!#<{^!#<i/!s+$!#<_%i2U!#<u$!#>G$Ui2V!s6%!uE%V!s+$TO3Q1Qf0O!#=B$D!#9S'!#:b%9!vR&}!#9T%!#P^&J!#QO2=f;O2S3~!#QO'Vf=!#4m$40Q3KO2S41!#<]'!#=C&f<f:O2S4!#=D+f0Q!sN8Q1pQ3L!t[%43!#=u-!tA$!#Q}+^`!x|$!s\%O1!s,&f:Q43!#<X&E!xY%!sA&O2Q3MQ!#;$=3OQ!#:R13QQ3RQ3SQ3TQ3UQ3WQ3XQ3ZQ3[Q3]Q!#7e$!#7[$3`Q3aQ3bQ3cQ3dQ3fQ3gQ3iQ3jQ3lQ!#4n$!#4d'3oQ3p!#7~%Q!ug$q!#@:$3fQQ3sQ!#4%\!#3jA2>Q2D!}=&2O!#a|'!}'F!tz$0Q1pQ1@!#G7'R!#9y%!|W&O!#Ft$!|S&!z4%!zl'!|H~!|H^!s+$U!s+$!|4'8!{:&!#Au$Q3LO2S44g00_=f<Q1RQ3LQ2Q!y`~!y`V3r!yNc!#9R8!#8}+Q3y!#7BG2Q1Rf0O2S4!#`k'@!#ML%S46!#MQ3XfRO!#d<$!yK~!yK~!yK'5O6Q1FQ42Q2JO2g00_dQ42O1!#Lt%Q!y]&7f0O6i2W2H!#jS$Wi2X3Hl!#jD$X!#Lt'<!#J|$!#`^5f0Q47O2Q44!#681!#a,2T!sN$!#Lf,1J!sM%!#7Z';!#7Z%8Q3}!u%$`CS49Q1OQ!s9$!#TE4!#g6PQ2NQ!#=q'!#f~<\!#fs&g00ao!yI'q!#=N$1qQ1P!tj$bJf;Q1AQ1f!u-+:!#C>%;!#LE-40!#KJ14;!#L>>!#xW$S4<!sr&@O!#a@-CfB!#LE64=!#LE2!#^n%4>!#LE+D!#LE,!#|q%!#Lk$!#I',4?Q1r!#M&&4@!#LL0!#|]%2t!#LL04AQ1u!#M$&4B!#LL/!#M$$2Q2!#|I0S4CQ1x!#M$&4D!#LB/!#LX$!#Hv-4EQ1y!#Lp&4F!#L?/!#LU$fH!sS,GQ3YQ10Q3\!sI$l!#^9&4H!#L$+K!#L$,!#`B%!#LN$!v&/IQ1r!#Le&4J!#L/05!#CM%5!#L/04KQ1u!#Lc&4L!#L//!#Lc$2Q38!v&2MQ1x!#Lc&4N!#K}/!#L;$!v&0OQ1y!#LS&4P!#Kz/!#L8$fO!sS,QQ3h!v&$kQ!#Kc-QO2S4RQ3<Q3ofP!s;&SO2S4SQ15fT!#K4$4T!#K4~!#K42?!#J504U!#86'4U!#86BS4V!uV$4!uA&1O2S4W!#8#-S4Xf0fY!#am$!#8&~!#8&~!#8&&!#5_c3CQ2=!#5_Cs!#uT'4YO4g00bk!#5I%PQ4YQ4:Q!#4y=4<Q!#4D14>Q4?Q4@Q4AQ4BQ4CQ4DQ4EQ4FQ!}j24HQ4IQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ!{85!{-%!#Sn$!#kR$PO2S4ZO2fPQ4SQ!{+~!{+6CQ3Cg00cWS4[!s7$!#Pd$:O2S4\g00d:S4]!$?S$!#Fh&S4^!$&aG!#T?&!$'p&!t/%4\Q4]Q1N!sw$!$'[-!#ANC>!#gd$4Z!#A93Yf4!#A9~!#A9~!#A914!zd~!zdW2!#dD%P!#g-%!za~!za;3u!#6g1_!z<I3zQ2NQ!#YL'!#HIJ<!#HI$`!ur&!#H?5WfNO2S4a!sd$!z/~!z/~!z/'6O6Q1Gf;f9O2Q49Q1<f;f9!#F6gu!#7UCh!#7U&!{Z~!{ZW!#Ox%!{S{!#6<-!sH:!#?1+!#b;94UQ4^!#`{K>Q4W!#B&+2O2Q15f2Q1=!#`^;Yf4f5!#`^0!yH%!yl'!#?`~!#?`o!#6M~!#6MW<fP!yp|!#5p+4_!y0G!#5<%<f1!#5;0Q!#53~!#53~!#532i2Y3Hg!#Ur$Yf0O1!t{+10211000!s'$i2Z1o!s\$ZQ2Xg00dXS4b!$6n'2ZQ!$6'1!yZ/2cQ!$4N12eQ2hQ2iQ2kQ2lQ2oQ2pQ2rQ2sQ2uQ!$1$$!$0v$2xQ2yQ2zQ2|Q2}Q30Q31Q33Q34Q36Q!$,q$!$,g'39Q3!#T`&MO2fMQ3;Q!$,?'!yZ54VQ4Xf0fTfS!#AT5!$%~%!x>~!x>G!$%SA!s+$!$%I&4c!wP~!wPZR!wPH1!#aobv!~+H5Q3{!}}0!$/v&!s+$!xe~!xe~JS4dO5O6Q3GQ4b!$-~'4cQ!s>%i2[2Hg!u?$[!~?=!sq$Z!$_m$6i2\2Ex!s9$\Q1B!s9%]2Em!s9$]Q1GQ1?f3Q1BO2f!$UP$eB!s6$f1O3O6i2^2Hk!tA$^i2_1!s1%_O3i2`2Hx!s4$`i2a1!s1%ao").
Qed.

(* ------------------------------------------------------------------ *)
(** ** Packed meta word fields                                          *)
(* ------------------------------------------------------------------ *)

(** slli 52 ; srli 58  =  bits 6..11. *)
Lemma sc_extract : forall W, 0 <= W < 2^64 ->
  Z.shiftr ((Z.shiftl W 52) mod 2^64) 58 = (W / 64) mod 64.
Proof.
  intros W HW. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  replace (2^64) with (2^12 * 2^52) by reflexivity.
  rewrite Z.mul_mod_distr_r by lia.
  replace (2^58) with (2^6 * 2^52) by reflexivity.
  rewrite Z.div_mul_cancel_r by lia.
  change (2^12) with 4096. change (2^6) with 64. lia.
Qed.

(** srli 5 ; andi 126  =  2 * sizeclass. *)
Lemma sc2_extract : forall W, 0 <= W -> Z.land (Z.shiftr W 5) 126 = 2 * ((W / 64) mod 64).
Proof.
  intros W HW. rewrite Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec.
  replace (2 * ((W / 64) mod 64)) with (Z.shiftl ((W / 2^6) mod 2^6) 1)
    by (rewrite Z.shiftl_mul_pow2 by lia; change (2^6) with 64; lia).
  assert (E126 : 126 = Z.shiftl (Z.ones 6) 1) by reflexivity. rewrite E126.
  destruct (Z.lt_ge_cases k 1) as [Hl|Hg].
  - rewrite !Z.shiftl_spec_low by lia. apply andb_false_r.
  - rewrite !Z.shiftl_spec_high by lia.
    destruct (Z.lt_ge_cases (k - 1) 6) as [Hl6|Hg6].
    + rewrite Z.ones_spec_low, andb_true_r by lia.
      rewrite <- Z.land_ones by lia. rewrite Z.land_spec, Z.ones_spec_low, andb_true_r by lia.
      rewrite !Z.div_pow2_bits by lia. f_equal. lia.
    + rewrite Z.ones_spec_high, andb_false_r by lia.
      rewrite <- Z.land_ones by lia. rewrite Z.land_spec, Z.ones_spec_high, andb_false_r by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** ** The 32-bit mask test: lw mask ; li 1 ; sllw by idx ; and  =  0      *)
(* ------------------------------------------------------------------ *)

(** unsigned value of a sign-extended 32-bit quantity *)
Lemma swrap32_cases : forall a, 0 <= a < 2^32 ->
  (a < 2^31 /\ bv_swrap 32 a = a) \/ (2^31 <= a /\ bv_swrap 32 a = a - 2^32).
Proof.
  intros a Ha. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31). change (bv_modulus 32) with (2^32).
  destruct (Z.lt_ge_cases a (2^31)) as [Hl|Hg].
  - left. split; [lia|]. rewrite Z.mod_small by lia. lia.
  - right. split; [lia|]. rewrite <- (Z.mod_unique (a + 2^31) (2^32) 1 (a + 2^31 - 2^32)); lia.
Qed.

Lemma u_lw_lo : forall a, 0 <= a < 2^31 -> bv_unsigned (v_lw (Z_to_bv 64 a)) = a.
Proof.
  intros a Ha. unfold v_lw. rewrite (u_Z2bv a) by lia.
  destruct (swrap32_cases a ltac:(lia)) as [[_ E]|[? _]]; [|lia]. rewrite E. apply u_Z2bv; lia.
Qed.

Lemma u_lw_hi : forall a, 2^31 <= a < 2^32 -> bv_unsigned (v_lw (Z_to_bv 64 a)) = a + 2^32 * (2^32 - 1).
Proof.
  intros a Ha. unfold v_lw. rewrite (u_Z2bv a) by lia.
  destruct (swrap32_cases a ltac:(lia)) as [[? _]|[_ E]]; [lia|]. rewrite E.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite <- (Z.mod_unique (a - 2^32) (2^64) (-1) (a + 2^32 * (2^32 - 1))); lia.
Qed.

Lemma u_sllw1 : forall idx, 0 <= idx <= 31 ->
  bv_unsigned (v_sllw (Z_to_bv 64 1) (Z_to_bv 64 idx)) =
  if idx =? 31 then 2^31 + 2^32 * (2^32 - 1) else 2^idx.
Proof.
  intros idx Hi. unfold v_sllw. rewrite (u_Z2bv 1), (u_Z2bv idx) by lia. rewrite Z.mod_small by lia.
  rewrite Z.shiftl_1_l.
  assert (Hp : 0 < 2^idx <= 2^31).
  { split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]. }
  destruct (Z.eqb_spec idx 31) as [->|Hne].
  - destruct (swrap32_cases (2^31) ltac:(simpl; lia)) as [[? _]|[_ E]]; [simpl in *; lia|]. rewrite E.
    rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
    rewrite <- (Z.mod_unique (2^31 - 2^32) (2^64) (-1) (2^31 + 2^32 * (2^32 - 1))); lia.
  - assert (2^idx < 2^31) by (apply Z.pow_lt_mono_r; lia).
    destruct (swrap32_cases (2^idx) ltac:(lia)) as [[_ E]|[? _]]; [|lia]. rewrite E. apply u_Z2bv; lia.
Qed.

Lemma land_pow2_testbit : forall a n, 0 <= a -> 0 <= n ->
  Z.land a (2^n) = 0 <-> Z.testbit a n = false.
Proof.
  intros a n Ha Hn. split.
  - intros H. apply (f_equal (fun z => Z.testbit z n)) in H.
    rewrite Z.land_spec, Z.bits_0, testbit_pow2, Z.eqb_refl, andb_true_r in H by lia. exact H.
  - intros H. apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0, testbit_pow2 by lia.
    destruct (Z.eqb_spec n k) as [<-|Hne]; [rewrite H; reflexivity | apply andb_false_r].
Qed.

(** THE bridge: if bit [idx] of the 32-bit mask is clear, the machine test
    computes 0. *)
Lemma mask_test_clear : forall mask idx,
  0 <= mask < 2^32 -> 0 <= idx <= 31 -> Z.testbit mask idx = false ->
  v_and (v_lw (Z_to_bv 64 mask)) (v_sllw (Z_to_bv 64 1) (Z_to_bv 64 idx)) = Z_to_bv 64 0.
Proof.
  intros mask idx Hm Hi Hb. unfold v_and. f_equal.
  rewrite u_sllw1 by lia.
  apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eqb_spec idx 31) as [->|Hne].
  - (* idx = 31: bit 31 clear means mask < 2^31, so the loaded value is small *)
    assert (Hlo : mask < 2^31).
    { destruct (Z.lt_ge_cases mask (2^31)) as [|Hge]; [assumption|]. exfalso.
      assert (Ht : Z.testbit mask 31 = true); [|congruence].
      apply Z.testbit_true; [lia|].
      assert (E : mask / 2^31 = 1) by (symmetry; apply Z.div_unique with (r := mask - 2^31); lia). rewrite E. reflexivity. }
    rewrite u_lw_lo by lia.
    destruct (Z.lt_ge_cases k 31) as [Hl|Hg].
    + replace (Z.testbit (2^31 + 2^32 * (2^32 - 1)) k) with false; [apply andb_false_r|].
      symmetry. replace (2^31 + 2^32 * (2^32 - 1)) with (Z.shiftl (2^33 - 1) 31) by reflexivity.
      apply Z.shiftl_spec_low. lia.
    + rewrite (testbit_high 31 mask k) by lia. reflexivity.
  - assert (Hp : 0 < 2^idx < 2^31) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
    rewrite testbit_pow2 by lia.
    destruct (Z.eqb_spec idx k) as [<-|Hnk]; [|apply andb_false_r].
    rewrite andb_true_r.
    destruct (Z.lt_ge_cases mask (2^31)) as [Hlo|Hhi].
    + rewrite u_lw_lo by lia. exact Hb.
    + rewrite u_lw_hi by lia. rewrite testbit_add_high by lia. exact Hb.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Small word arithmetic in [Z_to_bv 64 z] form                      *)
(* ------------------------------------------------------------------ *)

Lemma v_andi_Z : forall x m, 0 <= x < 2^64 -> 0 <= m < 2^64 ->
  v_andi (Z_to_bv 64 x) m = Z_to_bv 64 (Z.land x m).
Proof. intros x m Hx Hm. unfold v_andi. rewrite u_Z2bv by lia. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma v_and_Z : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 ->
  v_and (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (Z.land x y).
Proof. intros. unfold v_and. rewrite !u_Z2bv by lia. reflexivity. Qed.

Lemma v_slli_Z : forall x k, 0 <= x -> 0 <= k -> x * 2^k < 2^64 ->
  v_slli (Z_to_bv 64 x) k = Z_to_bv 64 (x * 2^k).
Proof.
  intros x k Hx Hk Hb. unfold v_slli. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk).
  rewrite u_Z2bv by nia. rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma v_srli_Z : forall x k, 0 <= x < 2^64 -> 0 <= k ->
  v_srli (Z_to_bv 64 x) k = Z_to_bv 64 (x / 2^k).
Proof. intros x k Hx Hk. unfold v_srli. rewrite u_Z2bv by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma v_mul_Z : forall x y, 0 <= x -> 0 <= y -> x < 2^64 -> y < 2^64 ->
  v_mul (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x * y).
Proof. intros. unfold v_mul. rewrite !u_Z2bv by lia. reflexivity. Qed.

Lemma v_add_ZZ : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 ->
  v_add (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x + y).
Proof. intros. unfold v_add. rewrite !u_Z2bv by lia. reflexivity. Qed.

Lemma v_sub_ZZ : forall x y, 0 <= y <= x -> x < 2^64 ->
  v_sub (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x - y).
Proof. intros. unfold v_sub. rewrite !u_Z2bv by lia. reflexivity. Qed.

Lemma c_ltu_Z : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 ->
  c_ltu (Z_to_bv 64 x) (Z_to_bv 64 y) = (x <? y).
Proof. intros. unfold c_ltu, bv_ltu. rewrite !u_Z2bv by lia. reflexivity. Qed.

(** Z_to_bv 64 absorbs multiples of 2^64 (for "negative literal" immediates). *)
Lemma Z_to_bv_mod64 : forall z, Z_to_bv 64 z = Z_to_bv 64 (z mod 2^64).
Proof. intros z. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite Z.mod_mod by lia. reflexivity. Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
