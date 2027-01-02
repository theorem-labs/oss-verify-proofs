(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees Deflate
  OverlayFBS OverlayRace OverlayCmp OverlayFlush DeflateInv DeflInvTally.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BoundArith () := KReplay.lz_vm "##KoI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`<3pow!sa@2!sD=8positive!sKI3!sKG1C!uu78eq_ind_r!u>=div!sC=add!sC=mulC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface6wrap64!t=<6shift!u?=7div_pos!sG<>pow_pos_nonneg!y&>t!ya84True!yb>:pow!t&&K!sf19Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%!vm$!{=4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<6option02!wk<8B!sl&C!z\@CZ!sT$Checker_soundK!|>72eq01!xb=bool00K!sFA1I!t$;0!ttA=!tt0C!{l<4find!|Q@!xOJ5!~v<Bdiv_lt_upper_bound!t^69SatDivModCZ_div!#3P%!#4[B7div_mod!#8L73not!#6N<modulo!sF<=mod_pos!u$&!sM@neg!sM25!uK$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!|@E7!#<o=N02!sgE!#35F7!xnI!zh95False!zk8!x_0!vc$!x_/!|`83and!#?y=!z#%e_low!z#+!#=S;sub!#:DA!v^7!#:D:2!vCD5Psatz06!sOK5!sOK7!sOK!#6^<3nat!sEC1!t5K4!z5>3Pol01!#De?3!w<N1!#4g?!#9iE!sIF4!#Cim9!#Ci$_i!zV=?!#Cl$_!#CS$w2!tLg:Bound!t6$9cb_budget!t#g7Deflate?compress!t7$_m".
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition cdiv8 (v : Z) : Z := (v + 7) / 8.

Lemma cdiv8_mul : forall k v, cdiv8 (8 * k + v) = k + cdiv8 v.
Proof. intros. unfold cdiv8. replace (8 * k + v + 7) with (v + 7 + k * 8) by lia. rewrite Z.div_add by lia. lia. Qed.

Lemma cdiv8_add_le : forall a b, 0 <= b -> cdiv8 (a + b) <= cdiv8 a + cdiv8 b.
Proof.
  intros a b Hb. unfold cdiv8.
  set (q := (a + 7) / 8). set (p := (b + 7) / 8).
  pose proof (Z.div_mod (a + 7) 8 ltac:(lia)) as E1. pose proof (Z.mod_pos_bound (a + 7) 8 ltac:(lia)) as B1.
  pose proof (Z.div_mod (b + 7) 8 ltac:(lia)) as E2. pose proof (Z.mod_pos_bound (b + 7) 8 ltac:(lia)) as B2.
  fold q in E1. fold p in E2.
  enough ((a + b + 7) / 8 < q + p + 1) by lia. apply Z.div_lt_upper_bound; lia.
Qed.

Lemma cdiv8_mono : forall a b, a <= b -> cdiv8 a <= cdiv8 b.
Proof. intros. unfold cdiv8. apply Z.div_le_mono; lia. Qed.

Lemma cdiv8_0 : cdiv8 0 = 0. Proof. reflexivity. Qed.
Lemma cdiv8_le : forall v, 0 <= v -> 0 <= cdiv8 v /\ 8 * cdiv8 v < v + 8 /\ v <= 8 * cdiv8 v.
Proof.
  intros v Hv. unfold cdiv8. pose proof (Z.div_mod (v + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (v + 7) 8 ltac:(lia)).
  pose proof (Z.div_pos (v + 7) 8 ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma cdiv8_small : forall v, 0 <= v <= 8 -> cdiv8 v <= 1.
Proof. intros v Hv. unfold cdiv8. enough ((v + 7) / 8 < 2) by lia. apply Z.div_lt_upper_bound; lia. Qed.
Lemma cdiv8_3 : forall v, 0 <= v -> cdiv8 (v + 3) <= cdiv8 v + 1.
Proof. intros v Hv. pose proof (cdiv8_add_le v 3 ltac:(lia)). change (cdiv8 3) with 1 in H. lia. Qed.

(* [comment removed for export] *)
Lemma lenb_cdiv8 : forall x, 0 <= x -> Z.shiftr (x + 3 + 7) 3 = cdiv8 (x + 3).
Proof. intros x Hx. rewrite Z.shiftr_div_pow2 by lia. unfold cdiv8. change (2 ^ 3) with 8. f_equal. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition cb_budget (n : Z) : Z := n + 11 + 5 * (n / 16383).

Lemma cb_budget_le : forall n, 0 <= n <= 2 ^ 26 -> cb_budget n <= compressBound_m n.
Proof.
  ltac2:(KReplay.run1z (kr_t_BoundArith ()) [] "#&iOp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g000NS11g000iS12g001ES13f0O2S14Q12f0g001cS15g002@S16g002^S17g003CS18O1O1S19Q16Q!s;%hS1:Q17Q1:Q!sD';O1S1<O1S1=O1S1>O2S1?O2S1@O2g004MS1AQ!t]$4kS1Bf1Q15Q!sz'Q!se%CO1S1DO2S1EO2Q10Q!t}$5HS1FQ1Ff2!sS$:Q!tJ&!tG&GO1S1HO1S1I!t8$5eS1J!sP$!s@$KQ1B!s`0!s%D!s~&LO1!s$7S1MO1S1NO2O2O2S1Og006BS1PQ!ts$!s%%f2f0!t[$7TS1Q!tM&7Q!sz%S1RO2O2Q!s?+:Q1C!s?%SO2S1TO!s=%!vk$UO2O1O2i201zpB0120Q!vf$Q!va/RO2S1V!vQ'Q1OQ!t]3!u{&E!u&%Wf0O2Q!t7%!t/&!t&<S!tz%!t#8W!s}&VO2O!uh$!su2g0084S1Xf1!uw'!s%k!wj&Y!w\,Z!s1,[O1S1\O1S1]O1S1^O1S1_O!x<8O1S1`g008US1a!uf$!zw$bg009=S1cQ13Q19O2S1d!uw$3!sG$Q!s?&?O2pB1000!s+%S1e!sK'!sY$fg009YS1gg00:5S1h!t/%f1O3pB0000i212Ha!vJ$1S1iQ1fQ1g!si'!t'/!sF$jp-0!|P%:YS1kg00;9S1lO1g00;eS1mQ!s3&<ES1nQ10f1O2S1og00<cS1pQ10!sE$=AS1qg00=eS1r!s;'>PS1sg00>oS1tQ1tg00?OS1ug00?oS1vQ!sQ&Q1sQ!sG$Q!sB$@SS1w!sB:A7S1x!u#%AbS1y!y[$3O2S1zg00BES1{g00BlS1|!sA$8O2S1}O4g00COS1~O7S!yY$CoS21!t27f3O6S22O7g00DSS23Q1tO1Q20O8g00E5!sZ,uO2S24g00EWf0f2g00FIS25g00FcS26g00GCS27!}i$GcS28Q!s;$H=f0f2O2Q27O3dg00Hi!u;%f1O3O4S29i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!xa$5i264__p!s4%6S2:!xO%Q11Q14f1O2!xy%!x5$2;!x{-5!s+$6S2<f0Q12f4!yD$S2=f4f3O3i277__arith!tE$7i286__sat0!s6$8i29!s6%1!s6$9Q1bQ1eQ1iQ1jQ1k!y^$Q!yf,IHS2>!vh&!y\%Q!xc9Q!x^$Q!xN$IfS2?Q!xd&`O2S2@O4Q!xD%AQ24Q29!vS%!vG%!v>%!|g'!sV$Bf!t}%7S2C!u-%!t|%O4!|1'Bf1!sR$!w~$JMS2Df2Q1`!#6S&!#3'$2Eg00K9S2F!sC$O2S2G!vw&2!w%'!s>&H!t#,4!t#&!~>02I!vH/g00KjS2Jf5!se&Kg00LKS2LQ28!um%Q13O3S2MO1S2N!s<%f6Q1FQ1J!sD$Bf6!u7,LdS2O!s7+O3!tC'Pg00MDS2Q!sB&S2RQ2B!y<$!t|$2Of7!s?&S!#4J$2S!u40S2Tg00MkS2U!sP+V!w1$!to$2S2W!st$!s7$2Of8!sJ&X!v=%2X!sL$!st,Yg00NRS2Z!sP+[Q2M!uk'Bf9!s<$!ur$!sY'\g00O8S2]!sC&S2^!sY,2Of:!s<&_f:!s[,!v?$!s@'a!sP&;!s6&b!s6$Ci2:1r!y-$:i2;1q!s1$;i2<2H!yj%<i2=2H!y|%=i2>2H!{[%>i2?2H!yx%?i2@1H!s1$@i2A7!|&$26!s7$Ai2B!s7&7!s7$Bi2C!s7&!zO%CQ2GQ!y11Q2KQ2PQ2RQ2TQ2VQ2YQ2[Q2\Q2^Q2`Q!uC&bQ10!~Q'!}'1Q1o!|y,q!|y9!#797Q22!}RB}Q1{g00O^S2c!s7$!}X%9O2S2dg00PAS2eQ1=O1O3S2f!}j+gO7S2hQ!#6c&!t3C2?g00P_S2i!ua$@!t6&2EO2S2jO3!s~&O8!~i;!#5y$!#5q$!#5n'f1Q1@O2S2kQ1cf1!|U&2E!}`0!#5v'f!#@C$3f=O2S2lf=f<O!t+%!x8%:!yC%!y=%!y7%!y1%!y'%!x~%!xs%!xh%!x]%O5!|9$B!#3U'm!tP$Q2Ff!#3O&n!tG&3O2Q!#3\-5!}N0!{N'o!yQ1J!~F+pQ!#3<'7!#3</!}|%O2Q2S!#30-qQ2Q!~@+r!#3'0X!~y&X!~y2sQ2U!}~+tQ!~i2!}d'u!~i&u!~i2vQ2Z!sK+w!~1-a!~]0xQ2]!~$+y!sM-bf;!sL,zQ1B!~>+{!~N&<!s6&!#>b$!|8X!ziDQ2j!zN&!{FL1{Q2d!{'J!sY$cf!{d%Q12f1!|~$!zo/f0f2f;O2!z\5i2D2H4!s2$D!zh@!zb0!s+$@!wy$m!t;$Q2Jf3Q1NQ2nQ!z/3pQ2qQ2rQ2sQ2tQ2vQ2wQ2xQ2yQ2zQ!wO&|!wB7!#>T1g00QBS2}!wLV!#43$NO2S2~g00QfS30Q1z!w#'6!#>o;!#9k%N!#<X$31g00RMS3!v{&!#?$&!vo/!vc@!~M73!}9&3!}9'NQ1B!vk$!}9%O!s2+O3Q2Qf4Q1Ng00RjS33!s3$!#CO'4O2S3!#@L'NO2S35!#=[+6!s9&6!~~1Q2Ff5!sl/5O2Q!s^+!~k%!s^$7O2S38!sa3!#3R$!sa&6O2S39!#4A/8!#4A5!#4>2!#=g%!#4;':!#4;+2aO2Q2_!#44+Q2Q!~H&!#4-0b!#4-%b!t>0Q2U!~P&!#4$0|!#3v%|!#3v/Q2Z!~n&!#?V/=!#3%$3:!#3z,Q2]!s>&!#?N/>!sQ&;f>!sP+1B!s=+<!sM&?!s6&=!s6$Jf@!wF%2LQ31O1S3>!v#&A!y%0A!wO&?!y+%!s5'@!v;1!s=%!#Fh&!sH$A!#CS/B!s<&B!sL%3!s6%!vP/B!si,!{_$2S3C!v['NQ2OfC!si&D!ve%3D!ve4!sH%Q31!ve,D!s|&!vb0D!sN22OfE!t'&EfE!vb/!s='F!sM&F!s6&G!#3@E!#JnBQ2?Q2~!#?r&3H!~m<3A!#JS'3Ii2E2r!s5%Ei2F2q!s2%Fi2G2H!#CB$Gi2H2H!~~%Hi2I2H!#C|$Ii2J2H5!s2$J!s+$!#6{$!#3JYi2K!#Da%!u'%Ki2L!s7%3!tb%LO3!xr0!#3=$S3J!xr&J!xr&!#?'%!wn$0Q36!#Se$S[Q38!xW$7!#Lj&\O1S3KO1S3LO2Q1Xf7!y1$5!wc&!#3:&MO2!{1&0Q3MO3S3NeS3OQ3NQ33f8!sL&P!#3E%8O2S3QQ!#4c-:!sI&R!#@c13SQ2Ff9!sD&T!sg&9O2S3U!#4l/;!sI&V!sg3WQ2F!#>r&3X!sg&:O2S3Y!#4o/!#>_%3Z!sg3[!#4u2!#3-&\!#4x+>!#4x+3<O2Q3;!#B-,3]Q2Q!~z+^!#4~/3=!w`&=!#4~/S3_Q2U!#3F'`!#B-2@!s?&a!}O&a!#B-03bQ2Z!sK+c!#5</A!s<&d!#B8-3eQ2]!sA+f!#5B/B!s<&gfB!sV,hQ1B!s@+!#Hj$OfC!s6&j!#5E%!~S%S3kQ!#5@'E!#5@+3FO2Q3E!vG/lQ2Q!~_+mQ!#5#-3G!vG&G!{%&!sZ'nQ2U!#3''oQ!#4p1!sT%S3p!vG&p!vG2qQ2Z!sK+r!#4v/H!|-&!vD-sQ2]!s>&S3t!#4|/I!s<&ufI!sV,vQ1B!s@+w!sP&!}:%S3!#4B$!uV&fDO2S3yQ1c!vT+z!s@&LO2fF!s2&FO2S3{Q1c!u&+|Q2:Q!#Z_&PQ1?O2fPfO!#Kg&i2M3H10pB012Mi2N2H9!s2$Nf1f0O2n20010!s#$12!s/&i2O2r!#R;$O!s+$F!s+$G!s+$!#R<$I!s+$!#5#-E!s+$!#5#S!s+$K!s+$Li2P5heq_!#T5$PQ!#3E%PQ3SQ3TQ3WQ3XQ!}D23\Q3]Q3^Q3_Q3`Q3bQ3cQ3eQ3fQ3hQ!zW%!zM%3kQ3lQ3mQ3nQ3oQ3qQ3rQ3sQ3tQ3vQ!wc%!wY+3yQ3zQ3AfFQ3{Q3|Q3I!v`%!vZC!u1$!vT~!vT5!s+$PS3}O4Q2D!#7E$!#jC%:Q1[!#hk%3~Q3}!vp~!vpJ1cfL!~\'~O2S40!{B$!w&$!#Wh[!#VLOQ!#VG%~!#JJ%!tU%1!#VGX!#V=&40!#ND0!#V51P!}I1!y`~!y`f!#W<$37!v8$!#>#+!#=Y%42!#>#'1Q42O3S43eS44Q43Q33!#=>%Q!#=1-!#_Q$!sb$5!#KW4!#>5$Q3Y!#=b/<!sW&!#L05!#I[%!vw%;O2S47!#=\+3:!#KF@>!t<&!#:'&?!#HE/?!tD&8!#HE$!s5'9!#HE0!s=%Q!#H:1!#IO$S4:O2S4;Q1cQ4!uQ%!#H=-!#It%!#:@-3@!#:6%@!#H$3!#IV%!#:0-!#H~&!#H$/B!sN23DfC!#Gv-!#Hp%!x5%D!s3,JfE!vj%!#@S'F!#[b/F!#?w%!#HR%!#gs/Q2Q!s:&!#gh2G!#>A$4<!#=D$4<!#@e/Q2U!sH&!#@_2H!s^&=!v-%4=!v-4!sH%!#@Y/I!s[&>!v12I!sQ2!#<c$!sQ$?fJ!v;/!s=%!sJ&K!sJ&@Q!#=/-EO2S4AQ1c!#@#%Q12f9Q3LO2f!#ln&!#@%$!#>o'!#\Ky41!#\KU!#5<%LO2!#\SR!~^$12f1!sd$S4B!|h+!#\V$=fIO!#\V%i2Q3H1!#t-$Q!#55$!#5/MN!s+$!#55:!#5/-!#]OR!#5//!s+$@O4Q11Q2;Q4BO2g00T6S4Cf8Q16Q1]O1S4Dg00TbS4EQ!$++%YO1S4F!#rB$6!#rk$2S4GQ!#5K$!vO&B!#Ki&4H!#5w'3Q4HO3S4IeS4JQ4IQ33!#LU&4K!#5I/!#b}$!s?$L!#KD14M!#5L%!sD$NQ47!#6$/=!s?&O!s]3PQ2F!#LA&4Q!zf&<O2S4R!#6-,<!s]3S!#612!#KH%4T!#3,+@!#3,/!#K'%4UO2Q3a!#IC,4VQ2Q!sE+W!#3/2!#K2%4!#gv%4!#gv14YQ2U!sK+Z!#35/3g!#63%g!#IC04[Q2Z!#K[&4\!#31/!#Ka$!#IC-4]Q2]!#Ky&4!#sM0D!s<$fD!sS,_Q!#X$$!sS$`Q!#Wh'!s6$!#q=$J!#KL&4b!#9Y+G!#9Y/!#L&&Q3p!vH/cQ2Q!#IG&4d!#9R2!#K6%4e!vH&e!sk&!sd'fQ2U!sK+g!#9U0!#k6%3!#k614hQ2Z!#K_&4i!#9[/!#Ke$!vH0jQ2]!#K}&4k!#Le/K!s<$fK!sS,lQ1B!s=&S4m!sM&L!s6&n!#6Y%!#L2$!vN'o!t}$3Q4DO2S4pf!z^&fHO2S4qQ1c!ty+r!#[Hf!#5j$!t;%s!#[S&4t!#[S;4p!#[S'4u!#CDNi2R2q!#M`$R!s+$!#CJF!#5k$!#MZ[S5heq_!#z^$S!s+$P!#4Y%!#43$4KQ4MQ4NQ4PQ4QQ!~P24TQ4VQ4WQ4YQ4ZQ4[Q4\Q4]Q4^Q4_Q!{_%!{U%4bQ4cQ4dQ4fQ4gQ4hQ4iQ4jQ4kQ4lQ!xg%!x]/4o!xC$JQ4DQ!#6[$4FfH!#6S-O2fNO2fHQ4qQ4r!#J,&!s%&g00U?S4vQ1lg00U_S4wg00VKS4!$29%W4S4y!s1&]S4z!s]$6Q1_O1S4{O2g00XFS4|!sI%XoS4}Q!s%-g00YNS4~O1O1S50O1S5!s0$2O1S53O2S54O3Q!t;'YmS55!s1%ZVS5!#^}%[7S57!t@$O2S58Q!t;$Q52O2S59!sd'Q!s_$Q!sE,!sS$:!sE+!s<%4}Q!tZ$2S5;Q!uN$Q!uI&NO2S5<!sM'~O2S5=O3!s$'g00[US5>O2!|7'O3S5?!$0S,\AS5@!tG$!#@u$nQ10f!uW$Af2!|\'O4f1!sG04O2S5Bf4!sG,O4!#@aC!s=93H!#@N+v!#ABUzQ1{Q!$7Q%GO2S5C!#AM'!$7D86O6S5D!#A0$!tG'!#BcV!tA%YO2S5EQ30Q!tG-!s}e!$?2%2S5FQ30g00\_S5GQ10!#Qg,}O3Q5E!#Qa'S5H!tHD!w#\5F!uS'!sS@5FQ1{Q!$'e'O7S5I!#EuH!uM%4sg00]BS5J!s:,!#7E%FO2!ui%!#w{%!#BZ'5KO3O3!ts0O8!s$%!#FY@i2T4__x!$DC$Ti2U4__x3!s4$Ui2V4__x!sP%V!#U</!s%+!#=-$34f!#R#'S5!$6b%f3f4O3S5M!#D&'!#>5&f2O2f4O2O3S5N!sf%Q2=O2S5O!#5g54!#5g1!#S91!s+2!#Vi&T!s+$U!s+$V!#V{+c!#lQ%S5Pf5fKfRfLf:fIfNfQO!vC%!#W2T!#:f~!#:f,!s+$!#:]%O5Q12Q4GQ1Bf8Q4DO2O2Q4Cf9Q4{Q4Ef3!y2/Q!#WY+!#H`%5R!#H`'2Q5RO3S5SeS5TQ5S!#I4+!#Hf%5U!sR+4Q5UO3S5VeS5WQ5VQ33!#HU&5X!#HU/2O!#HU%!#Gs15Y!#HR%!sZ$ZQ4R!#I1/>!sZ8[Q2F!#mw&5\Q2l!#nb/?!#GK/!sZ']!#I'0Ff@!#@k$5^!#A~%@O2S5_!sm&!sA%`!s{,B!s9&a!s~3bQ2JfA!sD&cQ!$?6'4DQ13O3S5dO1S5e!vO&B!{Y&4DQ5a!#V5$!t$%!#Fh,5fQ2Q!t?+gQ4p!#Fh/C!s?&h!#Fh$5h!sf&!sd'iQ2U!sK+jQ1c!tY&2S5k!#Fs%4D!#I6$!sJ%l!#F}$5l!#F}05mQ2Z!sK+nQ5d!#F}+E!s<&o!#G$-5pQ2]!sA+q!sW,2OfF!s<&rfF!sV,sQ1B!s@+t!sP&G!s6&u!s6$J!#XB&5v!#Mr+I!#Mr+4>!vc%!#Ws$!vc/wQ2Q!#XJ&5x!#Mo/4?!#JC%!y@1S5yQ2U!#XS&5z!#Me/4!#\r%4!#\r0S5{Q2Z!#Xc&5|!#Me/L!#Me35}Q2]!s>&S5~!#Me/M!#Me$M!sS+6!sk$!s=%S61!sM&N!s6&!#]6&O!|I%63!#Me+P!#Me/P!|Q&Q2O!s2+!t2,4Q2Q!s=&S65!#Ml2Q!s?&6!vO%66!}E0S67Q2U!sK+8!#s]2R!s?&9!vY%69!vY16:Q2Z!sK+;!#Mv/S!s<$!vY/6<Q2]!s>&S6=!#Mv/T!s<$fT!sS,>Q1B!s=&S6?!sM&U!s6&!#]Q0OO2S6AQ1c!vi+B!#N$&{O2S6Cf!#Up&QO2S6DQ1c!u'+E!#N$m!t;$!#=B&S6G!#N$;6C!#N$'6Hi2W3H1!#k8$Wi2X3H1!#=5$X!#tj>Y2r!sz%Yi2Z2q!s2%Zi2[3H1!t5%[i2\3H1!s@%\!s+$Q!s+$M!s+$!#\}$!#;4~!#;43i2]!$'L%!#P;$]!s+$!#N|&!#:I$!#9{$5XQ5YQ5ZQ5[Q5\Q!#8I15^Q5bQ5cQ5fQ5gQ5iQ5jQ5mQ5nQ5pQ5qQ5sQ!#4<$!#42$5vQ5wQ5xQ5yQ5zQ5{Q5|Q5}Q5~Q60Q!}N%!}D%63Q64Q65Q67Q68Q6:Q6;Q6<Q6=Q6>Q!zE%!z;+6AQ6B!#@k&{Q4EfQ!#@c/WO2fQQ6DQ6E!#BA2!#Kq+Q!#Kl-5Af2Q5BO4f!zE+!#KF~!#KFK;O2S6I!#GP&!#K'e!#Jx$!sy,!srB!#IxD!#H]P6FQ!#HX$1}Q!#H5[!#H,$!#G}$!#Gu>5LQ5MQ5NQ!#G0+!yC$4!#G$k5Pf5fTf[fUf:fQfWfZ!#Fv/W!#3TB!sR$Y!s+$Z!s+$[!s+$!#3:~!#3:K!s+$!#3//!#GN$5QQ1Bf9Q4{O2O2Q1Xf:Q4D!#Fh%3!#G2+3Q3RO3S6JeS6KQ6J!sH'V!sH+5Q3VO3S6LeS6MQ6LQ33!#FL&6N!#FL/!$@_$!#FL46O!#FL%!sZ$PQ2l!sZ,48!sS3QQ2F!$5<&6R!#:7%>O2S6S!#G'+4U!s]3T!#F|2A!#9g%U!si&A!#=:$!#;<'VQ!#Fy'C!vE&!sx1WQ2F!#E{&6!$8@&BO2Q!#G\-!#Dl%6Y!sd3ZQ2J!#E{&6[Q!#GF'D!#GF+6YO2Q5l!#@;-\Q2Q!sz+]!#G?2!#EP%6^!#@;%^!#G?06_Q2U!sK+`Q!#G4-5r!#G&%r!#@11aQ2Z!#Ey&6b!#G&/!#F#%6c!#@4/dQ2]!sA+e!#G&/H!s<&ffH!sV,gQ1B!s@+h!sP&I!s6&!#W{$JfJ!w[&j!#J},{!#J}$6kO1S6l!v]&K!v]'{Q1BfK!{F'2O!s2+!tH,mQ2Q!s=&S6nQ6C!vk0L!s?&o!vk&o!xs0S6pQ2U!sK+q!ve$!t`$2S6r!vv'{!#FU$!sJ%s!#D3%s!w$2tQ2Z!sK+uQ6k!w$,N!s<$!v}0vQ2]!s>&S6w!sT,2OfO!s<&x!$+s$!sV%yQ1B!s@+z!sP&P!s6&!$S3$JfQ!|]&|!#K%+R!#qu/R!#JF%!#FS%!#K006}Q2Q!s=&S6~!#qy2!$f\$S70!vg%70!#K:071Q2U!sK+!#~03T!s?&3!v\%73!v\174Q2Z!sK+5!#KD/U!#KD376Q2]!s>&S77!#KD/V!s<&8fV!sV,9Q1B!s@+:!sP&W!s6&;!v\&X!#4h$7<!#KG+Y!#KG/Y!#5L%Q2O!s2+!t2,=Q2Q!s=&S7>!#KG2Z!s?&!#Np%7?!#6@/S7@Q2U!sK+A!#KG2[!s?&B!v\&B!v\2CQ2Z!sK+D!#KG/\!s<$!v\0EQ2]!s>&S7F!#KG/]!s<&Gf]!sV,HQ1B!s@+I!sP&^!s6&!#?#$!#KJ&XO2S7KQ1c!vl+L!s@&`O2fZ!s2&ZO2S7MQ1c!u&+N!$?~-d!$?~$dfcO!$?~'^3H2!$?~$^i2_3H1!$@#$_!#J;>`2r!sf%`i2a2q!s2%ai2b3H1!$NG$bi2c3H1!$NH$ci2d3H1!$NI$d!s+$W!s+$X!s+$!#>X~!#>Xci2e!#Jr%!#C%$e!s+$!#Jr&!#>1$!#=m$6NQ6OQ6PQ6QQ6RQ!#<?16UQ6WQ6XQ6ZQ6[Q6\Q6]Q6_Q6`Q6aQ6bQ6dQ6eQ6gQ!#82$!#8$$6jQ6mQ6nQ6pQ6qQ6tQ6uQ6vQ6wQ6yQ!#4]$!#4S$6|Q6}Q6~Q71Q72Q74Q75Q76Q77Q79Q!}Q%!}G%7<Q7=Q7>Q7@Q7AQ7CQ7DQ7EQ7FQ7HQ!zE%!z;+7KQ7LQ4pfZQ7MQ7NQ!#w`%^!y;C!v?$`!s+$a!s+$b!s+$c!s+$!xr~!xrw!s+$!xg0O!$zR,:!#?'%Q1Xf;Q4{!#D0%45!#d2,45O3S7OeS7PQ7O!sH'6!sH+6Q46O3S7QeS7RQ7QQ33!#Cv&7S!#Cv09!#A_17T!#Cv%!sS$UQ6S!#dM/@!#5e/!sZ'VQ2F!$,j&7W!#3C%?O2S7X!$-U,d!s]3Y!{91!{3$2F!#D,%S7!#44&CO2S7[Q!#DP-E!sI&\!sy3]!$QW$!sD%^Q!#@6'E!#@6+7\!#8h$E!#@/27_!$Q^$!sc%`!#@/2F!s?&a!#8h%a!#@/07b!$Qh$!sK%cQ!#?|1G!s?&d!#8h%d!#8h1e!$Qh$!sK%f!#?|/H!s<&g!#8k/h!$Qk$!sA%i!#@#/I!s<$!$Qh,7jQ1B!s=&S7k!sM&!#Ck%7l!s6$JfK!#D3$7m!#GD+L!#GD+1BfL!sG&n!v_%!s5'o!vb/pQ2Q!s@+q!#GX2M!s?&r!vb&r!#GX07sQ2U!sK+tQ!#gf1N!s?&!$/e%7!$/e17vQ2Z!sK+w!#Gb/O!s<$!v_0xQ2]!s>&S7y!#G_/P!s<$fP!sS,zQ1B!s=&S7!$t'&Q!s6&|!v_&!#Bq%7}!#C]+S!#C]/!%&W&Q70!vR/~Q2Q!#Bp&80!#CV/!#Bf$cQ73!#CL081Q2U!#Bf&8!#CL3!#BQ%8!#CL%8!#CL184Q2Z!sK+!#CL,7!$jC-S86Q2]!#Bm&8!#CE,7;fW!sL,8Q1B!#C'&89!v:&!$8G$S8!#CK$J!#BO&8;!#C;+Z!#C;/!#B2$O2Q7?!v:-8<Q2Q!#BN&8=!#C4/!#BD$cQ7!$iy0S8>Q2U!#@@&8?!#C&2!#B/%8!#j~%8!#j~18AQ2Z!sK+B!#BT+7I!v:0CQ2]!#BK&8!#CQ,7Jf^!sL,EQ1B!#Ba&8!$ir&_!s6&!$ir$!#Bq&YO2S8HQ1c!vJ+I!s@&aO2f[!s2&[O2S8JQ1c!tq+K!#Bq-e!#Bq$efdO!$QN-!#<N~!#<N~!#<NiQ!#;n$!#;R$7SQ7TQ7UQ7VQ7WQ!#9|77ZQ7]Q7^Q7_Q7`Q7bQ7cQ7eQ7fQ7hQ7iQ7jQ!#6F$!#6<$7mQ7pQ7qQ7sQ7tQ7vQ7wQ7xQ7yQ7zQ!#37$!#3,$7}Q7~Q80Q81Q82Q84Q85Q86Q87Q88Q!|M%!|C%8;Q8<Q8=Q8>Q8?Q8AQ8BQ8CQ8DQ8EQ!yc%!yY+8HQ8IQ6Cf[Q8JQ8KQ6H!#B7~!#B7~!#B7z;!#=F%!%KL&!%L/,<Q1Bf<!#BW'!s2$!sR%3ZO!%K=$S8L!s\$2!sY&=Q1IO2Q1JQ1Kf7O!%Kh%!w4$0!#Bo&L!#`C,4LO3S8MeS8NQ8M!sH'O!sH+7Q4OO3S8OeS8PQ8OQ33!#Bd&8Q!#Bd%4!%C++000S8R!#BU%!sK$SQ7X!#C1+3!%J[28T!$#i$!#7<$UQ5_!#Bx,i!sS3V!#`L2!#^x$Q7[!#_T+5o!s\1Q2F!#BX%Q3y!#C4/F!#A`/!sT'J!#^Y%!#?T+F!$$:,tO2Q5r!$WB2!sV$!#?:-5u!#8R$5u!#?0/!$W8$!t+%!#?&,6f!#8B$6fQ!$W-4!sT%!#>r,I!#>r2!$W'$!sN1!#A~$DO2S8W!$W'2!se%!sJ$K!s3,J!#]\%!#Es+M!#_'/M!z:'6s!uu1!s?%!#Em2!#]2%8!$N0%8X!w30Q2U!#]l&!#Eg-6x!v#&x!v#4!#]R$!#EW/!#]U$!v#2P!sN2!#AF$!tY$YfQ!v#/!s=%!sJ&R!s3,J!#A&%!#Ad+T!#Ad/T!#Ad'3!v#1!s?%!#A^/!#@x$cQ8!#A^0Q2U!#],&!#AX-78!uu%78!uu4!#@|$!#@y+89!un2W!sG3:fX!ud/!#A/$!ud&Y!s3,J!#@T%!#A6+[!#A6/[!#A6'B!ud1!s?%!#A0/!#@J$cQ8!#NM0Q2U!#\5&!#A&-7G!ud&G!ud4!#@N$!#@K+8F!ud2^!sG3Gf_!ud/!#@Y$!ud&`!s3+11Q!#[~$!uj&!#65'b!#65-\!#6m$!#7/,bfGO2f@O2f9O!%[5%2f\!#A1%\O2S8ZQ1c!u,&p-0!s%/!tF$!s%=4vQ1lQ4w!$H_&!$HL-!%\+pGO1S8[!%[X:!s$;S8\O1O2!$JH,!s%-53O1S8]O1S8^O1S8_O1S8`O1S8aO2S8b!$K-+!uM$!$Jh'8`O2S8c!sE<_O2S8d!sE2!v3NM!uB;eO1O2S8f!t7'^O2S8g!t72!sE,]O2S8h!tVA!sz$1S8i!t%%jQ!$Nz+!sv'jQ!$NP46!s+$7Q!v}%S8kQ!$NU,!sJ%8k!$Nt&0O2S8l!tV<!%fU=H!v$82Q5;O3!z'W!u]$!s$;2Q!$P+-!s$/Q!$P30!$'=8Bf2!$Om/9O2f6!$Oj-f!sW1!sL%8O2f5!$PY,3!sD0:O2f7!sj/!$+8~!$+8KLO2S8m!$PXA<O6!$+PG!$zF9A!t}C!tE:=O6!$PRGHO2S8nQ2?Q!%]z+8o!u$_!%GiU2@Q!%GY0S8p!$noK30Q!$RS/@Q5CO3Q8n!$}6/!uBX6G!wDZ>!wDI8[O2S8qQ2?Q!$;1+8r!wD~!wD76F!wD4s!wD[6FQ5EO3Q8q!wDe4t!wDZ?!{bJ:Q1Y!#7]$tQ2?Q!$fV+8u!wI~!wI74s!wI4v!wI[4s!uV-!$R@$8wO3Q8t!wYO!yG@IQ30Q!#5P,!sr^!}w6~Q5FO3Q6I!t~+!t0D!y5:0!y8;@O6!${YJ!ti%!s+%1}!$\G&IO2O3!$\j/1KO2!u/$!$;F%G!sc3!si+!wT$!|4$5C!$]A+UO2S8x!wi-!s$5!$<1Ri2f4__x!s@%fi2g4__x6!s4$gi2h4__x!#`O$hi2i4__x8!s4$ii2j4__x!#|J$ji2k5__x!%=f%k!s+$6i2l4__p!#W9$li2m4__p!$^U$mi2n4__p!te%ni2o4__p!tS%o!#G|P!#K\,f7O2S8y!%\V$!#J^$BQ11f=Q1c!%1W%!s@,MQ!%Y;&S8z!#L~%!$_D'`f7O2f<!#Lu,6CQ11f@Q1c!#Z9'!s@'k!sp-{!#Ye'!#SW&f8O2f=!sp-4pQ11fCQ1cf=!#V105d!sp-|!#Z5'!#W9&f9O2f>!#NY-!sG$<f=!%Za'8!#O7'!sS$!tE$Q11Q3U!%+z$!#Ls&:!#Ls-;!#Ls3:f<!sd%f>!#Ls'!tB%!s+\!$B/<f!s+$g!s+$h!s+$i!s+$j!s+$k!$BS$!s+$l!s+$m!s+$n!s+$o!#hB$fQ1?!uU&3fJ!#[l$4RQ5Pf<fCfJf5f_f=fDfKf`fff:fAfBfHfIfOfPfYfbfeO!#aJ$!#hy~!#hy~!#hyp1PQ8LO1g00]eQ8LQ!#af$!#aJ$8QQ8RQ8SQ8TQ8UQ8VQ!&,,%6Q1ZO1S8}O2Q!&+z'!s4%!%[O$5Q19!s7$S8~!#_o1!&+E%h!sH%!&+m+!wN$1!&+d/!sb0!sC$!#a\0!#`_%4A!#a\+6c!#a-2F!#aF%Q3{!#a\+7g!sM3J!#`O'!#aU&H!#aU+6hO2Q6f!#Xw0H!#aU46i!uy%6i!#aU3I!#aU48W!{,%8W!#Xw3J!#aU4K!#aU6K!sN27ofL!sF+7n!s9$rQ!#[V$N!#a=1O!#a=+6zO2Q6x!uV1O!#a646{!uV&{!#a+3P!#a+48Y!uV&Y!uV4Q!#a+4R!#a+6R!#a+4S!s9$fS!#[]-S!#a%-T!#a%-U!#a%1V!#a%+7:O2Q78!uk1V!#`z47;!uk%7!#9K2U!#`''!#`z,8:!uk&:!uk4X!#`Y1!$>9$`!uk4Y!sN2!$=}$`O2fZ!uk/Z!#a0-[!#a0-\!#a01]!#a0+7IO2Q7G!uk1]!#a%47!%`:%7J!#a%3^!#a%48!#9f%8!#a%4_!#``11B!#`F'!uk0`!sN22Ofa!s9$fa!uk/a!#a7-b!#a7-8ZQ8K!u7,!#;$-d!#`u3S9!$EE%90Q8~O2O2f!$oM&!$M4$!#bH,1!#`jC!#_%&8a!#_9$!#[2,!#[V'!#HG$Q!#^[3!#ZD+!#[w$91Q!#^`,!sk3!#`B$!#]Q=^!sk%2!#]D-!sk3!sJ$!#],-!#\f5!#[v@!sG$3K!#[y=!tT$3!#\}5`!#\<%S94!#\96!vy28b!s/'c!tz091Q!#`m391!v7592!#`1-!s:,!ur393Q8lO3Q!tc9!#]v'!#]xJ6!#]42!#]x75!sL1!#]x17!#]xk!#[yD!#]xE8n!#N9&!#[S_!#Ze`E!#Ze~!#Ze/!v0Gq!v0+!#Z?^!#YQ_!#Tv$!#YQ~!#YQ'!v0Gt!v0+!#X~^!#X8_5F!#X$S!#V&<g!#Uj-!%4t\!#UP<!t|%!#UU'8xO3S95!vd'!t&@95Q2?Q!&:U$2dQ2eQ1ZO!%ay,7!#V%`!s+$f!s+$g!s+$h!u%$!s%4!#A`$8yQ1c!&7/'!#=E%!#Sp'2!#Sp+5O2f8!#Sp2Q3QQ1cf8!#E'0!#Se'4!#Se+6!#=Z$!#Se0Q3UQ1cf9!#HB0!#SZ'6!#SZ+7O2f:!se-11Q39Q12f6Q1?!#Rw$!#>~67f8!tF%f:!#>~'!$~0%96!#>~%!sx%!s+J!#R~If0!#R1%!#R,$h!#R%/gO!#Oe$!#Q}>1!#Q}~!#Q}~!#Q}Fi2p!$WB%!{1%pi2q!s7&!&8p$!%KE/O2O6i2r2B!v$%ri2s2A!s2%si2t1!t;%ti2u1!tL%ui2v1!ue%v!s+$!&9y'w1!ud%wi2x1!uK%xi2y3U2!&&A$yi2z3P!s3&zQ1Qf1Q1SO2g00_:S97!s5$!#R&/!%%[b!%_I'1S!%_I'!&Pd<!{F%SO2!&8_/!&P^&3O6!u%&RO2Q!t|%R!t|zR!t|LR!t|DD!t|+D!t|zD!t|LD!t|?!xv$cf1O1g00a<f1O1O2ei2{2Hn!}|${i2|1!s1%|o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition scov (x : Z * Z) : Z := let '(d, lc) := x in if d =? 0 then 1 else lc + MIN_MATCH.

Lemma zcov_csum : forall l, zcov l = csum scov l.
Proof. induction l as [|[d lc] l IH]; [reflexivity|]. unfold zcov in *. cbn [fold_right csum]. rewrite IH. reflexivity. Qed.

(* [comment removed for export] *)
Definition too_far_ok (x : Z * Z) : Prop := fst x <> 0 -> snd x = 0 -> fst x <= TOO_FAR.

Lemma dist_code_near : forall k, 0 <= k < 288 -> 0 <= arr_get dist_code_a k <= 23.
Proof. intros k H. exact (table_range dist_code_a 0 23 288 ltac:(vm_compute; reflexivity) k ltac:(lia)). Qed.

Lemma d_code_near : forall d, 0 <= d < 4096 -> 0 <= d_code d <= 23.
Proof.
  intros d Hd. unfold d_code. destruct (Z.ltb_spec d 256).
  - apply dist_code_near. lia.
  - apply dist_code_near. rewrite Z.shiftr_div_pow2 by lia.
    assert (0 <= d / 2 ^ 7) by (apply Z.div_pos; lia).
    assert (d / 2 ^ 7 < 32) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

Lemma extra_dbits_near : forall i, 0 <= i <= 23 -> 0 <= arr_get extra_dbits_a i <= 10.
Proof. intros i Hi. exact (table_range extra_dbits_a 0 10 24 ltac:(vm_compute; reflexivity) i ltac:(lia)). Qed.

Lemma length_code_0 : arr_get length_code_a 0 = 0. Proof. reflexivity. Qed.
Lemma length_code_1 : arr_get length_code_a 1 = 1. Proof. reflexivity. Qed.
Lemma extra_lbits_0 : arr_get extra_lbits_a 0 = 0. Proof. reflexivity. Qed.
Lemma extra_lbits_1 : arr_get extra_lbits_a 1 = 0. Proof. reflexivity. Qed.

(* [comment removed for export] *)
Lemma scost_match : forall d lc, sym_valid (d, lc) -> d <> 0 -> too_far_ok (d, lc) ->
  scost (d, lc) <= 31 /\ scost (d, lc) <= 7 * lc + 22.
Proof.
  intros d lc V Hd TF. pose proof (scost_bound (d, lc) V) as SB. split; [lia|].
  unfold sym_valid in V. unfold too_far_ok, TOO_FAR in TF. cbn [fst snd] in TF.
  destruct (Z.le_gt_cases 2 lc); [lia|].
  unfold scost. replace (d =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hd).
  pose proof (d_code_range (d - 1) ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in V; lia)) as DR.
  pose proof (extra_dbits_range _ DR) as XD.
  assert (lc = 0 \/ lc = 1) as [-> | ->] by lia.
  - rewrite length_code_0, extra_lbits_0. unfold LITERALS. replace (arr_get static_ltree_dl (0 + 256 + 1)) with 7 by reflexivity.
    pose proof (d_code_near (d - 1) ltac:(lia)) as DN. pose proof (extra_dbits_near _ DN). lia.
  - rewrite length_code_1, extra_lbits_1. unfold LITERALS. replace (arr_get static_ltree_dl (1 + 256 + 1)) with 7 by reflexivity. lia.
Qed.

Lemma scost_lit : forall lc, sym_valid (0, lc) -> scost (0, lc) <= 9.
Proof.
  intros lc V. unfold sym_valid in V. unfold scost. rewrite Z.eqb_refl. rewrite static_ltree_len by lia.
  destruct (lc <? 144); [lia|]. destruct (Z.ltb_spec lc 256); lia.
Qed.

(* [comment removed for export] *)
Definition islit (x : Z * Z) : bool := fst x =? 0.
Definition nlit (l : list (Z * Z)) : Z := csum (fun x => if islit x then 1 else 0) l.
Definition nmatch (l : list (Z * Z)) : Z := csum (fun x => if islit x then 0 else 1) l.
Definition mcov (l : list (Z * Z)) : Z := csum (fun x => if islit x then 0 else scov x) l.
Definition mcost (l : list (Z * Z)) : Z := csum (fun x => if islit x then 0 else scost x) l.

Lemma sums_facts : forall l, Forall sym_valid l -> Forall too_far_ok l ->
  Z.of_nat (length l) = nlit l + nmatch l
  /\ zcov l = nlit l + mcov l
  /\ csum scost l <= 9 * nlit l + mcost l
  /\ mcost l <= 31 * nmatch l
  /\ mcost l <= 7 * mcov l + nmatch l
  /\ 3 * nmatch l <= mcov l
  /\ 0 <= nlit l /\ 0 <= nmatch l.
Proof.
  intros l V T. rewrite zcov_csum. induction l as [|[d lc] l IH].
  - cbn. lia.
  - inversion V as [|x l' Vx Vl]; subst. inversion T as [|x l' Tx Tl]; subst.
    specialize (IH Vl Tl). destruct IH as (A & B & C & D & E & F & G).
    unfold nlit, nmatch, mcov, mcost, islit, scov in *. cbn [csum length fst snd] in *. rewrite Nat2Z.inj_succ.
    destruct (Z.eqb_spec d 0) as [-> | Hd].
    + pose proof (scost_lit lc Vx). lia.
    + pose proof (scost_match d lc Vx Hd Tx) as [M1 M2].
      assert (0 <= lc) by (unfold sym_valid in Vx; lia). unfold MIN_MATCH in *. lia.
Qed.

(* [comment removed for export] *)
Theorem Sstat_big_block : forall l L,
  Forall sym_valid l -> Forall too_far_ok l ->
  Z.of_nat (length l) <= 16383 -> L - 1 <= zcov l <= L -> 32507 <= L ->
  Sstat l <= 8 * L + 7.
Proof.
  intros l L V T N C BIG. unfold Sstat.
  destruct (sums_facts l V T) as (A & B & Cs & D & E & F & G).
  destruct (Z.le_gt_cases 260 (nmatch l)); lia.
Qed.
