(*         (P3, the DP lift):       's DU/Zi/ZiInflCarU.v ported to the plain build by renames (               ), then the P patches. *)
(*        (Part D, the inflate DU lift,           , fit finding 5): the carrier on srep's twin. inflate_stmtP gives
   CAR ist, but memory holds the twin sT (SEQ ist sT), and J6U runs on the state memory holds. SEQ pins the live
   fields; srep's isk_ranges bounds the rest (the dead scalars and every lens / work / codes / window entry), and the
   code tables are read below is_next only, where SEQ pins the codes. So CAR crosses to the twin. *)
(*                                (      G10;              unchanged r2a texts are the group's      work):     speed only,
   SUPERSEDES r2a          (zr10: 90.45 s u, l.185 lia 52.1 s, l.187 lia 27.1 s, l.156 3.9 s): the index-range lias of the
   codes / lens / dists table ties run over Hi (and the table bounds G1-G4) first, full lia as the fallback. Statements
   unchanged *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateGarbBase InflateInv InflateInvW InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiRepP.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInflCarP () := KReplay.lz_vm "##[GI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState8codetype00I47Corelib7Numbers7BinNums1Z!sD/4Init5Logic2eq!s@49Datatypes4bool00C!u&f:!u&&Inv6tab_okK!tDA1!t~83and00C56Stdlib6ZArith6BinInt1Z2leK!u{?1!s`>t!u]srep_ok!t@<3pow!t{@2!sD=8positive!sKI3!uQr9is_linkopC!{5s7code_op!y4B2!vu<6modulo!tgt9!tg$bits!x@=addC!~>x_valC!{v8iffC!vI<andb!t|=leb!ySG!|B=6shiftlC4!sF&5Lists4List7forallb!z7r7root_ok!s}g?!s}&GarbBase5zupto!vk,7Classes9MorphismsDiff_impl_subrelation!ut+4Bool!s'$=andb_true_!we0!sx5B!so-_proper!sU?:respectful!sM5>!sM+_Prop@and_iff_m!s=&!sX-Program6Basics4impl!|~=unit01!te?F!u</!tq?!sY,@!sY1f!sS@Freflexive!vB&_proxy!sY?I!sY,!sc0!s\7?R!x9'!s6%=iff_R!s\'!{d=leb_le!tT?N!sl+_partial_app!wX6!~0-6eq_ind!tE<:!}'%_1_l!sJ<>pow_pos_nonneg!xJ=list01I!{%'9micromega:ZM!s1';!t'%!|t$!#>j>!sr$0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKindI!{XA!t\=4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205!uJ<8B!t<&C!x;@CZ!sT$Checker_soundK!zE72eq01!srA=!sr0C!xI<4find!{R<sym!#Cp74True!#Cq=:pow!{F&!x8<:comparison!sp>7!sL%e!|5B2K!|5M2!x=D5Psatz06!sOK2!tl<3nat!sEC1!u2N1!}y@3!sD@2!}yF8!sJF5!{uI3!|gE!v7=6option!sH4!#K/,1!zt88!#7H$_r!#?lv=!#Ao%_!#?t$!#CC;eq!#C`=sub!#DC<neg!#Busterm_ok!~b69SatDivModCZ_mod!}i&!s,&!}J=div_mo!#3=83not!us=mu!#;_<3div!sC<=mod_pos_bou!#<o=!sM$neg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#5^<1C9!wxU3Lib9LiaTuning9zify_done!#3zJ4!|m>3Pol01!#Qv?3!seC2!sGC3!~eI1!#3XE7!#31D!#3TE5!#:I75False!#@NG3".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac hsimpl := cbn [iset_head
                    is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
                    is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode
                    is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes
                    is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].
Ltac hsimpl_in H := cbn [iset_head
                    is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
                    is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode
                    is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes
                    is_sane is_back is_was is_self_blk is_reqwrap is_reqbits] in H.

(** ** the code tables read below their extent only *)
Lemma forallb_ext_zupto : forall (f g : Z -> bool) n, (forall i, 0 <= i < n -> f i = g i) ->
  forallb f (zupto n) = forallb g (zupto n).
Proof.
  intros f g n H. apply Bool.eq_iff_eq_true. rewrite !forallb_forall.
  split; intros K x Hx; pose proof (proj1 (zupto_spec n x) Hx) as R.
  - rewrite <- (H x R). apply K. exact Hx.
  - rewrite (H x R). apply K. exact Hx.
Qed.

Lemma root_ok_ext : forall ty rd1 rd2 root ext e, (forall i, 0 <= i < ext -> rd1 i = rd2 i) ->
  root_ok ty rd1 root ext e = root_ok ty rd2 root ext e.
Proof.
  intros ty rd1 rd2 root ext e H. unfold root_ok. cbv zeta.
  destruct (is_linkop (code_op e)); [| reflexivity].
  destruct ((code_bits e =? root) && (code_op e <=? 15 - root) && (Z.shiftl 1 root <=? code_val e)
            && (code_val e + Z.shiftl 1 (code_op e) <=? ext)) eqn:G; cbn [andb]; [| reflexivity].
  rewrite !Bool.andb_true_iff, !Z.leb_le in G. destruct G as (((_ & G2) & G3) & G4).
  rewrite !Z.shiftl_1_l in G3, G4.
  assert (P0 : 0 <= 2 ^ root) by (destruct (Z_lt_le_dec root 0); [rewrite Z.pow_neg_r by lia; lia| apply Z.pow_nonneg; lia]).
  apply forallb_ext_zupto. intros j Hj. rewrite Z.shiftl_1_l in Hj.
  rewrite (H (code_val e + j)) by lia. reflexivity.
Qed.

Lemma tab_ok_ext : forall ty rd1 rd2 root ext, (forall i, 0 <= i < ext -> rd1 i = rd2 i) ->
  tab_ok ty rd1 root ext = tab_ok ty rd2 root ext.
Proof.
  intros ty rd1 rd2 root ext H. unfold tab_ok.
  destruct ((1 <=? root) && (root <=? 15) && (Z.shiftl 1 root <=? ext)) eqn:G; cbn [andb]; [| reflexivity].
  rewrite !Bool.andb_true_iff, !Z.leb_le in G. destruct G as ((G1 & _) & G3). rewrite Z.shiftl_1_l in G3.
  apply forallb_ext_zupto. intros i Hi. rewrite Z.shiftl_1_l in Hi.
  rewrite (H i) by lia. apply root_ok_ext. exact H.
Qed.

Lemma tables_okf_ext : forall lc dc lb db nx c1 c2, (forall i, 0 <= i < nx -> arr_get c1 i = arr_get c2 i) ->
  tables_okf lc dc lb db nx c1 = tables_okf lc dc lb db nx c2.
Proof.
  intros lc dc lb db nx c1 c2 H. unfold tables_okf.
  destruct lc as [o1| |], dc as [o2| |]; try reflexivity.
  destruct ((o1 =? 0) && (0 <=? o2) && (o2 <=? nx) && (nx <=? 1444)) eqn:G; cbn [andb]; [| reflexivity].
  rewrite !Bool.andb_true_iff, !Z.leb_le, Z.eqb_eq in G. destruct G as (((G1 & G2) & G3) & G4).
  f_equal; apply tab_ok_ext; intros i Hi; cbn [cat]; apply H; lia.
Qed.

Lemma ctab_okf_ext : forall lc lb nx c1 c2, (forall i, 0 <= i < nx -> arr_get c1 i = arr_get c2 i) ->
  ctab_okf lc lb nx c1 = ctab_okf lc lb nx c2.
Proof.
  intros lc lb nx c1 c2 H. unfold ctab_okf.
  destruct lc as [o| |]; try reflexivity. destruct o; try reflexivity.
  f_equal. apply tab_ok_ext. intros i Hi. cbn [cat]. apply H. lia.
Qed.

(** a table that tab_ok checks reads its sub-tables inside its extent too, so rep_ok crosses an agreement below it *)
Lemma rep_ok_ext : forall ty rd1 rd2 root ext, tab_ok ty rd1 root ext = true ->
  (forall i, 0 <= i < ext -> rd1 i = rd2 i) -> rep_ok rd1 root -> rep_ok rd2 root.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiInflCarP ()) [] "#&p_p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g001LS10Q10pB1000Q!s2$i201xpB112!s7&g001jS11g002DS12g002df4f3f1f0O4g004:S13O3!sR%4ZS14g0055S15g005QS16f0O2S17g005oS18f0f2O2O2Q11Q10f6f1O1f5f1O1O3!tZ%i211i!tT$1g006KS19f5f3O2Q14!te%!s/$5Q16f1O2S1:Q18f1g007aS1;g008>S1<g008\S1=g009AS1>O1O1S1?f6O!tN&4Q!s`&Q1;Q1?f7O!tg,2g009fS1@g00;?S1Af:f3O1O1O1g00<XS1BO3!u9%g00=8S1Cf4!sn%g00=XS1Df;f4!sX$2S1EO2Q1Cf3Q1EO2!s_'f<f4O1f<f5!ur,!s+5i222x'!v,$2!wa-4Q17Q18f0!u3&5!u3/Q1@Q1Af8!vt$1O1Q!wi&!s`'!um/Q1A!tx,!v78Q1A!ts&1!t3-0!uG&!sH%Df=g00?3S1Fg00?PS1Gf=f6O1O1f3O2!u~'H!u~%2Q1H!u~->Q1FQ1Gf>f7!wk%I!sZ%!s?&If4!sh$!vA6i232i!v;%3!yH%!sJ2!vM$9f6f5O2f0!uy:f8O2S1J!y+99!vw6<!xz'Q!xu,Q!xp,!v,$!xk,K!xk+K!uk/!xk$>!xkA!xe?J!te4;!x^K>!x^D?!x^D@!w{&@!xT5L!xT+L!ug-A!sW&A!xT'M!xT&!s?%M!xT=!xNAg00@jS1N!}n+ACS1OQ!s%$g00AaS1PQ1<Q1>O1f8O2Q1Pf8Q!~~$B>S1QQ!s%&!#3#%RO1S1SO1S1T!ur%Pg00BcS1U!sk/S1V!#36$S1Wg00CCS1X!#61'C_S1Yf<f;f9f8f;f0O1O5pB0!#5#$E6S1ZQ1VO1O3S1[O2!wt&4!x:'W!s7&!s4%[!s4$O2S1\O2g00FPS1]!sC'!u]&Q!uX-9!uX%9Q!u6%S1^!sD$U!sG/S1_!u;%`O2S1aQ!u2'Q1Yf=f<f:f9f<!u,/Q1ZQ1_!u$%b!u$5a!s7$S1c!s7'b!s7&dO2f0O3i245lemma!st$4g00GAS1e!ua$[O2f6O2Q1\Q1NQ1c!s}-^!v#0`!v#+f!v#$GbS1gp-0!s%%i251B!y#$5i261A!s1$6S1hg00HQS1i!sP+!yR%!t;$!s;&!s2$NO4S1jO4S1kQ14g00I8S1lQ!s_1125!s_2g00IjS1mO4S1nO4S1og00JHS1pg00JhS1q!sf7Ng00K[!sh%O2S1rQ1jQ1nQ!sT'!sK%Q1r!s+$mQ1]O8O8S1s!xg1!xd,:O2S1tQ1Pf:!xg$S1uO2S1v!xj2!sM$w!xq%x!x65v!w}&y!s7'x!s7&z!#6<$!s;%!yC->f=f;f:f=!yC4wO1O3!sd&{Q1{g00LHS1|!vT+M;!s1+N!yn$}Q1{O4O=!y:%Q1e!xo$`!yX$!#4S$fQ1dO2!v1$y!u+-t!y=0u!y=+~O2Q1gQ1hQ!xA$Q1lQ1oQ1pQ1s!sd-!ve0;O2S20Q1Pf;!ve%21!vD&S2!#6j'!vp0!sX$3f:!sM+4!t{&!t/'20!s?&5!s7'!#7E$S26O2S27Q!sX%lQ22Q27f0Q24Q24Q!vH'Q1}Q24O4O6!wE6?f>f<f;f>!wE323!wE,28Q28!sv18!w-2tQ1u!w--4Q1~Q1zO2Q1{!w6%25Q15!uj19!v|B4!vM-!s^&<!vC+:!sC+f<!w/$!s>&!t$$<!w/8<O2S2=f;!sR+>!t|,5!sL1?Q!so%@Q!sK%lQ2<Q2@!s/$:Q2?f0Q2;Q2;!v31;!w'$2>Q2>!s?1>!wD:@f?f=f<f?!wD4=!wD-AQ2A!sv1A!wD,g00NaS2B!vy/!wM/4Q29Q26O2!y<%28!wU&;Q15!vX&S2C!wPE!v?,=O2S2D!wE,=!wE/EO2S2F!wE8!s^$G!x1-H!tt+2DQ15!so&S2IO2S2JQ!sF%lQ2FQ2Jg00OAS2K!#5a6j!u%&2D!vD1DO4Q2EQ2If0O;Q2HQ2H!sG1H!w]:Af@f>f=f@!w]4G!w]-LQ2L!sv1L!{{-2B!v|&!wS2?Q!w4$!ym$2A!wS&HQ15Q!v:%S2M!wSO!z\$5f>!#=B&2N!wB8>O2S2Of=!wB+P!tc%2N!tH$!s@$S2QO2S2RQ!w+BN!uk1NO4Q2PQ2Q!w+$!vk5BfAf?f>fA!vk4O!vk-SQ2S!s~1S!vk0!v<&!vk-2JQ!vI$2L!uA&R!si$9f@f?!#9b$!vJ3@!vJ%@!vJ&!sA$U!sD/f?!#FL'!s_0!wm$5fA!s_9AO2!t%%!uq4FfEfCfBfE!#:z3!sd,B!#F1$!#9w%9fDfCO2!#?G$f0!tV2CO2S2TQ15fC!tY+!sG0D!tw%D!}H&!tu0EO2!sF%!tu4JfIfGfFfI!tu>F!tu2HfG!tu'!t{,5!sU/S2UQ15fG!tZ7HO2fG!tZ8MfL!t^$L!tZ>I!tZ-g00P<S2V!se$!sI,JO2!s8$5f0fJO2i271z!sr$7!#NT'JO2S2Wg00PXS2XfJO1O6!{s$WfIO2Q!sy4K!sy&!u%4PfO!u,$O!u%2!s5$!tt%!tI2KO2S2YQ2XfK!tD%!sz4OfNfLfKfN!|C4Y!uq/Q<S2ZQ1?fLg00QdS2[g00RDS2\O1g00S0S2]Q!s3'PS2^Q10!s3%nS2_!s3'TLS2`g00U0S2a!s;'U[S2bg00V:S2cQ2cg00VZS2dg00W:S2e!#Kn$WeS2f!u&$6O2S2gg00XHS2hQ!s<&?O2S2iO4Q1pO7g00XoQ!t1&Q2dO2S2jg00YQf0f2g00ZCS2k!v%$3O!#Y;+Z]!#[7$!uk$dg00[I!t@%f1O3O4S2li284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q18Q16!tk&mf0i2;7__arith!sG$;O3!zn$6fLO2!sS'!x#$MO2!{\'!tQ$!#Y92N!#RL$S2ng00[hQ10fQf1O1fP!s+$Lf1Q!wv%OO2Q2m!t4&P!t42QO2S2o!|m1!sQ%!u&&pg00\DS2qg00\`S2rQ1?fRf1!z#$000i2<2H!#M@$<Q2pQ2q!se'!t-$RO2S2s!t--12<f1Q2kg00]Dg00]j!t:'!tu$eS2tO1!t{&Q!t{+!si,!zv'!#Qs%^KS2uQ2\g00^kS2vg00_WS2w!sD%`@S2x!s1&iS2yQ!s%$g00aHS2zO1O1S2{O1S2|O2Q!s[$Q!sV$Q2{O2!s1'zO2S2}O3O3S2~g00agS30O2Q2[!{U$O3Q!{_,bSS31Q10Q3!#_R%c1S32Q10f4O2f2Q!{|&O4f1Q!s>%3O2O4Q!|/,cOS33!zw,bQ!{x$Q!{s$d3S34!sB7Q2`!s=9e!u8$gg00dWS35g00e>S36!v]$>O2S37!|>&S38!skA37Q2hQ!sa&=!s%$!#W%$39O2S3:!sn&!}0$eaS3;Q2cO1Q!uB9!t9B:Q35!t9->O1O2S3<!t1&Q!t&_!#32%<!s|+=!t:-Q!s<+>!t:4!w>9!vTJ!u1'O7O8O8O8Q2jQ2l!#3I$!#3=$!#34$i2=4__x1!|]$=i2>4__x2!s4$>i2?4__x!#8-$?i2@4__x4!s4$@Q!{{-!#30,!ys$2Q15f4f!#?2&!#9X%4!#=f+6!#h{$8f3f4!#3z+!#]P3=!s+$>!s+$?!s+$@!#4:'SO2fSfRf5f4f8f<O7!#52$i2A6__sat5!s6$Ai2B!s6%4!s6$B!s<%O2O4i2C2Hx!uC$C!s+$!u@$2nQ11Q10!#5%%Q!#k=-!#_4'fC!un-!#d:/P!#5x%3?!sB/2o!s;%@!#;Q&@Q1AfS!#dR/S3A!tH%!#dU1T!#dU'3BO!#dU%3BO2O3S3C!tz&Uf4O1fU!#dX\;!#7[%!tu%D!tu0Q!#db/S3E!ur:Q1A!t{,!so%F!sK8U!#dh-S3G!um,!#dk,V!#d:%V!#dk33!#jA'3H!u}%I!u}&W!sZ&W!#dn%3J!#dn%!s?$3J!#dnZ!ug&3?Q3@Q3AQ3Cg00f^S3KQ10fVf5O!u7%1!s5+f0!#AK&!#BG$!uj%!sK+Q1Cf6!ub,0!uN%!#g;%5Q3LO2!#B3'!sx'6!#r@$S3M!#B0%!sl$5!vP-!vu'S3N!sp%4Q3NO2O3!tR&!vi$!tR'!xL'0!vH%O!zB$!tA&2fWf6O1f7f6!vQ$6!sX0!sB$!zu+Q!u{%X!t&/0f0fYf8!w1%!sx$O!sr$5f4f0f1O6!t-&8!t-'i2D1L!}P$Di2E1E!s1$E!vS&3MO6!sm$E!s+$Di2F3Hx'!s3$F!}u-2!}{,3DQ!ze+3FQ3GQ3I!tw+7!tw/X!yI&0!#4N$O1!s805!yF'!x8-W!sg/2Q3O!#G$-5!t-%f8f7f6O2S3P!v[2!sE$!|[+!sy&Xf8!sy&!#5t&6!#5t$!y:+!wn%!|?$!t8%S3Qf3!w'%f9f8f7!wm%!sf'5O2S3RQ18!y7,A!wY&!#np&!tI%Yf9O1Q!ss$Zf9O1f:f9f8!ss'!si4!sJ$!si2Zf:!{A28!zS,[!vl-8!}y,S!z_%7Q3S!{Q-3f[f:O1f;f:f9!z6+!sy$7!sy,Z!sy&!sR$O1!uq$!s}&T!s}%6Q3TO2O3g00g<!sg$Yf^f]f[fZf]!#K8-S3U!#5R%ZO2f>f;f:O!#bc&3Uf;!wm/!x0']f<!|A%VO!xF%!s+%2Q12f0!#n-,Og00h^S3WQ1Df^f=!tz$\O!#W`$A!s8'S3Xg00i;S3YQ1Tf\O2S3Z!v{$!#X/0!s_$G!s\,[!sJ+FQ3[!sP-Q3XO2S3\O2f!sJ$S3]!#N8,Og00iXS3^!uC&_!vj&_f!#B7%_f0O2O1S3`!ze%g00j6S3af`Q!tp%]O2S3bQ3`O3O2i2G1j!vi$GQ1ZQ3\O1O3S3cO2S3dQ3af_f\!u&&3n010!s#$2010!#fp$i2H1b!se$Hf0Q13f!#]E,!vf,Q!va%!w>&f[!un%3V!t_&[!zK&!vN1!sL$G!ws,e!vN/e!vN0VO2S3fO2f!w>&!vK,Q!vF+^!w-%!v;'g!}z&3af_Q3ZQ3gO3!}P&!v#%fO1O3O!#mT&!#]J&3d!s7&!#fx&3]!s7&!s4%c!s4$O2S3hO2Q!#tr5!v&'!wu&f]!ye+!x/+iQ3b!v-6]O2Q3_!y#%j!u~'_!u~0iO2S3kO2!zC%lO2S3m!v+9`!yL&`f?!tC%n!v7'o!v7,a!wf&^O2S3pQ3o!vA2k!yB%qO!#pr23m!#?O%r!s7'q!s7&s!#v&$!sk$4Q1eQ3]Q3c!#^t%3hQ1NQ3r!so-j!v|0l!v|+tO!#b`=!w91!w6%!u_&f^!w6+!uq+uQ3p!vu%!#sP2^O2Q3nO2S3wO2S3x!w<'n!w<0uO2S3yO2!|g%z!v+5!#sg%3{!s7'z!s7&|!#sx7!wm-a!wm&af@!tz%}!wm'~!wm,b!wm&_O2S40Q3~!wm2y!#cK+41Q41!#cK/41!#p503jQ3l!#cL+3tQ3sO2!w^${!uI-v!w^0w!w^'42O!#t=I!w^'!uP&!u3%3!wa&!ue'44Q40O2S45O2S46!wd2_O2Q3}O2S47!w:&S48!t1'!wo%}!wo/44O2S49O2!xs%!sV$:O!#tw046!s?&!#gN&47!s7&<O2S4=Q!sX%lQ48Q4=f0Q4:Q4:!vp1:!#kz7!xD-b!xD&bfA!u]%>!xD&4?!xD,c!xD&`O2S4@Q4?!xD149!xD-AQ4!#q504A!xD2vQ3w!#hj/42Q3|O2Q41!xL%4;!u{-3!xL/45!xL+BO!#ueI!xL'!uX&!u;%C!xL&!um+DQ4@O2S4E!wU+!#qM8`O2Q4>!sK+GO2S4H!xW04>!xW0DO2S4IO2!y9$!s[%J!xW,!u]+C!sB&K!s7'E!s7&LO2S4MQ!t8%NQ!sc%lQ4HQ4N!s/$FQ4Mf0Q4GQ4G!w?1G!xk$4JQ4J!s?1J!y+Cc!y+&cfB!v=%O!y+'P!y+,d!y+&aO2S4QQ4P!y+2I!y+-RQ4R!tR1R!y+143Q45!#r]24BQ4<O2!{O%4!#r]%4LQ15Q!ww+S!xvE!#30'!xv$!uJ&fa!wV+T!x--A!uj,UQ4Q!sJ+VO2S4W!y%8!uv$XQ4O!sS+YO2S4Z!y+1O!y+0UO2S4[O2!yf$!s[%\!up0T!u[$!tQ%S4]O2S4^Q!t#%_Q!sR%lQ4ZQ4_!s/$WQ4^!#t8A4T!wG1TO4Q4VQ4]f0O;Q4YQ4Y!sG1Y!yU%\Q4\!s?1\!yUCd!yU&dfC!vi%`!yU'a!yU,e!yU&bO2S4bQ4a!yU2[!yU-cQ4c!tR1c!#uF0!x}&!yU114Q4KQ!y8$4GO2!|J%4R!y]&Y!w$$!w~%S4d!y]S!uR&f!$6\+5!uq$!ui'eQ4bO2O2S4f!yL8!um$gQ4!xo,hO2S4i!yL1`!yL0eO2S4jO2S4k!z}-l!uj+4f!uJ$!s|%S4mO2S4nQ!sG%lQ4iQ4n!y;Cf!w,1fO4Q4hQ4m!y;%lQ4l!sG1l!xzCe!xz&efD!v7%o!xz'p!xz,f!xz&cO2S4qQ4p!xz2j!xz-rQ4r!tR1r!xz2!xB%!#3Q1^Q!xR$!|I$4c!xr&l!vN$!vk$S4s!xqS!uI&fc!xq1!u`+tQ4qO!#{H4cO2Q4!#`Q$4u!x]1o!x]0tO2S4vO2S4w!y}+S4x!uM%4u!u2$!s@$S4yO2S4z!xKCu!vV1uO4Q4xQ4y!$#r7!x2-f!x2&ffE!uP%{!x2'|!x2,g!x2&!w+$|!x/2v!x/-}Q4}!tW1}!x/2!wW$!#>_-nQ!wd$4r!ur&z!si$1Q10!yv%4{fAO2O1!s4+!#~f%!$$f+!x$1gfF!x$$e!x$1!s=&S4~!uB&e!#Ot&!x/0!s\$G!sT+50!sJ+FQ5!#{L-Q4~O2O2fd!sG%!tX7hfG!tX$f!tX1!s=&S51!tX&f!tX8!s\$G!sT,2!tX/2!tX/51!tX$!u1$!xW=j!xW&jfI!sw%3!xW&54!xW,k!ta&hO2S55Q54!xZ1!tC-1AfifH!s`$!$%F-!w~$i!tr$3fE!w~$!s4'!$%o%!#d]$!x+,!vO-!ti&fh!vO1!s=&Q55!vE6hO2Q53!wK/!sw-kfJ!sw$i!sw1!s=&!ub&i!wE8!sY$G!sQ'!w@+1GflfK!sd$!v'1!s<&!wP$i!wPAn!so&nfM!wP%6!wP'7!wP,o!tl&lO2S58Q57!wP?mfL!sp%9!wS5m!wE$6!$+Z$!s4+JO!#iV3!wY&!v]-!s}&fk!v]-59!tg&kO!$Qh+!sZ-!uK&fl!w91!s=&Q58!w04m!w0%ofN!w03pfO!w06!s<&!w0$m!w0Ar!so&rfQ!v>%:!w0';!w0,s!uG&pO2Q5;!w,?qfP!sm%<!w,5q!vw$:fM!w,$!s4'NO!#m]9!#T>'!vT%!uJ&fn!w0/<!tg&o!z]6!t{$:!vK/sfR!vK6!s<&!vK$p!vKAu!so&ufT!u\%=!vK'>!vK,v!tb&sO2Q5>!vK?tfSO!~|2!$2h3sO!$3c'Q1GfvfU!tH%?!#i3&f2!#eL%sO2S5@Q2Xfs!$3e&5@Q5=!$3f5Q1A!sp,A!t0'!uS&wfV!s?%Bf0O2ft!t73Q5AO2S5CQ2XQ5A!t9'1FQ5?Q5CO2!u%$!#iD$w!s=$BfSO2S5DO1S5!#m_$1!sC+1GfxfW!t>%F!sN%GO1S5H!#rS,!#n&$vQ!sh%I!sh+Q1CfTQ!#rH&S!#rH0KQ5EfrQ5D!$/k$Q1A!uO'!$/t,Q1A!tM'O!$/}/Q1AfyfX!tf%JO!#|C1!$/M%2r!sP&zfY!sP%K!$/}+!tU$!$/w5Q5K!su012<g00kMS5LfU!#k^+x!v;&!tS&fUO2S5M!zf'!sw%fU!s0'!s^,y!s^&!ta&fVO2S5N!tl%O!sa,Q1CfW!s\,z!s\&{fZ!s\$WO2S5!~#&Q!#4s$!uv1!vq$5!$3_-Q5Q!va3Df{!s~&|f[!s~$XO2S5!||+!vq=Df|!s`&}f\!s`$YO2S5!|<$S5T!w+GT!w+3!$5c%z!$5c-{!u%1f|!te?f}!tFEf}O2S5U!tH25LfY!v3,}!uQ&~f]!uQ$ZO2S5V!xI2Y!xI5~!s^%p+01@f^!sa$[O2S5!z}&S5X!xL/[!s_+!sW$!sb,Af_!sb$\O2S5Y!sb'!tS$[!us1g00l>S5\fZQ5XO2g00l_S5!#jg$0Q5XQ16O3O1!~,&[Q1Fg00m8S5^Q5Zg00mUS5_f[Q5!#lz$5[!}U%!t%&n2S5`!sD&!wK&!s1%4!u;,\!u;0A!u;,Bf`!u;$]O2S5a!u;'bO2S5c!su%5cQ5b!x=,g00nYS5df\!s=$!sH$bQ16!t?&8!t70B!t7,Cf!t+$f^O2S5e!t7'fQ1Cf]Q5fO2S5g!w=%5g!su$!t?-o@S5h!sM&!vS'f!vS$!s4'_f^!tG0C!tG,Dfb!tG$_O2S5i!tG'jO2!sg$!t2,fS5kf^Q!s@%!s|%j!t2/1Cf_!t20D!t2,Efc!t2$`O2S5l!t2'mO2f_!t1,10LS5ng010hS5of_Q5mO2S5peQ5pQ5\fa!t+0E!t+,Ffd!t+$aO2S5q!t+'rO2Q!yZ,r!yZ1bQ1FQ5!v21F!sx,Gf!wH$f!xV$s!sx'tQ5_fbQ5t!|M%C!s2+!u:'Q5`!s:&!y~'t!y~2c!t@0G!t@,Hff!t@$cO2S5u!t@'vO2S5w!y\&wQ5v!xe,Q5dfc!s8$!sC$v!yy;H!t2,Ifg!t2$dO2S5x!t2'yQ1CfdQ5yO2S5z!yy&z!yy0Q5h!sH&!vm'y!yt2e!tB0I!tB,Jfh!tB$eO2S5{!tB'|!yt0Q5kfeQ!s;%!sw%|!yo2f!t,0J!t,,Kf!zp$f!|-$}!t,'~O2ff!t+,nQ5offQ5~O2S60eQ60f0Q2qQ2pf?f0f1O2i2I1!$E0$IS61Q2p!#5i-p+01L!v'&12If@Q2tO1S6!#5Z%!sE&!#8,-p+01MO2S63!v`'f3!t?&D!t?%!t:'4!t:2!uX&P!uX,Qfo!uX$lO2O1O1S65!tY-E!tY&!#AO$6Q65O!#;a2!sj$!su,Rfp!su$mO2S6!#LQ$!xU+f6!ts&J!ts/!tp4Ap+01Tfr!t]%8!t]-KQ!$Gy+Q68!tZ3!s_$Uf!|^$S69O2S6:!yy+1!s%I2uQ2\Q2v!$Gj$g0124S6;!s1&]S6<!s1%3>Q1!$B?$6=!$H+&y!s%d|O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6R!u1%SO3!$JJ%!uY'3\S6T!v%$!$wB$!$GB'6UO1S6Vg014=!sW$=Q1>Q!v,$!~%%4S6WO3S6X!v,&6!$yy$!t,-Q!vI+6!$<P$6Y!$Kp/6DO2S6Z!s:1BO2S6[!s:1@O2Q!$L5%6\!s,%]O3S6^O3Q30O2S6_!x62Q6S!si1PO2S6`!s:1FO2S6a!s:1CO2S6b!t<+cO3!t2+d!t24!u12>!tu+!sX&e!sX&!sa+!tv+!s8,e!s8<!uB<QO2S6f!sC'!vr'6bQ2~O3S6gO3S6h!tU-i!sw<!sl,!wv2NO2S6jO3Q6gO3!sq-k!u?3!sz,!sh2RO2S6lO3S6m!sH1!yF+KO2S6nO3Q!x;%o!t3+p!t&4l!s/'`!t<:MO2S6q!t~3!sn?!v@-!wQ4!s/+!vX'!un5!uw6f!wl1IO2Q6[!vZ-r!sa'r!t?<!uh>!s|&EO2S6s!u]$S6t!t+-u!sr'!s/+p!ty=!xn-!sk-!sM?!s/&YQ!{y%!vXC!u?6n!sj,!s/&b!s/'!x;'6[O3S6v!{-$!s$'!uU&w!t#=s!t04a!t04v!}O&O3S6x!t#0y!t#4mQ!#3_,z!sE4!t{+fO3Q!zt-{!y#CGO2S6|Q6xO3S6}!s^+~!vZ'~!vlH!s`,7!#:[&!s/+!t|+!s/+!sJ6!{L5!tP5{!sw4!vE'!wO+!sn6d!s/4!|<+!~1=!v;&OO2Q!#6l-71!u/'1!t?X!#6gF_!sn=!t:4!t^6p!snW!#85>!zu4!v:&?!#;E+72!v?+3!tq4!s8~!s87!$az&!s$~!s$~!s$7!$d<&Q!$d7,!s+'2Q10f8O2S74f4!s5&;O2S75O4f2!sL0:O2f6!s2&<O2O4S76!$de$!sw49O2f5!$e1+S77f3!sG&!s;&f7!sQ&=O2O4O4!$eH+!$a{:!$c>W!$dK-!%<Q'78O1O2S79g014^S7:Q2g!$eK&7;!$b?'!t$GQQ39!ss%<Q7:!$b5,8!$dBB!s=:!tNRSO2S7=Q!u9/!tI\!t>@79Q2h!vF/>!$e_B!suF7!$gg'!sSA<Q35!tJ/?!u\{2g!te$9!t8+@!u\`2gQ35!u\,S7A!u_D!tM/!u\]g015ES7B!yy:O6S7C!y~J<Q7:g015iS7D!#Mr$6LS7E!x3&7=O3Q7<O3!{^~!{^7=Q6UO1S7FO2S7G!}1$!s?'!}G'H!ta~!ta91!#QE$7I!}F0S7J!tQ]!|thG!|tIG!|t2K!vZ_!|Gh!u/'S7L!u2D!|GiQ!{~K7HQ7:Q!{y$Q!{t,IO3Q7G!{te!v;G!{F'S7M!t4C!suG!#5J+N!su+7LO8!u:~Q!$zB'!w:I!#7D$!|}%6UO2S7O!w/+S7P!tv}!%-B'S7Q!v;,N!v9E!yYA!yS$37!#3G&RO2S7RO3!v8$!${54!t0WO!sr$!%#8'7S!sua<!{Z$!}L,T!w9D!~Z97M!|kD2hQ7R!~,+!t6Z!zAG!#=3+U!#85A<!tc~!tc2!y#$78O2S7V!#7cHV!tk$O!tkL!uaA=!}T9!#7q]!{R+<O3S7W!uKIW!~N$!{q'!%'1$S7X!%'8$!s$A!%'V:pB012!$Bz$>!s+$?!s+$@i2J4__x!$o`$Ji2K4__x!$vW$Ki2L4__x7!s4$Li2M4__x8!s4$Mi2N4__x9!s4$Ni2O5__x1!$#u$Oi2P!s5$!%+l$Pi2Q!s5$!#mG$Qi2R!s5$!$/G$RQ1!#lKI1Q10f:!#rX,f9f!#vY+!s8%;!sE/>!s3$S7Y!sI'8f<!#u],f!%R3%5!s\%!#t|+18Q16f=O2S7Z!#wD'!%N@$8f<f>!sQ-7Yg016oS7[!tU06!#y5$f?fAO2f=O!tu3?!th&\!s6'f=!sH2@!sH&!#z?%fB!#uf-18fA!u?/B!%H:,!u?5B!#yZ,fBO2S7^!s[%C!sQ/!t4$C!v]%!uD2A!uD&DfEO2!s\$!tW+!sz$!tK%Q16fEO2S7_Q7_!sF%!sL0>O2S7`!tb&@!tG+!#sD&fGO2S7a!sY-Ff=fC!%J}$Q15fB!%Nt$!t`$GfHO3Q14Q7aQ18fGfFO2O2S7b!s:$!uU&GO2O2Q7bQ2U!#|R,F!u=%S7!$&}%7c!sc%!u$/!s+~!s+7!%4@7!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Rf0Q5_fq!#x+/U!#x++Vft!#U`$dfqO!${f&7eO2Q5_fpQ!s0$7eQ1C!s3'1Cfq!s0$fp!#wL/!so&O2S7fft!#zt+TO2!s,$p+01SfqQ7df;f<f=f>f?fAfBfCfDfEfFf7f5fNfOfifjfkfsf|OQ!%6h&S7__sat11!s7$Si2T!s7&0!s7$Ti2U2z!%EJ$Ui2V!%7-$!#5C$Vi2W!s6%!%7^$W!sL'X!s<%6!s6$X!%7T$!sB%!y1/!vD&LfjO1O1fgO2S7g!y=&gp+01IO2O2ei2Y3H!tm&Yi2Z3H!ti&Zi2[2H!#6p$[i2\2H!te%\i2]2H!ta%]i2^2H!tW%^i2_2H!%9I$_i2`2H!%9E$`i2a2H3!s2$ai2b2H2!s2$bi2c2H!tG%ci2d2H!tF%d!s+$B!uM-!uY%!uu%Vi2e!uu%!th%e!s+$T!s+$SO2S7h!%&1-S!yR+Q5E!xP%i!xw%RQ7i!%2V,xQ5GO1!#7@+0fyQ5MO1S7j!$@J'nfWfVfOfTfSfNfMf0O8Q5HfsQ5GQ5LfT!t:+!$>e$5FfT!zU'!#3Z'!%Rf&!$$A+Q7j!sH/Q1CfV!sp,zQ!$>e$O!$>+;J!$>+/KO!$Ag3!$>|%O!$<2=Q1A!$>K&S7k!$=^E7k!su0!$=^'!$?D$!$@2$!$CW/Df|Q!$?I&!$':1f}Q5S!tpEDf~Q!$<~$S7l!tqGl!tq9f{!$?Q-|!t]+!$>]/!tL2f~!$?JE~!t>45LfZ!#4k/@Q!$>U&!y#+Z!y#4p+01AQ!$>B'7m!y1/!$<i0BQ!$<T'7nO2S7!%P@25\f[Q!sh$!$8''7mQ!$8'/\!$8'%7nQ5_f\Q7n!#9`$o!$7P0!s?%!vJ&!s1%!$7P,]!te0CQ!$=&'7pO2S7q!#3}%qQ7p!#==,5df]!s8$!sC$pQ!$7;9DQ!$<X'7rQ1Cf^Q7rO2S7s!v8%7sQ!$6~2!sH%!uh'rQ!$6~0!$<h0EQ!$<S'7tO!$6i2_Q!s;%!sp%tQ!$6i0`!sp0FQ!$<?'7uO2f`!$6T1`Q7uO2S7veQ7vQ5\fb!se0GQ!$<+'7w!wy0w!wy1c!$<~5HQ!$;O'7xQ5_fcQ7x!y~%C!s2+!x?/!s:%!x?'x!x?2d!t'0IQ!$;H'7yO2S7z!wz&zQ7y!x?1d!s8$!sC$y!x?;JQ!$:{'7{Q1CfeQ7{O2S7|!x?&|!x?4!sH%!v-'{!x?2!$;80KQ!$:{'7}!x?4fQ!s;%!sp%}!x?2g!sp0LQ7g!sp'~O2fg!x?2gQ7~O2S80eQ8!$;m%!$;W-!$:p%12IQ!$;F-MO!$;F3N!ud,!$;C$!$;2:RQ!$9~$S8!#6,&!t+$!$:q&8!#6]4p+01S!#>M+Sf!za$fn!#:9+!tF&!$:n&I!$:n8!$9t%12IfJ!$:X/9!y\,f!#4,'-!#LuH!#y\'72!#y0$8!$'o4sQ6\!#yO&8!#x;&!s/,2!s/4!sJ~!sJ{!ud,j!$'Q0TQ10Q7FQ6WO3S84Q6n!$9}46|!s:,!$,F'!$9\1A!#}='O3O3S85O!$$\'86!u$=!s8+6!u^N!uC,q!ty084!t\'JO2O3Q!tS-!s{=!tGJ!#~-|!#|f=74f4!%aq,2Q!#|9/!#{u,75f7!sO,!#{n~0Q6VO2S87!#x7088!#[E_!su%!#x7+!#wb~Q2hQ8!#cs'89!u/C!#w5H!sx+!u/{87!#s608:!#j,H!#uN%!$#Yc!t>-!#tY]!y>i!#tY'!#t+_!xiF!#sWG!xig!#|s98:O6!xUI3<!#sp287!#spl7U!#gP_!#f\$!}'-!#{z+!#sCH!#qm[!#q@,8;!#q@j7H!#q5Q!#p`D!#p3\!#nNHH!#laK!#l+]!#o[&g017L!sU7f>O6!tP-!#kjB!#kdR!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Qi2f4__p!#k>$f!#E%J18!#ju$!#gu&;!&KR$5f9!#gu6;!#Lf,!&Au$8f:f<O!#gr2<!#JF,f<f4!#iW1=!#h9%\!t'+!#kv$!tS'?!&6c,!tS5?!tS/!s3$8f?f@!sN-7]!#i=28!#i=%AfB!&3B$!#i=18O2Q7^Q7^!#H_%!sB/;O2Q7Z!s9&!#i%'DO2S8<!sO-Ff:fAO2!#mB$5f?!vK%!tL$DfE!#i%%`!ub$fD!#Py$4Q8<!&0G$4Q8<Q18!&4:$O2Q2T!#i,/!u,$S8=!#JZ$8=!#l,-!s+~!s+'!#hslff!x\$r!#N-&Ap+01Wf!#T:&8>!#h]$!#i;0W!#NN+!sQ&S8?fr!#i;'8@O2Q8@!#i#$!s3$1Cfr!s0%8>frfu!#PI+U!#hs$Up+01TfqQ8?f=f>!#hm3OfPfNfkflftf}ON!}`$;!#dj,!#dv$U!#e:$!#eF,U!#eX,!#h3<MfkO!#h3&8A!xC&!v%$JO2O!t'&Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$!#gAA!s+$!#g71O!#hk$EQ5IQ7hO6i2g2V!#hO$gi2h2V!#hO$hi2i3_H!#3r$i!s+$g!s+$hi2j3_H!#a,$ji2k2_H!s2$kf1f0O2n20!%f3$1012!s/$0!sR%d!sFk11!s=&!sF+i2l2RO!u-$l!s+XEi2m3Hi'!s3$mi2n2Hi!s2$n!s+$D!%qw%3P!%s\/m!s+$n!s+$!#j2$!vM%D!s+$!%~^%O4i2o2H!w^%oi2p1P!s1$pi2q1F!s1$qi2r2T!#m#$r!s\$q!s+$!s2%ki2s2T!t$%s!vB20!vbB!sFNi2t1!y;%t!s+Ai2u2R!#X\$ui2v2R!ti%v!we=!tI%i2w1!y@%w!s+$ti2x3ext!s3$xi2y4roo!s4%yi2z3rd!t3%zi2{3rd!t4%{i2|2ty!s2$|o").
Qed.

(** ** the liveness facts of the modes the invariant names *)
Lemma codes_live_codes : forall m, codes_live m = true -> InflateIeq.live_codes m = true.
Proof.
  intros m H. unfold codes_live in H. rewrite !Bool.orb_true_iff, !Z.eqb_eq in H.
  destruct H as [[[[[[H|H]|H]|H]|H]|H]|H]; subst m; vm_compute; reflexivity.
Qed.
Lemma codes_live_lenbits : forall m, codes_live m = true -> InflateIeq.live_lenbits m = true.
Proof. intros m H. unfold InflateIeq.live_lenbits. rewrite H. reflexivity. Qed.

(** ** the representation-free part of the carrier *)
Lemma SRNGq_SEQ : forall s1 s2, SRNGq (iset_head s1 0) -> InflateIeq.icoreq s2 = InflateIeq.icoreq s1 ->
  arr_len (is_window s2) = arr_len (is_window s1) -> ZiRepP.isk_ranges s2 -> SRNGq (iset_head s2 0).
Proof.
  intros s1 s2 SR EC AWN RG. unfold InflateIeq.icoreq in EC.
  injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                  Elc Edc Enext Esane Eback Eself.
  unfold SRNGq, ARRB in *. hsimpl. hsimpl_in SR. unfold ZiRepP.isk_ranges in RG.
  rewrite ?Emode, ?Elast, ?Ewrap, ?Ehd, ?Eflags, ?Edmax, ?Etotal, ?Ewbits, ?Ewsize, ?Ewhave, ?Ewnext, ?Ewblk, ?Ehold,
          ?Ebits, ?Elc, ?Edc, ?Enext, ?Esane, ?Eback.
  destruct SR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18
                  & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27 & A28 & A29 & A30 & A31 & A32 & A33 & A34 & A35).
  destruct RG as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18
                  & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26 & B27 & B28 & B29 & B30 & B31 & B32 & B33 & B34 & B35).
  refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj B7 (conj A8 (conj A9 (conj A10 (conj A11
          (conj A12 (conj A13 (conj A14 (conj B15 (conj B16 (conj B17 (conj A18 (conj A19 (conj B20 (conj B21
          (conj B22 (conj B23 (conj B24 (conj B25 (conj A26 (conj (conj B30 (conj B31 B32)) (conj A28 (conj A29
          (conj B29 (conj eq_refl (conj B33 (conj A33 (conj A34 _)))))))))))))))))))))))))))))))))).
  rewrite AWN. exact A35.
Qed.

Lemma sinv_SEQ : forall s1 s2, sinv (iset_head s1 0) -> InflateIeq.SEQ s1 s2 -> sinv (iset_head s2 0).
Proof.
  intros s1 s2 SI SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ.
  destruct SQ as (EC & ECK & ELN & EOF & EWS & EEX & ELB & EDB & EDY & ALL & AWK & ACD & AWN & ELL & ECL & ECO & EWD
                  & WDW & ESY).
  unfold InflateIeq.icoreq in EC.
  injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                  Elc Edc Enext Esane Eback Eself.
  unfold sinv, tables_ok, ctab_ok, tables_rep, ctab_rep in *. cbv zeta in *. hsimpl. hsimpl_in SI.
  rewrite ?Emode, ?Ewsize, ?Ewhave, ?Ewnext, ?Elc, ?Edc, ?Enext, ?ALL, ?AWK, ?ACD.
  destruct SI as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13).
  split; [exact S1|]. split; [exact S2|]. split; [exact S3|].
  split.
  { intros HC. pose proof (codes_live_codes _ HC) as LC.
    rewrite (ELB (codes_live_lenbits _ HC)), (EDB HC).
    rewrite (tables_okf_ext _ _ _ _ _ (is_codes s2) (is_codes s1)) by exact (ECO LC).
    exact (S4 HC). }
  split.
  { intros HM. assert (LD : InflateIeq.live_dyn (is_mode s1) = true) by (rewrite HM; reflexivity).
    destruct (EDY LD) as (E1 & E2 & E3 & E4). rewrite ?E1, ?E2, ?E3, ?E4.
    destruct (S5 HM) as (X1 & X2 & X3 & X4 & X5).
    split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|].
    intros i Hi. rewrite (ELL HM i Hi). exact (X5 i Hi). }
  split.
  { intros HM. assert (LD : InflateIeq.live_dyn (is_mode s1) = true) by (rewrite HM; reflexivity).
    assert (LC : InflateIeq.live_codes (is_mode s1) = true) by (rewrite HM; reflexivity).
    assert (LB : InflateIeq.live_lenbits (is_mode s1) = true) by (rewrite HM; reflexivity).
    destruct (EDY LD) as (E1 & E2 & E3 & E4). rewrite ?E1, ?E2, ?E3, ?E4, (ELB LB).
    destruct (S6 HM) as (X1 & X2 & X3 & X4 & X5).
    split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
    split; [rewrite (ctab_okf_ext _ _ _ (is_codes s2) (is_codes s1)) by exact (ECO LC); exact X4|].
    intros i Hi. rewrite (ECL HM i ltac:(first [solve [clear - Hi; lia]| lia]) (or_intror (proj2 Hi))). exact (X5 i Hi). }
  split.
  { intros HM. assert (L1 : InflateIeq.live_length s1 = true) by (unfold InflateIeq.live_length; rewrite HM; reflexivity).
    assert (L2 : InflateIeq.live_extra (is_mode s1) = true) by (rewrite HM; reflexivity).
    rewrite (ELN (or_introl L1)), (EEX L2). exact (S7 HM). }
  split.
  { intros HM. assert (L1 : InflateIeq.live_length s1 = true) by (unfold InflateIeq.live_length; rewrite HM; reflexivity).
    rewrite (ELN (or_introl L1)). exact (S8 HM). }
  split.
  { intros HM. assert (L1 : InflateIeq.live_length s1 = true) by (unfold InflateIeq.live_length; rewrite HM; reflexivity).
    assert (L2 : InflateIeq.live_extra (is_mode s1) = true) by (rewrite HM; reflexivity).
    assert (L3 : InflateIeq.live_offset (is_mode s1) = true) by (rewrite HM; reflexivity).
    rewrite (ELN (or_introl L1)), (EEX L2), (EOF L3). exact (S9 HM). }
  split.
  { intros HM. assert (L1 : InflateIeq.live_length s1 = true) by (unfold InflateIeq.live_length; rewrite HM; reflexivity).
    assert (L3 : InflateIeq.live_offset (is_mode s1) = true) by (rewrite HM; reflexivity).
    rewrite (ELN (or_introl L1)), (EOF L3). exact (S10 HM). }
  split.
  { intros HM. assert (L1 : InflateIeq.live_length s1 = true)
      by (unfold InflateIeq.live_length; destruct HM as [HM|HM]; rewrite HM; reflexivity).
    rewrite (ELN (or_introl L1)). exact (S11 HM). }
  split.
  { intros HC. pose proof (codes_live_codes _ HC) as LC. pose proof (S4 HC) as T. pose proof (S12 HC) as (R1 & R2).
    rewrite (ELB (codes_live_lenbits _ HC)), (EDB HC).
    unfold tables_okf in T.
    destruct (is_lencode s1) as [o1| |] eqn:ELC1, (is_distcode s1) as [o2| |] eqn:EDC1;
      cbv beta iota in T; try discriminate T.
    - rewrite !Bool.andb_true_iff, !Z.leb_le, Z.eqb_eq in T. destruct T as (((((G1 & G2) & G3) & G4) & TL) & TD).
      split.
      + eapply (rep_ok_ext LENS _ _ _ o2 TL); [| exact R1]. intros i Hi. cbn [cat]. symmetry. apply (ECO LC).
        first [solve [clear - Hi G1 G2 G3 G4; lia]| lia].
      + eapply (rep_ok_ext DISTS _ _ _ (is_next s1 - o2) TD); [| exact R2].
        intros i Hi. cbn [cat]. symmetry. apply (ECO LC). first [solve [clear - Hi G1 G2 G3 G4; lia]| lia].
    - split; [exact R1| exact R2]. }
  { intros HM. assert (LC : InflateIeq.live_codes (is_mode s1) = true) by (rewrite HM; reflexivity).
    assert (LB : InflateIeq.live_lenbits (is_mode s1) = true) by (rewrite HM; reflexivity).
    rewrite (ELB LB). destruct (S6 HM) as (_ & _ & _ & T & _). pose proof (S13 HM) as R.
    unfold ctab_okf in T. destruct (is_lencode s1) as [o| |] eqn:ELC1; cbv beta iota in T; try discriminate T.
    destruct o; cbv beta iota in T; try discriminate T.
    rewrite Bool.andb_true_iff, Z.leb_le in T. destruct T as (TL & _).
    eapply (rep_ok_ext CODES _ _ _ (is_next s1) TL); [| exact R]. intros i Hi. cbn [cat]. symmetry. apply (ECO LC).
    first [solve [clear - Hi; lia]| lia]. }
Qed.

(** THE CARRIER ON THE TWIN *)
Lemma CAR_SEQ : forall s1 s2, CAR s1 -> InflateIeq.SEQ s1 s2 -> ZiRepP.isk_ranges s2 -> CAR s2.
Proof.
  intros s1 s2 (((SR & BH & WN) & SI & B39 & CK) & WC & WB15 & WL & LX) SQ RG.
  pose proof SQ as SQ'. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ'.
  destruct SQ' as (EC & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AWN & _).
  pose proof EC as EC'. unfold InflateIeq.icoreq in EC'.
  injection EC' as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                   Elc Edc Enext Esane Eback Eself.
  split; [| split; [| split; [| split]]].
  - split; [| split; [| split]].
    + split; [| split].
      * exact (SRNGq_SEQ s1 s2 SR EC AWN RG).
      * hsimpl. hsimpl_in BH. rewrite Ebits, Ehold. exact BH.
      * hsimpl. hsimpl_in WN. rewrite Ewblk, AWN, Ewbits, Ewsize. exact WN.
    + exact (sinv_SEQ s1 s2 SI SQ).
    + hsimpl. hsimpl_in B39. rewrite Ebits. exact B39.
    + unfold cks, ck_adl. intros; exact I.
  - unfold WCL in *. rewrite Ewbits, Ewrap, Emode, Ewblk. exact WC.
  - rewrite Ewbits. exact WB15.
  - unfold WLOW in *. rewrite Ewrap. exact WL.
  - unfold LXSw in *. rewrite Emode, Ewrap, Ewbits, Eflags, Ehd, Eback. exact LX.
Qed.

(** ** the representation's state facts from the carrier (J6U's exit state: CAR by InflateCarInflate.car_p) *)
Lemma isk_ranges_of_car : forall s, CAR s -> ZiRepP.isk_ranges s.
Proof.
  intros s (((SR & BH & _) & _) & _). unfold SRNGq, ARRB in SR. hsimpl_in SR. hsimpl_in BH.
  destruct SR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18
                  & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & (R1 & R2 & R3) & A28 & A29 & A30 & A31 & A32 & _).
  unfold ZiRepP.isk_ranges.
  repeat match goal with |- _ /\ _ => split end.
  all: first [assumption | lia].
Qed.

Lemma isk_inv_of_car : forall s s0 S W, CAR s -> ZiRepP.isk_inv s0 S W ->
  is_window_blk s = is_window_blk s0 -> arr_len (is_window s) = arr_len (is_window s0) -> ZiRepP.isk_inv s S W.
Proof.
  intros s s0 S W (((SR & _ & WN) & SI & _) & _) IV EWB EWL.
  unfold SRNGq in SR. unfold sinv in SI. cbv zeta in SI. hsimpl_in SR. hsimpl_in WN. hsimpl_in SI.
  destruct SR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A34 & _).
  destruct SI as (S1 & S2 & _).
  unfold ZiRepP.isk_inv in *. destruct IV as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8).
  assert (NB : W <> 0 -> is_window_blk s <> None) by (intros HW E; apply HW; apply (proj2 V4); rewrite <- EWB; exact E).
  split; [exact V1|]. split; [exact V2|]. split; [exact V3|].
  split; [rewrite EWB; exact V4|].
  split.
  { intros HW. destruct (V5 HW) as (_ & _ & P1 & P2). pose proof (NB HW) as NB'.
    destruct (is_window_blk s) as [b|]; [| exfalso; apply NB'; reflexivity]. destruct WN as (WL & _).
    split; [lia|]. split; [exact WL|]. rewrite EWL. split; [exact P1| exact P2]. }
  split.
  { destruct (is_window_blk s) as [b|] eqn:EB.
    - destruct WN as (WL & [WS|WS]); [left; exact WS| right].
      split; [intros W0; apply (proj1 V4) in W0; rewrite <- EWB in W0; discriminate W0| rewrite WL; exact WS].
    - left. exact (proj2 WN). }
  split; [intros _; lia| exact A34].
Qed.
