(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/SendModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ScanModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SendModel () := KReplay.lz_vm "##VZI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltb!sC=subC!u4x8Buf_size!t,y;ds_bi_valid!v7,4Init9Datatypes4bool!vW/!sF$5Logic2eq00!tjy<set!tk+!t1y:!t1&buf!v~zset_pending!t0y?!t0-!u>p6ZIface6wrap16!{~>or!uPy9!zZ%buf!tK<6shiftl!ujs7arr_set!uNy>ds!wwx!{@1!t3,!v<s5wrap8!wZ<4landK!#6c>2!sD=8positive01!sKG3!zU=add!yMBr!t0G!tz-!#5L11!vvl5Trees9send_bits!t#l9SendModel4upd4!s~wBINV!#8g73and!#<==2le!y:@1!s`>t!xd=pow!u\v7sb_room!tF<8ltb_spec!#<2;8BoolSpec00K!vM<!uk=>pow_pos_nonneg!w884True!w9>:pow!sf&K!#>%;list02I4!sj&9micromega:ZM!s1';!t#%!vz$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKin!#Ds=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!st8!sI2!slF!{@E3Op205K!v=A!y{=6option!t78!v?35!sJF3!u#I3!uqE3!y$<8B!t<&!sH6!|u-CZ!sT$Checker_sou!#>~-!#KR71!sxA=!sx0!sR6!|,&4find!#8~u=!#GZ$_range'C!#7S68eq_ind_r!#:j<div!sC<7div_pos!sG<Bdiv_lt_upper_boun!#AE<3mul!x}D!#6o%5!sOK7!yPE7!#>@=N!{P8!sg25!uI<?!#Ch$_!vE%w2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition upd4 (s : deflate_state) (pb : arr) (pd bb bv : Z) : deflate_state :=
  set_bi_valid (set_bi_buf (set_pending (set_pending_buf s pb) pd) bb) bv.

Lemma send_bits_shape : forall s v l,
  send_bits s v l = upd4 s (ds_pending_buf (send_bits s v l)) (ds_pending (send_bits s v l))
                           (ds_bi_buf (send_bits s v l)) (ds_bi_valid (send_bits s v l)).
Proof.
  ltac2:(KReplay.run1z (kr_t_SendModel ()) [] "##4Op%1p'2g0000S10g001VS11Q11g0024g002QS12g002nS13f0O2g004MS14f2O1!s4$5oS15Q15g006OS16Q10Q15Q10f0g006iS17g008LS18g009mS19g00;OS1:Q19Q1:Q18f4g00=5S1;g00>LS1<g00>iS1=f4O1g00@IS1>Q1;f3O1Q14f4O1O2O!tQ$S1?g00@iS1@!u-%BAS1AQ1?!s_$CfS1B!s3'EGS1Cg00F]S1DQ1=!s>$S1Eg00G;S1Fg00GYS1GQ!s%4g00H>S1HO1!s$1S1I!tT$4O2S1Jg00HcS1KQ1BQ1JO1Q1FQ!sZ$2O2S1LQ!tp$Q1AQ1LO1!sK$!s-$Cg00I@S1MQ1;Q1E!s^$g00I`S1NQ!s%&!tH+S1O!t@,PQ!t;&P!t;3QQ!su$!vN%2Q13Q14Q1Q!vU&2S1R!s=$K!s=$RO1f2O2Q13O!s,$7Q1?!sB'?!sB%O2n010!s#$20100S1S!sN$8!x2%f4!uM$SO1O2!t_$!s0&=!s0+4!s0&O3!y-$JES1T!yA$!sk-3!sk$!s7,!y6,3!v9$<Q1=!uH%!xz$2!xz%3!xz/U!w'-U!w'&!s-$CQ!xa&UO1S1VQ!x#/W!ve'W!ve3X!su-X!su&X!su&!wu%VO1Q!wY/Y!sr'Y!sr3Z!wY&2!wY0Z!wY,[!wY-[O1f1!wY+S1\!vx+\!vx+\!vx+!s0$O2Q!vq>U!t$'U!t$%O2S1]!s{+]!s{+]!s{+!s0$O2i201bn0112001!xk$1pB2120Q!~J$g00J_f2f1f0O3S1^g00L8f2!tE$^!vP&!s-$=!s-&4!s-$O5O3ei211lpB0121i221v!s1$2i231s!s1$3o").
Qed.

Lemma upd4_tree_fc : forall s pb pd bb bv t, tree_fc (upd4 s pb pd bb bv) t = tree_fc s t.
Proof. intros s pb pd bb bv [| |]; reflexivity. Qed.
Lemma upd4_tree_dl : forall s pb pd bb bv t, tree_dl (upd4 s pb pd bb bv) t = tree_dl s t.
Proof. intros s pb pd bb bv [| |]; reflexivity. Qed.

Lemma sb_tree_fc : forall s v l t, tree_fc (send_bits s v l) t = tree_fc s t.
Proof. intros. rewrite send_bits_shape. apply upd4_tree_fc. Qed.
Lemma sb_tree_dl : forall s v l t, tree_dl (send_bits s v l) t = tree_dl s t.
Proof. intros. rewrite send_bits_shape. apply upd4_tree_dl. Qed.
Lemma sb_Len : forall s v l t n, Len (send_bits s v l) t n = Len s t n.
Proof. intros. unfold Len. rewrite sb_tree_dl. reflexivity. Qed.
Lemma sb_Code : forall s v l t n, Code (send_bits s v l) t n = Code s t n.
Proof. intros. unfold Code. rewrite sb_tree_fc. reflexivity. Qed.
Lemma sb_pbl : forall s v l, arr_len (ds_pending_buf (send_bits s v l)) = arr_len (ds_pending_buf s).
Proof.
  intros s v l. unfold send_bits, put_short, put_byte.
  destruct (Buf_size - l <? ds_bi_valid s); dsred; rewrite ?arr_len_set; reflexivity.
Qed.
Lemma sb_lens : forall s v l, tree_lens s -> tree_lens (send_bits s v l).
Proof. intros s v l H. rewrite send_bits_shape. unfold upd4, tree_lens in *. dsred. exact H. Qed.

Lemma wrap16_szwrap32 : forall x, wrap16 (SymEx2Expr.szwrap 32 x) = wrap16 x.
Proof.
  intros x. rewrite !wrap16_mod'. rewrite <- (mod_pow2_mod_pow2 (SymEx2Expr.szwrap 32 x) 32 16) by lia.
  rewrite SymEx2Expr.szwrap_eqm by lia. apply mod_pow2_mod_pow2. lia.
Qed.

Definition BINV (PBL : Z) (s : deflate_state) : Prop :=
  0 <= ds_bi_valid s <= 16 /\ 0 <= ds_bi_buf s < 2 ^ 16 /\ 0 <= ds_pending s <= PBL.

Definition sb_room (PBL : Z) (s : deflate_state) (l : Z) : Prop :=
  Buf_size - l < ds_bi_valid s -> ds_pending s + 2 <= PBL.

Lemma wrap16_range' : forall z, 0 <= wrap16 z < 2 ^ 16.
Proof. intros z. rewrite wrap16_mod'. apply Z.mod_pos_bound. lia. Qed.

Lemma send_bits_BINV : forall PBL s v l,
  BINV PBL s -> 0 <= l <= 16 -> sb_room PBL s l -> BINV PBL (send_bits s v l).
Proof.
  ltac2:(KReplay.run1z (kr_t_SendModel ()) [] "#$8Kp%1p%2p%3p'2g001VS10g0000S11Q10Q!s4$MPS12f3f2O2g00NhS13Q13g00OCS14g00O_S15g004MS16f3O1O2Q14Q!s2%g00G;S17g00I`S18Q!s%'g00H>S19O1O1O1S1:O1S1;O1S1<O2O2Q!t4$!sn$5g00>iS1=!t&%g00P=S1>Q!s7%g00PYS1?Q17!t#$!sw$S1@Q1<O2S1A!ss+!sp&CfS1B!tt-!s2$f4O2!sO0f2O2S1CQ14f2!sp&D!tI$Q6S1Ef6f5f3O3Q12f7g00J_S1F!s;$4O3O2pB1000!s+%f0!sz+Q16f5!v<-5O1Q!uc5Q1=f6!sL%>!s2&Q!u<2Q1B!sI'4!s2&f7!u7-!sp-7!sp-7!sp97!sp-7O1f8!v#16!sC$f6!ty+Ef:f9f7!ut%;Q1F!s6$8!uo@=f9!tW-9!tW9:!tW-:O1f;!tW19!tW%9!tW-=f<f:O3g00RQg002QS1GQ1<f;O2S1HQ16f=!yH&S3S1I!tM$!s=,!wM&=O1Q1H!sL$24S1J!sI/O3Q1JQ!s{%<O2Q16f>!sx&5oS1KQ!s{&!sG$=O2S1LQ16f?!t,-?O1Q1L!w`36Q1KQ11f1g006iS1Mg008LS1Ng009mS1Og00;OS1PQ1OQ1PQ1NfAg00=5S1Qg00>LQ1=fA!{d$@IQ1Qf@O1Q16fA!u+$2S1RO1S1SO2S1Tg00@iS1U!~,%BAS1VQ1TO1Q1B!s-$g00EGS1Wg00F]Q1=!s;$S1XQ!}l$GYS1YQ!s%6!}p&!s$-2O1O4O2S1Zg00HcS1[!t1$ZO1!}S$9!tj'\Q!t[$Q1VQ1\!tV&!s-$Wg00I@S1]Q1QQ1X!s^&:!t%/^Q!s|&^!s|3_Q!s^$!v$%GQ1<!w+$_!sE%O2S1`!s=$[!s=$`O1f?O!~9%O2S1aQ1MQ1T!sE'T!sE%O2S1bn010!s#$20100S1cO1S1d!xN&d!}x9Q!sL%e!{Y&e!{U6!sI&f!so&ffB!tv%O2f1!yj,>O2S1gQ16f@O1O2f4f0O1!sW$[Q1BfAO1Q1@O2fB!{L%WS1h!t3-!ue&fBO1f@!ud&S1i!tA&i!u28!vb$A!vb-fB!w$'j!uE&j!uE&S1k!s_-[!tb&B!w_/!s0,S1l!tF&lfC!sd%m!u'$T2S1nQ!#7W'o!t1$5!uM$S1p!t+'<!tJ&5!tJ$!#3o-S1q!sK'!sY$rg00TZS1sg00U6S1t!t&%f1O3pB0000i202HapB0120S1uQ1rQ1s!si'!t'/!sF$v!#4u/D!uA%w!#4x%D!#4x%S1x!w=6EO1fC!w=+y!uu&y!w=&f:!s},F!s}%z!s}&G!s}+{p-0p-0!#<{'UZS1|g00V:S1}g00VfS1~g00WRS2!sI&X;S21!s1&dS22Q22g00YCS23O1O1S24O2S25Q!sV$Q!sQ$Q22Q!sD$2!s6'3O2S26O3O3g00YbS27!wr$ZNS28Q1}O1O3S29g00ZnS2:!s8$g00[NS2;!tI%[lS2<Q10f2O2S2=f1g00\JS2>Q10O1O4S2?g00\hS2@!s8$g00]FS2Ag00]jS2B!s;'^US2Cg00_4S2DQ2Dg00_TS2Eg00`4S2FQ!sQ&Q2CQ!sG$Q!sB%XS2G!tX%aCS2H!s1&fS2I!vj$<O2S2Jg00bIS2K!s9$!#>z%2S2LO3S2Mg00blS2NQ!sF&9O2S2OO4g00cSS2PO7g00d3S2QQ2DO1Q2A!tZ:dUS2R!sB:e9S2S!sB7f4O6S2TQ!uX9Q!uS$Q2Lg00e]S2UQ2JO4Q2PO7O7Q!t`AQ!t[9Q!tV:5O6S2V!tVBOQ!tQ/S2W!tT/!t=:!sw@!wl%5O2S2X!t&$!x0&fDS2Y!tA'!wn$ZQ2JO3S2[!tK&!t#B[!tx0O7O8O8O8g00fg!s],EO2S2\g00gIf0f2g00JEQ1Kg00h;S2]!{q$6O!s8&[f!{K$Q2]O3dg00i!t7$15f1O3O4S2^i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__p!sB%6i274__p!sB%7!#30-!#97+!{7$_f0O2Q13f3Q1D!s0%5!s0'!#4c-f3f!~{$`!|/&a!#4a$2a!#4a%!#6u-!#5|,4!s+$5!s+$6!s+$7f0!s~'6fI!#AD'5fGO2fG!s;&f8f=fCO7i287__arith!ux$8i292H0!uL$9i2:1H!s1$:f1f0O2n20!#=#&12!s/&i2;6__sat0!sg$;i2<!s6%1!s6$<Q1hQ1kQ1mg00ifS2b!#;#$!ur+Q!#An$!vT$!#;C%AO!#L^$k!#3L%keS2cQ1Q!#:}$?Q1@!#;g+C!#3=$dO2S2eO2!wF$!#F4&0O2S2fQ1>f0!s{&i2=1z!uH$=Q!#;?$2dQ1oQ1qQ1uQ!#9f/Q!#9f%2g!ti&!#9f'2hQ1pf2!sO,!#98$2i!sO&!#98'2j!#:^/!wR$S2k!#9_%I!sM+lQ1pf?!sO,K!sO%m!sO&L!sO+nQ!#8P%Q!#8F%Q!#7z%Q!#7p%!}7BXQ2N!~>'@O2S2o!#3<'pQ2\Q2^!|6%!|&%!{y%Q1pf0!y2'>2H!{X%>i2?2H!{r%?!y3=!y^%!yYC!yO%!yE'!wT12gQ2h!|6-!xc$!w7&qO2f2Q2iQ!w/%2kQ2l!sQ3J!#Aw$f?Q2mQ2n!}\&!ve4<Q10!}f%r!vj,!#7if3O6Q!#790!whC!#6o%Q2JQ2OO3!#6+&8!wg;!#4Z$!#4D$!#43&3f1Q14f0!#E<'!v3$2_!#B?/!#3A$6!#35-N!}A%!s/$fHO3!xf%!x`%!xZuS2sO4!#E0%!}s%!xX'!~M%C!~M5!}J&tO2S2uO2S2v!#3A$2v!|1$g00lB!sa'2u!~B'!sU$wQ!#FP+!su'E!y4%!#F\&!t:$2q!#6m2S2x!#F#&t!t\0G!t\%y!#F^+!uu$0S2z!#FX0!t#%y!t#0!sN${!#4+;!t&&|!{C$!s;'HO1O2f5!s7,!#3Z%}!#4%%J!#31'~!#4%/L!sM$30Q2n!sb,!s;$fB!sL,!xl$S3!#Lq$=fO!ss'32!|B8!|8E!{QFO!#40&33!|1+33!{TC!sg$f!u0%!}m$34!{?/f0Q1QfPO1f6O2!#4j&@2H!sd%@!{6%!{0B?!{6%!{0Ii2A!#;;$!t<%Ai2B!s6%!|P%BQ2wQ2xQ2zQ!x`5!xQ&!z@-!yv+!xL$O2S35!xd$2}Q!xF%!x7&!sY7M!sY'6!xJ$31Q!x+|N!x+/!#57+37!x+G!u3$!#AQ$>!x3&!x03!uO1Q!uO'8f=!xC'!x={!x3%!x%%S39O4g00lc!#3^-AQ39!xCI!}k$g00mOS3:Q3!#RE$!x=;!}K$Q3:Q36!sN'!x2&!#E5,0Q1|Q1}Q1~Q!#Q-&ml!s-%n!#Zz$7Q!#fk,!s%=;!#\43!#\>,!#QT,4!wA$3!#Ql&5Q!#QT$Q27O2!yo'O3!yq,;!sM$=f!#<F&3O2O4!z,D!s=:p!#MiC!#<?N!#P]$!#_$%2S3;!#<O'!#=7LNQ2L!#=+'O8!tnaOQ2Ng00o>!s4$og00oa!w`%3S3<!tj4!#?yP!#PIA3;Q!#Qt:!u&F10?!s4$LQ3<!#@5,!v1%!#@9C5i2C4__x!s:%C!s+$6!{K1!#=D/!y[$!#33&!#ie1Q1>f!#:I$!#Mt%4f4!#A0'>f3Q3:f4!|^&!#M]EC!#AN4Q!#AN&QO1Q38!#9T&<f5fKO7!#4;~!#4;0O5O4!s0$:!#ac%BO1Q2dO2g010b!s7,Q2sO3O6i2D1W!sV$D!#?N3wQ!#^v/!#ax&E!#ax93=!#Du$3=fFO!#_$%zQ1{!wy,!#9X3?!#9X`!#Vi'oO3!zf$L!{ta33Q2T!#Xjb!#3U$Y!to1!#Mg$!vI,>O3Q3>O3S3?!#XgG3?!uV0!#3]&!|RE!|D44Q1[f!#OC$f!x-$3Q34f3O2!xX2f2!xS9@!xS&@!|}%!#Vl@!|/&BfIO1fJO2fJ!s3'7f>O5!{|-!#J4OO4O4i2E5Hroom!s9$EQ1!#qv1aO1S3A!t{&A!#lv:!sL$B!#3<$3B!~_&!sI-B!sI&C!so&C!#lv+ei2F1!#4D$F!#le'6!#oF$gO!#Kp$!vp/6fA!#nu$S3D!st&D!te8S!t]%1S!t]&S3E!t`/!#X[&4!s2&!t`%S3FO2!#JH9=!#XQ%3G!#I,%C!#I,'H!tr3D!sw%S3I!tr&I!#j-&9!su,E!su%J!su&F!su+K!#]|/29!~Hl!#cH$M!#;3a!}nF!#3H+T!#3M_V!#3MhZ!~|H2Z!#de7!~~NB!#c%44f0Q2_!z[&C!#3$'Cf5!|0/2`!y>%!#bs%!#bcU6fHO!$&H$Q14fF!s0$fF!s>&f7f<fB!#<-/!#[rQhQ3EQ3FQ2bQ1RO1!|133GQ!{k0B!#V>$!|m&DO1fE!{d&3JQ3KQ!#:g[!yA=!{_F!#8F+S3L!#M]+L!xRI!x@'3!#Ro$f0f!#Wy%3Q34Q14f1f2!x%0!wu+f0fIQ1B!wP$=!#[2/!#7VSQ!#7G2bO1S3M!#3l%M!#7G:!sL$N!#5h$3N!#7G7!sI$O!so&O!#7G,!#7B+i2G1bn200212G!tu$0211000!s'$i2H2b!u#%H!s+$GQ12f>Q1Ff=f<f;O3O2S3PeQ3P!sz%Ei2I2Hl!s2$Ii2J3Hpd!s3$Ji2K3Hbb!s3$K!#CiA:i2L3Hbv!s3$L!sSEM1!t@%Mi2N1!s\%Ni2O1s!s1$Oi2P3PBL!s3$Po").
Qed.

Fixpoint sbs_run (s : deflate_state) (cs : list (Z * Z)) : deflate_state :=
  match cs with
  | [] => s
  | (v, l) :: r => sbs_run (send_bits s v l) r
  end.

Fixpoint sbs_ok (PBL : Z) (s : deflate_state) (cs : list (Z * Z)) : Prop :=
  match cs with
  | [] => True
  | (v, l) :: r => 0 <= l <= 16 /\ sb_room PBL s l /\ sbs_ok PBL (send_bits s v l) r
  end.

Lemma sbs_run_app : forall s a b, sbs_run s (a ++ b) = sbs_run (sbs_run s a) b.
Proof. intros s a. revert s. induction a as [|[v l] a IH]; intros; [reflexivity|]. cbn. apply IH. Qed.

Lemma sbs_BINV : forall PBL cs s, BINV PBL s -> sbs_ok PBL s cs -> BINV PBL (sbs_run s cs).
Proof.
  induction cs as [|[v l] cs IH]; intros s HB Hok; [exact HB|].
  cbn in *. destruct Hok as (Hl & Hr & Hok). apply IH; [apply send_bits_BINV; assumption | exact Hok].
Qed.

Lemma sbs_tree_fc : forall cs s t, tree_fc (sbs_run s cs) t = tree_fc s t.
Proof. induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH. apply sb_tree_fc. Qed.
Lemma sbs_tree_dl : forall cs s t, tree_dl (sbs_run s cs) t = tree_dl s t.
Proof. induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH. apply sb_tree_dl. Qed.
Lemma sbs_Len : forall cs s t n, Len (sbs_run s cs) t n = Len s t n.
Proof. intros. unfold Len. rewrite sbs_tree_dl. reflexivity. Qed.
Lemma sbs_Code : forall cs s t n, Code (sbs_run s cs) t n = Code s t n.
Proof. intros. unfold Code. rewrite sbs_tree_fc. reflexivity. Qed.
Lemma sbs_pbl : forall cs s, arr_len (ds_pending_buf (sbs_run s cs)) = arr_len (ds_pending_buf s).
Proof. induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH. apply sb_pbl. Qed.

Definition blc (s : deflate_state) (c : Z) : Z * Z := (Code s TB c, Len s TB c).

Definition st_calls (s : deflate_state) (mn curlen prevlen count : Z) : list (Z * Z) :=
  if count <? mn then repeat (blc s curlen) (Z.to_nat count)
  else if negb (curlen =? 0) then
    (if negb (curlen =? prevlen) then [blc s curlen] else [])
      ++ [blc s REP_3_6; ((if negb (curlen =? prevlen) then count - 1 else count) - 3, 2)]
  else if count <=? 10 then [blc s REPZ_3_10; (count - 3, 3)]
  else [blc s REPZ_11_138; (count - 11, 7)].

Lemma send_tree_rep_sbs : forall k s c count,
  (1 <= k)%nat -> count = Z.of_nat k ->
  send_tree_rep k s c count = sbs_run s (repeat (blc s c) k).
Proof.
  induction k as [|k IH]; intros s c count Hk Hc; [lia|].
  cbn [send_tree_rep repeat sbs_run]. unfold send_dcode, blc.
  destruct k as [|k'].
  - cbn [repeat sbs_run]. replace (count - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
  - replace (count - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    rewrite (IH _ c (count - 1)) by lia.
    unfold blc. rewrite sb_Code, sb_Len. reflexivity.
Qed.

Lemma send_loop_S : forall f s t mc n prevlen nextlen count mx mn,
  1 <= mn ->
  send_tree_loop (S f) s t mc n prevlen nextlen count mx mn =
    if n <=? mc then
      let curlen := nextlen in
      let nextlen' := Len s t (n + 1) in
      let count' := count + 1 in
      if (count' <? mx) && (curlen =? nextlen') then
        send_tree_loop f s t mc (n + 1) prevlen nextlen' count' mx mn
      else
        let '(mx', mn') := tree_counts curlen nextlen' in
        send_tree_loop f (sbs_run s (st_calls s mn curlen prevlen count')) t mc (n + 1)
                       curlen nextlen' 0 mx' mn'
    else s.
Proof.
  intros f s t mc n prevlen nextlen count mx mn Hmn. intros. cbn [send_tree_loop].
  destruct (n <=? mc); [|reflexivity]. cbv zeta.
  destruct ((count + 1 <? mx) && (nextlen =? Len s t (n + 1))); [reflexivity|].
  unfold st_calls.
  destruct (Z.ltb_spec (count + 1) mn) as [C1|C1].
  - destruct (Z_le_gt_dec 0 count).
    + rewrite (send_tree_rep_sbs (Z.to_nat (count + 1)) s nextlen (count + 1)) by lia. reflexivity.
    +
      replace (Z.to_nat (count + 1)) with 0%nat by lia. reflexivity.
  - destruct (negb (nextlen =? 0)).
    + unfold send_dcode, blc. destruct (negb (nextlen =? prevlen)); cbn [sbs_run app]; rewrite ?sb_Code, ?sb_Len; reflexivity.
    + unfold send_dcode, blc. destruct (count + 1 <=? 10); cbn [sbs_run]; reflexivity.
Qed.

Lemma send_loop_0 : forall s t mc n p q c mx mn, send_tree_loop 0 s t mc n p q c mx mn = s.
Proof. reflexivity. Qed.
Lemma send_loop_out : forall f s t mc n p q c mx mn, mc < n -> send_tree_loop f s t mc n p q c mx mn = s.
Proof.
  intros [|f] s t mc n p q c mx mn H; [reflexivity|]. cbn [send_tree_loop].
  destruct (Z.leb_spec n mc); [lia | reflexivity].
Qed.

Fixpoint send_tree_ok (PBL : Z) (fuel : nat) (s : deflate_state) (t : tree_id) (mc n : Z)
         (prevlen nextlen count mx mn : Z) : Prop :=
  match fuel with
  | O => True
  | S f =>
      if n <=? mc then
        let curlen := nextlen in
        let nextlen' := Len s t (n + 1) in
        let count' := count + 1 in
        if (count' <? mx) && (curlen =? nextlen') then
          send_tree_ok PBL f s t mc (n + 1) prevlen nextlen' count' mx mn
        else
          let cs := st_calls s mn curlen prevlen count' in
          let '(mx', mn') := tree_counts curlen nextlen' in
          sbs_ok PBL s cs
          /\ send_tree_ok PBL f (sbs_run s cs) t mc (n + 1) curlen nextlen' 0 mx' mn'
      else True
  end.

