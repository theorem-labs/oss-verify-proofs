(*         (ZD2_U, deflateSetDictionary,           ): model facts for setdict's E1 body (SetDict6uC). (1) avo: fill_window
   and setdict_outer never read strm->avail_out, so they commute with setting it (the call's model has avail_out 0, the
   memory holds the driver's value, and fill_window's representation reads every z_stream scalar). (2) the outer loop's
   invariants across fill_window (DeflInvFw's fwt facts) and across the insert loop (only ins_h, prev, head change).
   Model only: no D6U / DU file. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel DeflateInvKeep DeflateInv DeflInvFw.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_SetDict6uM () := KReplay.lz_vm "#$3YI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC9!tjT3D6U:SetDict6uM3avoC!uXr:set_window!t%f6ZIface8arr_blit!t|s9ds!t{&K!wP?1!uAm6wrap32C56Stdlib6ZArith6BinInt1Z3subI!xf72eq00!tVf9!uv&Lz:slide_hash!t@29Datatypes4bool00!t}=ltb!w[s;ds_strstar!x_t?set_block_!t-x<set!u3~et_match!u3y>ds!t,~!t,$!wA~9ds_inse!t$u:set!t%m!~g&3arrK!~G;!#3wV!#8'2AVO>avo_!~D,!s{o!v0_!s{6<!s{$!|F]!sy6:avo!trpC!uo'!{'a!t$6?avo!s|u@!t~'!vvq!u}+!#31`!wx;!#>z[!vv;!tut!{g+!#@uk<FillWinModel8fw!}j%!#='<prod!#='?eb!sC=add!#6yvw_size!t$s=MIN_LOOKAHEADK!v0A1!wQs7fw_more!vk=eq!#A5tcs_avail_in!t&s7!#B9$mK!#Cv@!vgg!#E>+8read_bufK!s|o6rb_dst!xci!#CI/ds_lookahead!yhs9fw!#@3y=set!u-,!xOB2C!sF;3fst!xlp@fill!#6%%_body!tI=sn!#4Hs>!#OG'!#4MZ!#8O5=avo_!x7_!sz;!z5_!#B3:!#3Q]!sy6A!#;B&!tyw!#3-&!syi?!#?4+!xjn!#@2$!swn<!yc&slide!#3urC!}33_eq!t2f!#Z5-fill!}ls8WIN_INIT!#5{sds_high_water!#3ssset!t,a!y66B!}$'!t#s>avo!v'q!#8C9hig!#\O<3nat!#cp3!sE,7nat_i!#8fg7!tl&=setdict_innerK!tg@1!tg<4negb!#ak?2!sD=8positive03!#fDd7sd_step!u@A2!yKi;!zL$!t?%!u1eB!wQ0!s{j3gzo!ucfGZO>gz!#Y5q!s{+!#Y5nGZO<!s{$!#U=lGZO:gzo!trpC!uo'!#X7pGZO?gzo!s|u@!t~'!vvq!u}+!#W>p!wx'!#Y5k!vv'!tut!{g+!#Y5l!#W2/!|j&_h!t$f!#@w%7arr_ge!#Nrs9MIN_MATCH!t$f!#<l+B!#<l-!}y&!#Wh:6to_na!#OYp;updat!#63[!#DI@!#lT$_!#74iFgzo_!vM6!t'h=gz!#O:pGZO9!#7=%!uwk!~B$!wva!up;!}?_!sz;fw!#;~t!#S$mGZOA!uq'!xgr!ty$!#S$m!xj'!#S$p!#9}'!swn<!xg&!#S$Z!sy6B!wk'!#Mko!#:{&!s{s;!t|$!#HC$".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition avo (s : deflate_state) (c : Z) : deflate_state := set_strm s (cset_avail_out (ds_strm s) c).

(** one pass of setdict's insert loop *)
Definition sd_step (s : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
  let s1 := set_ins_h s h in
  let s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) h)) in
  set_head s2 (arr_set (ds_head s2) h (wrap16 str)).

Lemma setdict_inner_step : forall k s str n,
  setdict_inner (S k) s str n
  = if negb (n - 1 =? 0) then setdict_inner k (sd_step s str) (str + 1) (n - 1) else (sd_step s str, str + 1).
Proof. intros k s str n. reflexivity. Qed.

Create HintDb avo.

Section AVO.
Variable c : Z.

Lemma avo_window_size : forall s, ds_window_size (avo s c) = ds_window_size s. Proof. reflexivity. Qed.
Lemma avo_lookahead : forall s, ds_lookahead (avo s c) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma avo_strstart : forall s, ds_strstart (avo s c) = ds_strstart s. Proof. reflexivity. Qed.
Lemma avo_w_size : forall s, ds_w_size (avo s c) = ds_w_size s. Proof. reflexivity. Qed.
Lemma avo_window : forall s, ds_window (avo s c) = ds_window s. Proof. reflexivity. Qed.
Lemma avo_match_start : forall s, ds_match_start (avo s c) = ds_match_start s. Proof. reflexivity. Qed.
Lemma avo_block_start : forall s, ds_block_start (avo s c) = ds_block_start s. Proof. reflexivity. Qed.
Lemma avo_insert : forall s, ds_insert (avo s c) = ds_insert s. Proof. reflexivity. Qed.
Lemma avo_ins_h : forall s, ds_ins_h (avo s c) = ds_ins_h s. Proof. reflexivity. Qed.
Lemma avo_prev : forall s, ds_prev (avo s c) = ds_prev s. Proof. reflexivity. Qed.
Lemma avo_head : forall s, ds_head (avo s c) = ds_head s. Proof. reflexivity. Qed.
Lemma avo_w_mask : forall s, ds_w_mask (avo s c) = ds_w_mask s. Proof. reflexivity. Qed.
Lemma avo_high_water : forall s, ds_high_water (avo s c) = ds_high_water s. Proof. reflexivity. Qed.
Lemma avo_hash_size : forall s, ds_hash_size (avo s c) = ds_hash_size s. Proof. reflexivity. Qed.
Lemma avo_wrap : forall s, ds_wrap (avo s c) = ds_wrap s. Proof. reflexivity. Qed.
Lemma avo_avail_in : forall s, cs_avail_in (ds_strm (avo s c)) = cs_avail_in (ds_strm s). Proof. reflexivity. Qed.
Lemma avo_update_hash : forall s h x, update_hash (avo s c) h x = update_hash s h x. Proof. reflexivity. Qed.
Lemma avo_set_window : forall s v, set_window (avo s c) v = avo (set_window s v) c. Proof. reflexivity. Qed.
Lemma avo_set_match_start : forall s v, set_match_start (avo s c) v = avo (set_match_start s v) c. Proof. reflexivity. Qed.
Lemma avo_set_strstart : forall s v, set_strstart (avo s c) v = avo (set_strstart s v) c. Proof. reflexivity. Qed.
Lemma avo_set_block_start : forall s v, set_block_start (avo s c) v = avo (set_block_start s v) c. Proof. reflexivity. Qed.
Lemma avo_set_insert : forall s v, set_insert (avo s c) v = avo (set_insert s v) c. Proof. reflexivity. Qed.
Lemma avo_set_head : forall s v, set_head (avo s c) v = avo (set_head s v) c. Proof. reflexivity. Qed.
Lemma avo_set_prev : forall s v, set_prev (avo s c) v = avo (set_prev s v) c. Proof. reflexivity. Qed.
Lemma avo_set_ins_h : forall s v, set_ins_h (avo s c) v = avo (set_ins_h s v) c. Proof. reflexivity. Qed.
Lemma avo_set_lookahead : forall s v, set_lookahead (avo s c) v = avo (set_lookahead s v) c. Proof. reflexivity. Qed.
Lemma avo_set_high_water : forall s v, set_high_water (avo s c) v = avo (set_high_water s v) c. Proof. reflexivity. Qed.
Lemma avo_slide_hash : forall s, slide_hash (avo s c) = avo (slide_hash s) c. Proof. reflexivity. Qed.
Lemma avo_fwi_step : forall s str, fwi_step (avo s c) str = avo (fwi_step s str) c. Proof. reflexivity. Qed.
Lemma avo_sd_step : forall s str, sd_step (avo s c) str = avo (sd_step s str) c. Proof. reflexivity. Qed.

Hint Rewrite avo_window_size avo_lookahead avo_strstart avo_w_size avo_window avo_match_start avo_block_start
  avo_insert avo_ins_h avo_prev avo_head avo_w_mask avo_high_water avo_hash_size avo_wrap avo_avail_in avo_update_hash
  avo_set_window avo_set_match_start avo_set_strstart avo_set_block_start avo_set_insert avo_set_head avo_set_prev
  avo_set_ins_h avo_set_lookahead avo_set_high_water avo_slide_hash avo_fwi_step avo_sd_step : avo.

Local Ltac split_ifs :=
  repeat (autorewrite with avo; cbn [fst snd]; cbv beta iota zeta;
          match goal with |- context [if ?b then _ else _] => destruct b end);
  autorewrite with avo; cbn [fst snd]; cbv beta iota zeta.

Lemma avo_fw_slide : forall s ws more, fw_slide (avo s c) ws more = avo (fw_slide s ws more) c.
Proof. ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##Jvp%1p%2p'2g0000S10g001PS11Q11g001nS12Q!s<$2LS13g003RS14f2g004mS15!sN%6@S16Q13f2p,1cO2S17O1S18g007ZS19Q18f1g0088S1:g009IS1;f1f0O2O1S1<O6S1=O2S1>!sf'?!tD%9fS1@!s1%:@S1Ag00;XS1B!s9%<8S1Cg00<US1Dg00>1S1Eg00?QS1Fg00@nS1Gf0Q1:Q1;g00BNS1Hf0O1f2O2O1O2S1IQ1;Q1DQ1I!s<&2S1J!sT%CmS1KQ1J!s?,LO1S1Mg00ELS1NQ1LO1O2g00FfS1OQ1LQ1MO2Q1Ln010!s#$20101O1Q13Q1AQ!u,$Q1C!t>$EQ1FQ1GQ14f3Q!vf$Q16f3O1Q19!s0&f2!u0%f2f1!vG%PO6O2S1Q!s>%Q1HQ1Q!uD/R!uD'R!u',S!s:$KQ1S!s:,TO1S1UQ1NQ!s1%VO2S1WQ1OQ1TQ1UO2S1XQ1T!u>3!wc'YO3i201dpB0120Q12!u4$HQ1>O1!s1$@!u_$!uh;3!uk1Q13f3!t%%O1S1Z!uw$Zf2Q!ue%!s@%!v$&0f!u6$[!ue%\!ue'\!uQ,]!ue']!s:,^O1S1_!ue$^O1O2!u_$^Q1_O2Q1^!wt5!uV$11z!uV$1Q12g00HAS1`Q16f2O1Q1`!uZOf0Q19f0!uH+S1a!uK/!vX$a!x5/b!uN'b!u:,c!uN'c!s:,dO1S1e!uN$d!uN+dQ1eO2Q1d!uN:21a!uN$2!w~$0!ty$!zE$2!zE,2!zE+2O1f1Q1<!u-%f!u$-fO1!zU'gO2S1h!y4'i!s|$!v=<f0!uT%!}>+2S1j!uS'j!s:,kO1S1l!uS$k!uS+kQ1lO2Q1k!uS-000!uS&!zN1DQ1hO1S1m!zQC3Q1R!wW'[O2S1n!t]'n!t],oO1S1p!t]$o!t]+oQ1pO2Q1o!w28!yU+!w,'FQ1h!t%$mf!xV$qO2S1r!vV's!vV>!vS&K!vS/tO1S1u!t`$t!t`+tQ1uO2Q1t!v?FKQ1rO1S1v!v?@3Q1S!v<0wO1S1x!tF$w!tF+wQ1xO2Q1w!v$IEQ1r!uH$v!v$%yO2S1z!v$'{!v$;f!u?$Nf0!tF&f0!s;&O2f0!uhFNQ1zO1S1|!uh=3Q1T!tV'}O1S1~f0!uZ&}Q1~O2Q1}!uZC!z;%zO1S20!t88f0Q1V!s|'!t-%}!vWIOQ1zQ20O2S2!#75&22!vM7Wf0!s{10!s{1!ug$20Q1|O2S23!s]$B!sl2f!tB+!#:L,4!#3,+4!#3,'4O1f3!#7J%3!#4w%6O2S24!#38+2!sK$!#5:%25!#5:%25!s<&2S26!}-&26!s:,7!sK$7!s[%8!zG'3Q27!s2%!#<Z>f0Q28Q27!#:f8O3f0!vx-AQ1X!#;%'29!vr+!u{&AQ28!s`,!va%g00IOS2:Q10Q29O2!v]&29Q29O3S2;eQ2;e!t%$3Q1X!#;&&g00IiS2<!t?$O6!tR1T!tR,=!tR67!tR3Q!tM&=!tM,=Q2=O3S2>eQ2>!tM%}O1Q2<!t+$O6i231bn0112301!v2%pB2123!y[323Q22Q1{!#@^?23Q21Q1z!#>k92?O3S2@eQ2@e!ya${!z}$g00K>!{2'O6!|?${!v9$LSS2A!|L$O6!}h$!s=%Mf!s:+EQ1sQ1y!sk$O7Q1r!s3$O6Q1KQ1s!sT$PQQ1r!sT%FQ1iQ1q!sT$QgQ1h!s3$!tA&iO1Q2AQ1h!sR%!#=O$f!y|'g!s[$S>Q1f!s3$O6Q18g00TXf!{G$Q1HQ1?!t?$UiQ1>!s:%4Q17Q1=O2S2Bg00W?f2!s5$O6!#>sA2B!|;-B!#<M&O2S2C!|;'C!s<&2S2D!|;'D!s:,EO1S2FQ1NQ2E!#7A&2EQ2FO2Q2E!x542?O3e!tc%g00XTS2GQ17f1f0O3!|r$Gf2!s4%!z2'ei244more!z;$4i252ws!s2$5i261!s1%6o").
Qed.

Lemma avo_read_buf : forall s off size,
  read_buf (avo s c) (RB_window off) size = (avo (fst (read_buf s (RB_window off) size)) c, snd (read_buf s (RB_window off) size)).
Proof.
  intros s off size. destruct s. destruct ds_strm. unfold read_buf, avo. dsr.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; dsr); reflexivity.
Qed.

Lemma avo_fill_window_insert : forall f s str, fill_window_insert f (avo s c) str = avo (fill_window_insert f s str) c.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|].
  rewrite !fill_window_insert_step'. autorewrite with avo.
  destruct (negb (ds_insert s =? 0)); [|reflexivity]. cbv zeta. autorewrite with avo.
  destruct (_ <? MIN_MATCH); [reflexivity | apply IH].
Qed.
Hint Rewrite avo_fw_slide avo_read_buf avo_fill_window_insert : avo.

Lemma avo_fw_insert : forall s, fw_insert (avo s c) = avo (fw_insert s) c.
Proof. intros s. unfold fw_insert. cbv zeta. split_ifs; reflexivity. Qed.
Hint Rewrite avo_fw_insert : avo.

Lemma avo_fill_window_body : forall s ws,
  fill_window_body (avo s c) ws = (avo (fst (fill_window_body s ws)) c, snd (fill_window_body s ws)).
Proof.
  ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "#$#dp%1p%2p%3p'2g0000S10g001PS11g001nS12g00YmS13Q!sA$;XS14O2S15Q!s9$Q11Q15Q14!s5+O2S16g00ZMS17g00ZjS18f0g009IS19g00[GS1:g002LS1;f1p,1cO2S1<O1S1=g00\aS1>O2O2g00<US1?Q!sB%@!s8$^?S1A!t9%g00XTS1BQ1<!t/$^_S1C!sS&DO3g0088S1EQ18Q1Df0O2O1O4Q!sd'Q1<Q1DO4n010!s#$20000!uA$5g00`7S1Fg00`TS1Gg00b0S1Hf1O1O1g007ZS1IO2!ss'4f1g00cHS1JO4!v8/g00chS1K!sF$e>S1L!t\$?f!sm%fTS1M!s{$2O1f0O3!sw+g00h1S1Ng00iKS1Of1!s_$!sS$!uA$2O1S1Pg00jiS1QO4S1Ri201xi212s2i221nn20011!uM$120121122!ud1S1Si232s1i245more1!sZ33124S1T!uA%9fS1UQ15f0!tv+Q1;g00kIS1V!u/+kfS1Wf2f!xz$XO3!xP%g00mDS1Y!s^'XO3O4O3i251ppB0125Q12Q!yo66Q17Q18f0Q19Q1:f1O1Q!y7%!vg&O2S1Z!xF-Bf1f0Q1C!sB$3Q!xp&C!vY+!xt/f1!sO'!xw4S!v&9[!tf$U!tx?1!tx%Q1;f2!{E'\!u+/Q1\O1S1]O2S1^!u0/Q1\!t`$!sG&_!u5,_f1!{#4\Q1_!u-J!ww/Q!wr'f0!wc'Q!w^'f0!w]%!wX-0!sY$!vs&E!uQ$9g00maS1`!||&aQ1M!s1&bO2Q1@!z]%c!t,,0!vQ=!uw,!t/&8!t5+Q1`!v$&d!t0$!s1$eO2S1fQ1]!t3%g!v7%S1h!v:3gO4S1i!v=]!xNCf2!xB+S1jQ1?f2!zK%k!zK02f1!uG/!s\%M!sR%!s[+O1S1lO3S1m!uy'l!uN'n!zm/2Q1l!ziLo!xM4Q1oO3O4S1pO3i261d!xV$6!xV$1!|k+1!{FFf0!{5+]!#5_+1!yB&!uj$g!tM,!wb$!wQ/1!wQ>!tj$71z!tj$7!tj'?!tjGjf0!t[:!wG%f!~_%S1q!tj,!w5%q!|n9q!|nLp!|C&!u#+M!u#Dk!tx>9Q1d!uC%!y8-r!u+3r!u+9r!u+]`!u+af0!{B9s!u03s!u09s!u0WZ!ti$4!u%;!#:M+!u$'3f2!}I03!}I%3!u,'3!u,'tO3S1u!#7j&v!u3'tf!#<o%w!u60;f!u[&S1xQ1t!#7A^!u<BuQ!tI0f3!t=MS1y!~u6y!#8E$f0!xv$6!vO1V!s2'KQ1mQ!#@R&!sA$m!ug'zO1S1{Q1MQ!s1%|O2S1}O1S1~Q1nO3S20O3S2!#Cu&2!tK+1Q!s@%3O!yu%U!uh'5Q1FQ1GQ1HQ1vO!zT$IO2S!vO0vQ1JO4S2!xd0f0Q1R!#A36S26!vA3!wA8!tK2u!tK-7!sY-u!tK&8!ws1K!s@$!vC+uO1S29!v7$u!ym%Q1wO3S2:!tt<;!tt01S2<!wx52<O3O4S2=!#=B5OQ2!#D]%Q22O1Q23O2S2>O2!#<|3!u`$24Q25!uN-Nf0O1Q1QO4S2?!vO2!t>+!#9&'!vB%mO1O1S2@!#3@,!vd&f0!vY&A!t42!ty&!yt0!vW/v!}K$!s-$S2B!vW-CO3S2D!uW&1;Q2D!uN%O1!yj-CO3O2!uh'!uE&!vu1!uB,!#9Z+!u?$S2E!u=327!u3Mf0Q!t}0FO3S2G!t}-G!t}6F!t}WM!t}&H!t}_Q29!#;[$!t}&IO3S2J!t}-J!t}6I!t}Z!#3P62EQ2H!sl%nO3S2KO3S2LO1S2M!uNT2:O3S2N!#JM%Y!s<0O!u$R!|Z%N!|]$!tw%M!sy-K!ux%S2PO1!|e:!t{0f0!|`&Q!|`>FQ2@!|<&R!#48&!sx,!#N50Q1Bf4f3!#:f/4!|A$f4!#:f&4!#:f%2SO3S2T!tv'JO!#9k1N!y332T!}?,2T!}?%2T!#4m&E!v+$Sf3O2O1O3S2UO3S2V!#3y&V!yA0U!vG%!vD,!w?5!#7+<!ui/2TQ!#Se2Q2U!#6C9!#6@2W!#6@5W!#;:&g00IOS2X!sx$5O2!w;&!z%0!th-28!ss68!ss%eQ2:Q16!ts-!x-%!w4<f0O3S2Y!vZ'Y!vZ-f0!vY6!ta:6!ta66!#=j+!wQ%X!tY4P!t$-S2Z!uq,ZQ2ZO3e!u5D!sA'1f1f0O4S2[O3S2\!uE'\!xy0[!uFL1R!#@25R!w%&!|<$2!s+$!tE%2!xp&501!xm%6127S2]pB2125!u:<2N!tu'NO1Q!~~%!w2G;!w26;!tj&i281bn0112801020101!tT$8!#4[%2!w8&O1g00o@S2^Q2PO1O6!#6l&L!sF,10TS2_Q2L!sF%|Q2_!#<W$6Q1{g00LSS2`!s8+!#<v$z!#<v$ag011hS2b!sE+OQ22Q2>O2g013;S2cQ21!s6$O6Q1KQ1zQ!#C/'dg014SS2eQ1mQ1}!s<$O!#Bx32aQ!#^A/!si$!}V4d!}VH!~`>Q2R!sD-m!t16K!~aJf!w}6f!}l'!#Ft?f2!#5d&]Q1eO2S2gO1S2hQ1lO3S2iO3S2j!t&%S2k!{W-!s@$l!#FW>x!#E2,m!u_-x!#E2%nQ!#F2Vf3!s}-o!sX+f3!s|&p!#F01f3!#8='!#Lz/O1Q1tO3S2q!#F&;r!tl1S2s!w,6s!#F&$t!#F&8j!}='kO1Q2lO2S2u!#F&;mQ2nQ!#Em4t!#Em6f2!{t%vQ!#?-2AQ2n!vg-!#AV5!v1-!wl$!}V$xO1S2w!v6-xO3S2y!#Ac,y!}u'!xt-x!#AcEt!#Ea3!#[n$!u-2o!u-Lf0Q!tx0zO3S2{!tx-{!tx6z!txWM!txb!z3&!#E[&!t|$|O3S2}!t|-}!t|6|!t|X!~79?!#_}/O1!~9&~O3S30O1S3!uXU2qO3S32!#Eb2!s<$!u/S!#Eb,30Q18Q3!v#/~!#Eb%34!#Eb;!t{$!#ER4t!#ER/v!#38$35!#3X&!#ER:f4!t5'!#DyCf4!w%,!#Eu-O1Q2SO3S36O3S37!xY&37!xP/36!#Djif4!#9-436!#9-F0S3!#Ct538!#B9'!#Dd%n!#Aq+n!#>u9p!#5o5p!#Dd'qQ16Q!#@AC!ye$!vG$2O1Q3!#DMKr!tJ6r!tJ&!#@<,0!#@<134!zb+2^Q34!#@7,30!sA,_Q30!sA%eQ2_!|Q$6Q1]Q2`!s2'!#;3$\O1O1S39Q2b!s?'OQ2kQ2uO2Q2cQ2j!s1$!#?x%\Q!#<P&3:Q2ef2Q2g!s6$!#?r439!#?r2\!x_6:!x_H!#<N>3!#O6,2!#?q5~!yiJ!#Dp53;!wU5!#Dk,ag015ff1!vT%bQ2_!s2'@Q2`!s2'=g017<!s4'!#{_$Q1cO3g018M!#qx$c!v_/T!ud:[!#HM5[!#Ab'W!#HD$g019`S3<!s4%O6Q1W!t@$O2Q3<!s0&O6i292wspB0129i2:1!s1%:o").
Qed.

Lemma avo_fill_window_loop : forall f s ws, fill_window_loop f (avo s c) ws = avo (fill_window_loop f s ws) c.
Proof.
  induction f as [|f IH]; intros s ws; [reflexivity|]. cbn [fill_window_loop].
  rewrite avo_fill_window_body. destruct (fill_window_body s ws) as [s1 brk]. cbn [fst snd]. cbv beta iota.
  destruct brk; [reflexivity|]. autorewrite with avo. destruct (_ && _); [apply IH | reflexivity].
Qed.

Lemma avo_fill_window_high : forall s, fill_window_high (avo s c) = avo (fill_window_high s) c.
Proof. ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##u#p%1p%2p%3p'2g0000S10g001nS11Q!s1$2LS12g003RS13f0g01;DS14g001PS15g006@S16Q12f0p,1cO2S17O1S18g00ZjS19g00<US1:Q!s>%;g00fTS1<!s6&=O2S1>g0088S1?g00;XS1@Q!t%$<8S1Ag01<WS1Bg009IS1Cg00maS1D!sf&EQ1>O2S1FO2Q1BQ1Fn010!s#$2!uG%GO1g007ZS1HO5S1IO2!tv%!uV%9fS1JQ10Q1@!s+$Ag01>0S1KQ12f1!uH'LO1S1MQ1DQ!s1%NO2S1O!sZ+Q1MQ19Q1:!sE$Q1<!sM&PO2S1QO2S1Rg01?NS1Sf0!sP$Q!sb$5!sb$BQ1CQ1NQ!sP%T!u>&T!u>3UO2S1VO2!tD4QQ1BO2S1WO2S1XQ1SQ13Q1LQ14!t0$6!t[&Y!sV$?!tG-!tD%MO2S1Z!s4$W!s4&[O2Q1ZQ1[!tR3\O1Q1HO5O2S1]!tK$KQ1]O1Q1\O2O2Q1L!sX-100!s401!sE4Q1!uD/Kf1O1Q1Df1O1O2S1^!sB59Q1:!s0%<!sL'_O2S1`!ul%f1!uk+!sL%_!ug1!w0%D!sB&O2S1a!w4&a!u`3b!u`+!tD$_Q1bO2O2S1c!td8_!wJ&dO2S1e!t\:!sU&!wI2D!sC-O2S1f!s<$d!s8-gO2Q1fQ1g!ts3h!wU-i!wU'iO1Q1hO2S1jO2S1kf1!wZ?S1l!sG3!{['mO3i201dpB0120Q!~p$!wx$3f0!uP'8!tA$!}?$n!uP4EQ1nO2S1o!s4$9Q1>!vD&p!s?&qO2Q1oQ1q!uO3r!uO&S1s!}e-Q!}`0!}5+R!w5$2!w80Y!{}$?Q1UO1S1t!vD&!sp'VO2S1u!sf'XQ!}M+Kf0!{3^mO3!vJ-5!su+5!u/1Af0Q1N!~#-f0!~Z$Q!ta,!s9$WO2!uP7f0!}|5f0O2S1v!}{%!s3%wO2Q1vQ1w!vz3x!yK+!xW'y!yQ'yO1Q1x!us\i211z!ux$1!ux+!yD4!v1%!y@5!s?$O2S1z!s8$p!s8-{O2Q1zQ1{!uA1!{c-|!w,7!}#+NO2S1}!s>5QO2S1~!w=/!sA+WO2S20!yo9!}}9N!}g,21!#6L&!s8+2O2Q21Q22!wT223O1S24!z^29f0Q23!zCa1Q11g00HAS25Q16!w=$2!vA2!v2+~!u`4!zR$Q!|H7!sZ&!v<6f0!v;'!uH+S26!uK+Q1KQ26O1!uQ_i221a!uV$2!yy':!|s8!x]69f0Q1PO2S27!|h8!#7L$27!#9&6NQ27O2S28O2Q1BQ28!x639!|d2Q19Q27Q29!ua%!#9%427!#5c$2:!t[>!z&6!ys%2:!ys-;!ys&;!tc3<!|1,2=!wN1=O1Q2<!yye!td$<!wIL!#=V%f0O2S2>!wM?>!wM:>O2S2?!wM&?!uh3@!wM7>Q2@!wM<!#:2%2A!wMXA!wM-B!wM&B!tc3C!wM-D!wM1DO1Q2C!wMjD!#9e8!tq&f0!ux,`!ua=!#Ai5f0!#Ad$2E!w=&E!uX3F!w=61_Q2F!w=/e!v~O!tD%!vz+GQ1gO2Q!s-$!tK3H!v}-I!v}1IO1Q2H!v}g!#A0$S!#:m/!#6S$!{;%!s0$<!#:P%2J!#EN80O1Q2JO2S2K!vh&K!uC3L!uC-M!z_$JQ2LO2S2NO2S2O!#=J%2P!ta$!xV/!#GU'`f0!w94i!v6'j!v%A0!#@gE!v%>!#=t8D!sC-O2S2Q!#D>%2J!}2&R!sC-SO2Q2QQ2S!v83T!v8-U!xO'UO1Q2TO2S2VO2S2W!v='X!v=>!u5$c!sP'Y!vJ+f0!uq10!y;20!v8AA!uu+D!uB'Z!t&$@!tW/f!}N12!yW+!s0$<f2!s`%[O2S2\!w/,2!w/,2O1Q2[!yw9!sB%O2S2]O2S2^!yz$]!vh3_O!#LJ-2[Q2_O2O2S2`!v3'a!ts72[!wu&bO2S2c!tk<!sX'!xt4!sC,O2S2dQ1CQ2b!s8-eO2Q2dQ2e!u#3f!xi-g!xi'gO1Q2f!u/%h!{E'2f!#FT&2i!wr1S2j!~Q2!sH3!uG$!wj02\Q2`!s2'cQ2hf2!s{3k!s{1!sG3!t[%O!|8$`!x|9!vd'3!vd,3!y++!s0$<f3!v?%l!xd93O1Q2lO2S2m!#3]%m!v`3n!xa1lQ2n!vX%o!vX'!x^-!tM&2l!x^&pO2S2q!tx=!sX&!x^4!sC,O2S2r!x^$p!s8-sO2S2tQ2rQ2s!u#3u!xa-v!xa'vO1Q2u!u/%w!xV'xQ12f3!s4'y!wF1!xa2!xP-2o!xG'qQ2wf3!s^?!x4-2^!x41!v2'4!v2,4!x++!s0$<f4!ue%z!vA+f0!x',4O1Q2zO!#J73{!wx1zQ2{O2!#Nr'2|Q2|O3f0g00IOS2}!t[0!wg2!yN&B!sx,2p!sp,~O2!uC&2~Q2~O3S30eQ30eQ!s|G2m!yp4m!tv-31!t++31Q31O3S32eQ32ei231bn0112301!w,&B2123!t['aQ2aO3S33eQ33eQ2c!|MA!wG3K!s,%!zS4!sC,O2S34!#:%&z!{R$!s@-5O2Q34Q35!w_236!zX,37!zX&37O1Q36!zX$38!#4;+4!s1%!#3n<38f4!#38;2t!z&95!ua,5!uD%5!ua-f0!u`&!sB,O2!u]&!zU%!s?$<!s?'!um&!s4$!ub3!#LD+S3:!ub':O1Q39!xS/;Q3;!u$%}!{{@!wZ+34!t#-<!t#'<O1Q34!t#/=!yT,=Q3=O3S3>eQ3>e!t8M5!t8-?!t8'?O1Q35!t8/@!t8,@Q3@O3S3AeQ3Ae!za?xQ2xO3S3BeQ3B!tb'2y!|_,yQ2yO3S3CeQ3C!sq10!sq1jQ12Q2k!xl'S3DeQ3D!tL?!#7X%`Q!#@Q,!v/$!sk&!#FpC2Q1l!t>,EeQ3E!vv+L!u:+1LQ1LO3S3FeQ3F!u:?!#6M%Z!t\'!#AG'2JO2S3GQ2P!sA5RO2S3HQ2XQ17!t}A7!|T:!t@,3GQ2!#aL&3HQ2Wf0!sy?!sD3!xy'IO3S3JeQ3J!#Ge&2U!vq&2VO2g01@mS3KQ2U!s6$O6!sL'M!sL'NO2Q3KQ2M!s1$O6Q1Eg015ff0O1O6Q1=g010T!s4';g00LS!s4'8g00TX!s4'K!u]$|!wm&1g01BFS3LQ1|!sF%nQ3L!sR'3Q17Q1sO2S3Mg00W?S3Nf0!s8$!sE,IO2S3OQ!s@%I!s@%!ye/AQ1nQ1E!#>P/nQ1!#TY%3O!|P$>Q1G!#SW1nQ1p!sJ&M!|t'MO1Q1r!sO%!xKR3IO3e!th%g01C[S3PQ17O!zt$3Pf0O!#=&'ei241spB0124o").
Qed.

Lemma avo_fill_window : forall s, fill_window (avo s c) = avo (fill_window s) c.
Proof. intros s. unfold fill_window. rewrite avo_w_size, avo_fill_window_loop. apply avo_fill_window_high. Qed.
Hint Rewrite avo_fill_window : avo.

Lemma avo_setdict_inner : forall k s str n,
  setdict_inner k (avo s c) str n = (avo (fst (setdict_inner k s str n)) c, snd (setdict_inner k s str n)).
Proof.
  ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##8Jp%1p'2g01E9S10g01EXQ10g0000S11g001PS12Q12g009fS13g00YmQ11Q12O2S14g01F9S15f3g002LS16f2p,1cO2S17f1f0O4g00^?S18!s\%Q16g00kIS19!s7'5f3f2!sR%S1:O3!sf%g00mDS1;!sL':O3O4O3i201npB1120i213str!s3$1i221s!s1$2S1<i231kpB0123!sf'2g00IOS1=Q14Q!t\-Q!tW-g01GR!tZ,>!tZ'Q!tU,>!tU$2!t&$0!s+$1!s+$2Q10Q1<!t</1nS1?Q14g00;XS1@!s1$1H1S1Ag00`7S1Bg009IS1Cf0g01HOS1Dg01HmS1EO1O2S1Fg007ZS1GO2O1S1HQ15f4g01IRS1IQ17f!sL$Jg00ZjS1Kf1Q1DQ!sc'LQ1FO!ub/JQ1LO4n010!s#$20000!v+$3Q14f0!v4>J\S1Mf5O1!wq%O4S1N!v;6N!wj'41p!v4$4Q!ux$Q!us$Q!u6&Q1I!sk$2S1OQ!tt5O!tt?!sp'AQ1BQ1C!ug1PQ!vG'QQ15f5Q1IQ16f!tv&f!zp$RQ1Kf2!s\/SQ1P!tO0RQ1S!tO5!v:6f0!uz4f0!uy%!ut-1!sY$O!sO'1!u?1!tx%f0Q!tV3!s9$!tUH!sq1Q1If3!ub%T!s{4Q!s:$O4S1U!t#1S1V!x>6V!x>'51d!uH$5!x2$@!s%$!u<,f0Q15f6!tb$If4f3O2S1W!~e'XQ1Kf3!w8/YQ1C!wJ1Z!tr0XQ1Y!upN!tM+WQ1YQ!sr2W!sr6S1[!uc6[!uc%f0f4Q!vY+3Q!#37>U!sm6U!#3#$i261bn0112601!tE%pB2126Q1Jg01K;!{i%O6Q15Q1Mf4O1!#4#&g01LMS1\f4!s8'!sL/Q!#6V&Q1\f4!s4+O6!#4A4i272IH!s2$7!#5c$f0O4!s0%o").
Qed.

Lemma avo_setdict_outer : forall f s, setdict_outer f (avo s c) = avo (setdict_outer f s) c.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [setdict_outer]. autorewrite with avo.
  destruct (MIN_MATCH <=? ds_lookahead s); [|reflexivity]. cbv zeta.
  rewrite avo_setdict_inner. destruct (setdict_inner _ s _ _) as [s1 str1]. cbn [fst snd]. cbv beta iota.
  autorewrite with avo. apply IH.
Qed.
End AVO.

(* ===================================================================== *)
(** ** the same for set_gzhead: srep_at's struct holds the gzhead pointer, the model an id *)

Definition gzo (s : deflate_state) (c : Z) : deflate_state := set_gzhead s c.

Create HintDb gzo.

Section GZO.
Variable c : Z.

Lemma gzo_window_size : forall s, ds_window_size (gzo s c) = ds_window_size s. Proof. reflexivity. Qed.
Lemma gzo_lookahead : forall s, ds_lookahead (gzo s c) = ds_lookahead s. Proof. reflexivity. Qed.
Lemma gzo_strstart : forall s, ds_strstart (gzo s c) = ds_strstart s. Proof. reflexivity. Qed.
Lemma gzo_w_size : forall s, ds_w_size (gzo s c) = ds_w_size s. Proof. reflexivity. Qed.
Lemma gzo_window : forall s, ds_window (gzo s c) = ds_window s. Proof. reflexivity. Qed.
Lemma gzo_match_start : forall s, ds_match_start (gzo s c) = ds_match_start s. Proof. reflexivity. Qed.
Lemma gzo_block_start : forall s, ds_block_start (gzo s c) = ds_block_start s. Proof. reflexivity. Qed.
Lemma gzo_insert : forall s, ds_insert (gzo s c) = ds_insert s. Proof. reflexivity. Qed.
Lemma gzo_ins_h : forall s, ds_ins_h (gzo s c) = ds_ins_h s. Proof. reflexivity. Qed.
Lemma gzo_prev : forall s, ds_prev (gzo s c) = ds_prev s. Proof. reflexivity. Qed.
Lemma gzo_head : forall s, ds_head (gzo s c) = ds_head s. Proof. reflexivity. Qed.
Lemma gzo_w_mask : forall s, ds_w_mask (gzo s c) = ds_w_mask s. Proof. reflexivity. Qed.
Lemma gzo_high_water : forall s, ds_high_water (gzo s c) = ds_high_water s. Proof. reflexivity. Qed.
Lemma gzo_hash_size : forall s, ds_hash_size (gzo s c) = ds_hash_size s. Proof. reflexivity. Qed.
Lemma gzo_wrap : forall s, ds_wrap (gzo s c) = ds_wrap s. Proof. reflexivity. Qed.
Lemma gzo_avail_in : forall s, cs_avail_in (ds_strm (gzo s c)) = cs_avail_in (ds_strm s). Proof. reflexivity. Qed.
Lemma gzo_update_hash : forall s h x, update_hash (gzo s c) h x = update_hash s h x. Proof. reflexivity. Qed.
Lemma gzo_set_window : forall s v, set_window (gzo s c) v = gzo (set_window s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_match_start : forall s v, set_match_start (gzo s c) v = gzo (set_match_start s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_strstart : forall s v, set_strstart (gzo s c) v = gzo (set_strstart s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_block_start : forall s v, set_block_start (gzo s c) v = gzo (set_block_start s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_insert : forall s v, set_insert (gzo s c) v = gzo (set_insert s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_head : forall s v, set_head (gzo s c) v = gzo (set_head s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_prev : forall s v, set_prev (gzo s c) v = gzo (set_prev s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_ins_h : forall s v, set_ins_h (gzo s c) v = gzo (set_ins_h s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_lookahead : forall s v, set_lookahead (gzo s c) v = gzo (set_lookahead s v) c. Proof. reflexivity. Qed.
Lemma gzo_set_high_water : forall s v, set_high_water (gzo s c) v = gzo (set_high_water s v) c. Proof. reflexivity. Qed.
Lemma gzo_slide_hash : forall s, slide_hash (gzo s c) = gzo (slide_hash s) c. Proof. reflexivity. Qed.
Lemma gzo_fwi_step : forall s str, fwi_step (gzo s c) str = gzo (fwi_step s str) c. Proof. reflexivity. Qed.
Lemma gzo_sd_step : forall s str, sd_step (gzo s c) str = gzo (sd_step s str) c. Proof. reflexivity. Qed.

Hint Rewrite gzo_window_size gzo_lookahead gzo_strstart gzo_w_size gzo_window gzo_match_start gzo_block_start
  gzo_insert gzo_ins_h gzo_prev gzo_head gzo_w_mask gzo_high_water gzo_hash_size gzo_wrap gzo_avail_in gzo_update_hash
  gzo_set_window gzo_set_match_start gzo_set_strstart gzo_set_block_start gzo_set_insert gzo_set_head gzo_set_prev
  gzo_set_ins_h gzo_set_lookahead gzo_set_high_water gzo_slide_hash gzo_fwi_step gzo_sd_step : gzo.

Local Ltac split_ifs :=
  repeat (autorewrite with gzo; cbn [fst snd]; cbv beta iota zeta;
          match goal with |- context [if ?b then _ else _] => destruct b end);
  autorewrite with gzo; cbn [fst snd]; cbv beta iota zeta.

Lemma gzo_fw_slide : forall s ws more, fw_slide (gzo s c) ws more = gzo (fw_slide s ws more) c.
Proof. ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##Jvp%1p%2p'2g0000S10g001PS11Q11g001nS12Q10g01MbS13g003RS14f2g004mS15!sN%6@S16Q13f2p,1cO2S17O1S18g007ZS19Q18f1g0088S1:g009IS1;f1f0O2O1S1<O6S1=O2S1>!sf'?!tD$09fS1@!s1%:@S1Ag00;XS1B!s9%<8S1Cg00<US1Dg00>1S1Eg00?QS1Fg00@nS1Gf0Q1:Q1;g00BNS1Hf0O1f2O2O1O2S1IQ1;Q1DQ1I!s<&2S1J!sT%CmS1KQ1J!s?,LO1S1Mg00ELS1NQ1LO1O2g00FfS1OQ1LQ1MO2Q1Ln010!s#$20101O1Q13Q1AQ!u,$Q1C!t>$EQ1FQ1GQ14f3Q!vf$Q16f3O1Q19!s0&f2!u0%f2f1!vG%PO6O2S1Q!s>%Q1HQ1Q!uD/R!uD'R!u',S!s:$KQ1S!s:,TO1S1UQ1NQ!s1%VO2S1WQ1OQ1TQ1UO2S1XQ1T!u>3!wc'YO3i201dpB0120Q12!u4$HQ1>O1!s1$@!u_$!uh;3!uk1Q13f3!t%%O1S1Z!uw$Zf2Q!ue%!s@%!v$&0f!u6$[!ue%\!ue'\!uQ,]!ue']!s:,^O1S1_!ue$^O1O2!u_$^Q1_O2Q1^!wt5!uV$11z!uV$1Q12g00HAS1`Q16f2O1Q1`!uZOf0Q19f0!uH+S1a!uK/!vX$a!x5/b!uN'b!u:,c!uN'c!s:,dO1S1e!uN$d!uN+dQ1eO2Q1d!uN:21a!uN$2!w~$0!ty$!zE$2!zE,2!zE+2O1f1Q1<!u-%f!u$-fO1!zU'gO2S1h!y4'i!s|$!v=<f0!uT%!}>+2S1j!uS'j!s:,kO1S1l!uS$k!uS+kQ1lO2Q1k!uS-000!uS&!zN1DQ1hO1S1m!zQC3Q1R!wW'[O2S1n!t]'n!t],oO1S1p!t]$o!t]+oQ1pO2Q1o!w28!yU+!w,'FQ1h!t%$mf!xV$qO2S1r!vV's!vV>!vS&K!vS/tO1S1u!t`$t!t`+tQ1uO2Q1t!v?FKQ1rO1S1v!v?@3Q1S!v<0wO1S1x!tF$w!tF+wQ1xO2Q1w!v$IEQ1r!uH$v!v$%yO2S1z!v$'{!v$;f!u?$Nf0!tF&f0!s;&O2f0!uhFNQ1zO1S1|!uh=3Q1T!tV'}O1S1~f0!uZ&}Q1~O2Q1}!uZC!z;%zO1S20!t88f0Q1V!s|'!t-%}!vWIOQ1zQ20O2S2!#75&22!vM7Wf0!s{10!s{1!ug$20Q1|O2S23!s]$B!sl2f!tB+!#:L,4!#3,+4!#3,'4O1f3!#7J%3!#4w%6O2S24!#38+2!sK$!#5:%25!#5:%25!s<&2S26!}-&26!s:,7!sK$7!s[%8!zG'3Q27!s2%!#<Z>f0Q28Q27!#:f8O3f0!vx-AQ1X!#;%'29!vr+!u{&AQ28!s`,!va%g00IOS2:Q10Q29O2!v]&29Q29O3S2;eQ2;e!t%$3Q1X!#;&&g01NhS2<!t?$O6!tR1T!tR,=!tR67!tR3Q!tM&=!tM,=Q2=O3S2>eQ2>!tM%}O1Q2<!t+$O6i231bn0112301!v2%pB2123!y[323Q22Q1{!#@^?23Q21Q1z!#>k92?O3S2@eQ2@e!ya${!z}$g01P=!{2'O6!|?${!v9$QRS2A!|L$O6!}h$!s=%Re!s:+EQ1sQ1y!sk$T6Q1r!s3$O6Q1KQ1s!sT$UPQ1r!sT%FQ1iQ1q!sT$VfQ1h!s3$!tA&iO1Q2AQ1h!sR%!#=O$f!y|'g!s[$X=Q1f!s3$O6Q18g01YWf!{G$Q1HQ1?!t?$ZhQ1>!s:%4Q17Q1=O2S2Bg01\>f2!s5$O6!#>sA2B!|;-B!#<M&O2S2C!|;'C!s<&2S2D!|;'D!s:,EO1S2FQ1NQ2E!#7A&2EQ2FO2Q2E!x542?O3e!tc%g00XTS2GQ17f1f0O3!|r$Gf2!s4%!z2'ei244more!z;$4i252ws!s2$5i261!s1%6o").
Qed.

Lemma gzo_read_buf : forall s off size,
  read_buf (gzo s c) (RB_window off) size = (gzo (fst (read_buf s (RB_window off) size)) c, snd (read_buf s (RB_window off) size)).
Proof.
  intros s off size. destruct s. destruct ds_strm. unfold read_buf, gzo. dsr.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; dsr); reflexivity.
Qed.

Lemma gzo_fill_window_insert : forall f s str, fill_window_insert f (gzo s c) str = gzo (fill_window_insert f s str) c.
Proof.
  induction f as [|f IH]; intros s str; [reflexivity|].
  rewrite !fill_window_insert_step'. autorewrite with gzo.
  destruct (negb (ds_insert s =? 0)); [|reflexivity]. cbv zeta. autorewrite with gzo.
  destruct (_ <? MIN_MATCH); [reflexivity | apply IH].
Qed.
Hint Rewrite gzo_fw_slide gzo_read_buf gzo_fill_window_insert : gzo.

Lemma gzo_fw_insert : forall s, fw_insert (gzo s c) = gzo (fw_insert s) c.
Proof. ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##L#p%1p%2p'2g0000S10g001nS11Q10g01MbS12g01]SS13f0g01^mS14g001PS15g006@S16Q12f0p,1cO2S17O1S18g009IS19g00<US1:Q!s>%;g00ELS1<!s6&=O2S1>O3S1?O2S1@!sk'A!tN$09fS1B!s1%;XS1C!s1%ZMS1Dg01`?S1Eg00ZjS1Fg00fTS1GQ12f1!sm'HO1S1IQ1<Q!s1%JO2O2S1Kg01aYS1Lg01c9S1M!sH$!uW%cYS1N!s0$e2S1Of0O1Q14Q15Q16!s3%FQ19Q1:!sy&PQ1JO2S1Qg01HOS1Rg01HmS1SO1O2S1TO3O3O2S1UO1O1Q1UQ1QO3Q1Hn010!s#$20100Q12Q!uU$Q1DQ1E!t3$Gf!sX$<f1O1!u-%VQ1LQ!t|'Q13f!ti-!sR$9Q1:!s\0S1W!tM%XQ1NQ1XQ1OQ1X!uI-!s4&FQ1WQ1RQ!u,%!u&'YO1O1S1ZQ1YQ1WO3S1[f1!u/1!w0'\O3i201dpB0120Q!yW$!uK$3Q1@!tJ$A!tJ$AO1S1]!tM-A!tM&>!tM,S1^O3S1_O3S1`O2!t1%!sv$B!s+$!vF%K!v'+f0O1O1f0!vy6000Q1\O3!te-5!t\$@Q1]Q1_O3!s7$!s~9!u6'!w-/!xd&a!t:$O2S1bf0!tq'S1c!xS%c!xS;!vD$11z!t]$1!t]'OQ1@O1!tWFb!u1$bf0!t]-2Q1b!tM%O1Q!z,'!t^'d!t^%d!t^>!tY1!vj$!tX4!zQ+If0O2O2!v@?a!zD$Pf0O2S1e!vB%f!u-$f!u`$f!z;02Q1f!u4,FQ1e!zD3!uA'g!uA%gQ1e!uAJ!th&!vK+8!th$;!yG'2S1h!tm%i!tm$i!tm$i!tm3i!tm0h!|35j!vO@!}v0k!vW%!w&%!vX;!}r-l!t0%m!tn$m!tn$m!tn3m!tn0l!|T/n!v`/Q1l!vVDg00HAS1o!#5A'o!uM1k!#4-9f0Q!tz'p!tz$p!tz$p!tz3p!tz,!tj&S1q!xF%2Q1q!twDi221a!t|$2!xT$o!t#$!xQ-!u,&!xF&r!u9N!#6A'!u>&s!u>$s!u>$sO!u^-!u/+t!u/+t!w$I2!zX':!|s8!thD9f0!y2-u!tT%v!tv$v!tv$v!w60v!y%&u!zq5w!u1+w!u1'u!|cIG!~~?!tn-!#3&%Z!t3$Y!t3'W!t3F!#9+$!v$1!xN39!vb+!~%+x!uP%y!v,$y!v,$y!v,0y!v,&x!v,5z!#;,${Q1zQ1xO3S1|!#3|&}!t_$!ub/Vf0!#9Y@!#=V,!tq/O2S1~!sk$C!sw/f!uf72!uf,2!uf+!s0$<f2!uf$20!u1$21Q1NQ21Q1OQ21!uf/!s4%FQ20!uf422!xm$22Q20O3S23!we'2f!#32%!#@&9f0Q23f2!#>?6O3f0g00IOS24!x2'[!vc&25O2!ui&25Q25O3S26eQ!s&$!sS%H!sG+1HQ1HO3S27eQ27ei231bn0112301!t>&B2123!wZ1~Q1}Q17!#B1;~Q1|f0!#@G728O3S29eQ29e!wM${!s^$z!v2'xO3g01fKQ!y5,O6Q1G!#F>$2:g01gh!xP$6Q1;g01QR!s4'!#5J$r!#5J&g01YWS2;Q1r!sF%8Q2;!sR'!#<8$j!sR-ReS2<Q1j!sF%=Q2<!sR']g01i<Q1@!s5%`g01jL!#@`,O6!y]$AQ1`O2g01kbS2=!sF$`O2!sC&7Q1?O2S2>Q2=f0!s3$O6!#:b82:Q1=!#>413Q2>!z8$>!z8$>!z80!s4$^!z''?!z'%?Q1>O3!wk528O3eQ!#I[&h1S2@!vy$Q12Q2@f0O!#IB%O3ei241s!|t$4o").
Qed.
Hint Rewrite gzo_fw_insert : gzo.

Lemma gzo_fill_window_body : forall s ws,
  fill_window_body (gzo s c) ws = (gzo (fst (fill_window_body s ws)) c, snd (fill_window_body s ws)).
Proof.
  ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "#$#dp%1p%2p%3p'2g0000S10g001PS11g001nS12g00YmS13Q!sA$;XS14O2S15Q!s9$Q11Q15Q14!s5+O2S16g00ZMS17g00ZjS18f0g009IS19g00[GS1:g01MbS1;f1p,1cO2S1<O1S1=g00\aS1>O2O2g00<US1?Q!sB%@!s8$^?S1A!t9%g00XTS1BQ1<!t/$^_S1C!sS&DO3g0088S1EQ18Q1Df0O2O1O4Q!sd'Q1<Q1DO4n010!s#$20000!uA$5g00`7S1Fg00`TS1Gg00b0S1Hf1O1O1g007ZS1IO2!ss'4f1g00cHS1JO4!v8/g00chS1K!sF$e>S1L!t\$?f!sm%fTS1M!s{$2O1f0O3!sw+g00h1S1Ng00iKS1Of1!s_$!sS$!uA$2O1S1Pg00jiS1QO4S1Ri201xi212s2i221nn20011!uM$120121122!ud1S1Si232s1i245more1!sZ33124S1T!uA%9fS1UQ15f0!tv+Q1;g00kIS1V!u/+kfS1Wf2f!xz$XO3!xP%g00mDS1Y!s^'XO3O4O3i251ppB0125Q12Q!yo66Q17Q18f0Q19Q1:f1O1Q!y7%!vg&O2S1Z!xF-Bf1f0Q1C!sB$3Q!xp&C!vY+!xt/f1!sO'!xw4S!v&9[!tf$U!tx?1!tx%Q1;f2!{E'\!u+/Q1\O1S1]O2S1^!u0/Q1\!t`$!sG&_!u5,_f1!{#4\Q1_!u-J!ww/Q!wr'f0!wc'Q!w^'f0!w]%!wX-0!sY$!vs&E!uQ$9g00maS1`!||&aQ1M!s1&bO2Q1@!z]%c!t,,0!vQ=!uw,!t/&8!t5+Q1`!v$&d!t0$!s1$eO2S1fQ1]!t3%g!v7%S1h!v:3gO4S1i!v=]!xNCf2!xB+S1jQ1?f2!zK%k!zK02f1!uG/!s\%M!sR%!s[+O1S1lO3S1m!uy'l!uN'n!zm/2Q1l!ziLo!xM4Q1oO3O4S1pO3i261d!xV$6!xV$1!|k+1!{FFf0!{5+]!#5_+1!yB&!uj$g!tM,!wb$!wQ/1!wQ>!tj$71z!tj$7!tj'?!tjGjf0!t[:!wG%f!~_%S1q!tj,!w5%q!|n9q!|nLp!|C&!u#+M!u#Dk!tx>9Q1d!uC%!y8-r!u+3r!u+9r!u+]`!u+af0!{B9s!u03s!u09s!u0WZ!ti$4!u%;!#:M+!u$'3f2!}I03!}I%3!u,'3!u,'tO3S1u!#7j&v!u3'tf!#<o%w!u60;f!u[&S1xQ1t!#7A^!u<BuQ!tI0f3!t=MS1y!~u6y!#8E$f0!xv$6!vO1V!s2'KQ1mQ!#@R&!sA$m!ug'zO1S1{Q1MQ!s1%|O2S1}O1S1~Q1nO3S20O3S2!#Cu&2!tK+1Q!s@%3O!yu%U!uh'5Q1FQ1GQ1HQ1vO!zT$IO2S!vO0vQ1JO4S2!xd0f0Q1R!#A36S26!vA3!wA8!tK2u!tK-7!sY-u!tK&8!ws1K!s@$!vC+uO1S29!v7$u!ym%Q1wO3S2:!tt<;!tt01S2<!wx52<O3O4S2=!#=B5OQ2!#D]%Q22O1Q23O2S2>O2!#<|3!u`$24Q25!uN-Nf0O1Q1QO4S2?!vO2!t>+!#9&'!vB%mO1O1S2@!#3@,!vd&f0!vY&A!t42!ty&!yt0!vW/v!}K$!s-$S2B!vW-CO3S2D!uW&1;Q2D!uN%O1!yj-CO3O2!uh'!uE&!vu1!uB,!#9Z+!u?$S2E!u=327!u3Mf0Q!t}0FO3S2G!t}-G!t}6F!t}WM!t}&H!t}_Q29!#;[$!t}&IO3S2J!t}-J!t}6I!t}Z!#3P62EQ2H!sl%nO3S2KO3S2LO1S2M!uNT2:O3S2N!#JM%Y!s<0O!u$R!|Z%N!|]$!tw%M!sy-K!ux%S2PO1!|e:!t{0f0!|`&Q!|`>FQ2@!|<&R!#48&!sx,!#N50Q1Bf4f3!#:f/4!|A$f4!#:f&4!#:f%2SO3S2T!tv'JO!#9k1N!y332T!}?,2T!}?%2T!#4m&E!v+$Sf3O2O1O3S2UO3S2V!#3y&V!yA0U!vG%!vD,!w?5!#7+<!ui/2TQ!#Se2Q2U!#6C9!#6@2W!#6@5W!#;:&g00IOS2X!sx$5O2!w;&!z%0!th-28!ss68!ss%eQ2:Q16!ts-!x-%!w4<f0O3S2Y!vZ'Y!vZ-f0!vY6!ta:6!ta66!#=j+!wQ%X!tY4P!t$-S2Z!uq,ZQ2ZO3e!u5D!sA'1f1f0O4S2[O3S2\!uE'\!xy0[!uFL1R!#@25R!w%&!|<$2!s+$!tE%2!xp&501!xm%6127S2]pB2125!u:<2N!tu'NO1Q!~~%!w2G;!w26;!tj&i281bn0112801020101!tT$8!#4[%2!w8&O1g01m6S2^Q2PO1O6!#6l&L!sF-ghS2_Q2L!sF%|Q2_!#<W$6Q1{g01QRS2`!s8+!#<v$z!#<v$ag01nJS2b!sE+OQ22Q2>O2g01o]S2cQ21!s6$O6Q1KQ1zQ!#C/'dg0215S2eQ1mQ1}!s<$O!#Bx32aQ!#^A/!si$!}V4d!}VH!~`>Q2R!sD-m!t16K!~aJf!w}6f!}l'!#Ft?f2!#5d&]Q1eO2S2gO1S2hQ1lO3S2iO3S2j!t&%S2k!{W-!s@$l!#FW>x!#E2,m!u_-x!#E2%nQ!#F2Vf3!s}-o!sX+f3!s|&p!#F01f3!#8='!#Lz/O1Q1tO3S2q!#F&;r!tl1S2s!w,6s!#F&$t!#F&8j!}='kO1Q2lO2S2u!#F&;mQ2nQ!#Em4t!#Em6f2!{t%vQ!#?-2AQ2n!vg-!#AV5!v1-!wl$!}V$xO1S2w!v6-xO3S2y!#Ac,y!}u'!xt-x!#AcEt!#Ea3!#[n$!u-2o!u-Lf0Q!tx0zO3S2{!tx-{!tx6z!txWM!txb!z3&!#E[&!t|$|O3S2}!t|-}!t|6|!t|X!~79?!#_}/O1!~9&~O3S30O1S3!uXU2qO3S32!#Eb2!s<$!u/S!#Eb,30Q18Q3!v#/~!#Eb%34!#Eb;!t{$!#ER4t!#ER/v!#38$35!#3X&!#ER:f4!t5'!#DyCf4!w%,!#Eu-O1Q2SO3S36O3S37!xY&37!xP/36!#Djif4!#9-436!#9-F0S3!#Ct538!#B9'!#Dd%n!#Aq+n!#>u9p!#5o5p!#Dd'qQ16Q!#@AC!ye$!vG$2O1Q3!#DMKr!tJ6r!tJ&!#@<,0!#@<134!zb+2^Q34!#@7,30!sA,_Q30!sA%eQ2_!|Q$6Q1]Q2`!s2'!#;3$\O1O1S39Q2b!s?'OQ2kQ2uO2Q2cQ2j!s1$!#?x%\Q!#<P&3:Q2ef2Q2g!s6$!#?r439!#?r2\!x_6:!x_H!#<N>3!#O6,2!#?q5~!yiJ!#Dp53;!wU5!#Dk,ag022!#yv$6Q1bQ2_!s2'@Q2`!s2'=g023^!s4'!#{_$Q1cO3g024o!#qx$c!v_/T!ud:[!#HM5[!#Ab'W!#HD$g019`S3<!s4%O6Q1W!t@$O2Q3<!s0&O6i292wspB0129i2:1!s1%:o").
Qed.

Lemma gzo_fill_window_loop : forall f s ws, fill_window_loop f (gzo s c) ws = gzo (fill_window_loop f s ws) c.
Proof.
  induction f as [|f IH]; intros s ws; [reflexivity|]. cbn [fill_window_loop].
  rewrite gzo_fill_window_body. destruct (fill_window_body s ws) as [s1 brk]. cbn [fst snd]. cbv beta iota.
  destruct brk; [reflexivity|]. autorewrite with gzo. destruct (_ && _); [apply IH | reflexivity].
Qed.

Lemma gzo_fill_window_high : forall s, fill_window_high (gzo s c) = gzo (fill_window_high s) c.
Proof. ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##u#p%1p%2p%3p'2g0000S10g001nS11Q10g01MbS12g003RS13f0g01;DS14g001PS15g006@S16Q12f0p,1cO2S17O1S18g00ZjS19g00<US1:Q!s>%;g00fTS1<!s6&=O2S1>g0088S1?g00;XS1@Q!t%$<8S1Ag01<WS1Bg009IS1Cg00maS1D!sf&EQ1>O2S1FO2Q1BQ1Fn010!s#$2!uG%GO1g007ZS1HO5S1IO2!tv%!uV$09fS1JQ10Q1@!s+$Ag01>0S1KQ12f1!uH'LO1S1MQ1DQ!s1%NO2S1O!sZ+Q1MQ19Q1:!sE$Q1<!sM&PO2S1QO2S1Rg01?NS1Sf0!sP$Q!sb$5!sb$BQ1CQ1NQ!sP%T!u>&T!u>3UO2S1VO2!tD4QQ1BO2S1WO2S1XQ1SQ13Q1LQ14!t0$6!t[&Y!sV$?!tG-!tD%MO2S1Z!s4$W!s4&[O2Q1ZQ1[!tR3\O1Q1HO5O2S1]!tK$KQ1]O1Q1\O2O2Q1L!sX-100!s401!sE4Q1!uD/Kf1O1Q1Df1O1O2S1^!sB59Q1:!s0%<!sL'_O2S1`!ul%f1!uk+!sL%_!ug1!w0%D!sB&O2S1a!w4&a!u`3b!u`+!tD$_Q1bO2O2S1c!td8_!wJ&dO2S1e!t\:!sU&!wI2D!sC-O2S1f!s<$d!s8-gO2Q1fQ1g!ts3h!wU-i!wU'iO1Q1hO2S1jO2S1kf1!wZ?S1l!sG3!{['mO3i201dpB0120Q!~p$!wx$3f0!uP'8!tA$!}?$n!uP4EQ1nO2S1o!s4$9Q1>!vD&p!s?&qO2Q1oQ1q!uO3r!uO&S1s!}e-Q!}`0!}5+R!w5$2!w80Y!{}$?Q1UO1S1t!vD&!sp'VO2S1u!sf'XQ!}M+Kf0!{3^mO3!vJ-5!su+5!u/1Af0Q1N!~#-f0!~Z$Q!ta,!s9$WO2!uP7f0!}|5f0O2S1v!}{%!s3%wO2Q1vQ1w!vz3x!yK+!xW'y!yQ'yO1Q1x!us\i211z!ux$1!ux+!yD4!v1%!y@5!s?$O2S1z!s8$p!s8-{O2Q1zQ1{!uA1!{c-|!w,7!}#+NO2S1}!s>5QO2S1~!w=/!sA+WO2S20!yo9!}}9N!}g,21!#6L&!s8+2O2Q21Q22!wT223O1S24!z^29f0Q23!zCa1Q11g00HAS25Q16!w=$2!vA2!v2+~!u`4!zR$Q!|H7!sZ&!v<6f0!v;'!uH+S26!uK+Q1KQ26O1!uQ_i221a!uV$2!yy':!|s8!x]69f0Q1PO2S27!|h8!#7L$27!#9&6NQ27O2S28O2Q1BQ28!x639!|d2Q19Q27Q29!ua%!#9%427!#5c$2:!t[>!z&6!ys%2:!ys-;!ys&;!tc3<!|1,2=!wN1=O1Q2<!yye!td$<!wIL!#=V%f0O2S2>!wM?>!wM:>O2S2?!wM&?!uh3@!wM7>Q2@!wM<!#:2%2A!wMXA!wM-B!wM&B!tc3C!wM-D!wM1DO1Q2C!wMjD!#9e8!tq&f0!ux,`!ua=!#Ai5f0!#Ad$2E!w=&E!uX3F!w=61_Q2F!w=/e!v~O!tD%!vz+GQ1gO2Q!s-$!tK3H!v}-I!v}1IO1Q2H!v}g!#A0$S!#:m/!#6S$!{;%!s0$<!#:P%2J!#EN80O1Q2JO2S2K!vh&K!uC3L!uC-M!z_$JQ2LO2S2NO2S2O!#=J%2P!ta$!xV/!#GU'`f0!w94i!v6'j!v%A0!#@gE!v%>!#=t8D!sC-O2S2Q!#D>%2J!}2&R!sC-SO2Q2QQ2S!v83T!v8-U!xO'UO1Q2TO2S2VO2S2W!v='X!v=>!u5$c!sP'Y!vJ+f0!uq10!y;20!v8AA!uu+D!uB'Z!t&$@!tW/f!}N12!yW+!s0$<f2!s`%[O2S2\!w/,2!w/,2O1Q2[!yw9!sB%O2S2]O2S2^!yz$]!vh3_O!#LJ-2[Q2_O2O2S2`!v3'a!ts72[!wu&bO2S2c!tk<!sX'!xt4!sC,O2S2dQ1CQ2b!s8-eO2Q2dQ2e!u#3f!xi-g!xi'gO1Q2f!u/%h!{E'2f!#FT&2i!wr1S2j!~Q2!sH3!uG$!wj02\Q2`!s2'cQ2hf2!s{3k!s{1!sG3!t[%O!|8$`!x|9!vd'3!vd,3!y++!s0$<f3!v?%l!xd93O1Q2lO2S2m!#3]%m!v`3n!xa1lQ2n!vX%o!vX'!x^-!tM&2l!x^&pO2S2q!tx=!sX&!x^4!sC,O2S2r!x^$p!s8-sO2S2tQ2rQ2s!u#3u!xa-v!xa'vO1Q2u!u/%w!xV'xQ12f3!s4'y!wF1!xa2!xP-2o!xG'qQ2wf3!s^?!x4-2^!x41!v2'4!v2,4!x++!s0$<f4!ue%z!vA+f0!x',4O1Q2zO!#J73{!wx1zQ2{O2!#Nr'2|Q2|O3f0g00IOS2}!t[0!wg2!yN&B!sx,2p!sp,~O2!uC&2~Q2~O3S30eQ30eQ!s|G2m!yp4m!tv-31!t++31Q31O3S32eQ32ei231bn0112301!w,&B2123!t['aQ2aO3S33eQ33eQ2c!|MA!wG3K!s,%!zS4!sC,O2S34!#:%&z!{R$!s@-5O2Q34Q35!w_236!zX,37!zX&37O1Q36!zX$38!#4;+4!s1%!#3n<38f4!#38;2t!z&95!ua,5!uD%5!ua-f0!u`&!sB,O2!u]&!zU%!s?$<!s?'!um&!s4$!ub3!#LD+S3:!ub':O1Q39!xS/;Q3;!u$%}!{{@!wZ+34!t#-<!t#'<O1Q34!t#/=!yT,=Q3=O3S3>eQ3>e!t8M5!t8-?!t8'?O1Q35!t8/@!t8,@Q3@O3S3AeQ3Ae!za?xQ2xO3S3BeQ3B!tb'2y!|_,yQ2yO3S3CeQ3C!sq10!sq1jQ12Q2k!xl'S3DeQ3D!tL?!#7X%`Q!#@Q,!v/$!sk&!#FpC2Q1l!t>,EeQ3E!vv+L!u:+1LQ1LO3S3FeQ3F!u:?!#6M%Z!t\'!#AG'2JO2S3GQ2P!sA5RO2S3HQ2XQ17!t}A7!|T:!t@,3GQ2!#aL&3HQ2Wf0!sy?!sD3!xy'IO3S3JeQ3J!#Ge&2U!vq&2VO2g026BS3KQ2U!s6$O6!sL'M!sL'NO2Q3KQ2M!s1$O6Q1Eg022Hf0O1O6Q1=g01gh!s4';g01QR!s4'8g01YW!s4'K!u]$|!wm&1g027[S3LQ1|!sF%nQ3L!sR'3Q17Q1sO2S3Mg01\>S3Nf0!s8$!sE,IO2S3OQ!s@%I!s@%!ye/AQ1nQ1E!#>P/nQ1!#TY%3O!|P$>Q1G!#SW1nQ1p!sJ&M!|t'MO1Q1r!sO%!xKR3IO3e!th%g01C[S3PQ17O!zt$3Pf0O!#=&'ei241spB0124o").
Qed.

Lemma gzo_fill_window : forall s, fill_window (gzo s c) = gzo (fill_window s) c.
Proof. intros s. unfold fill_window. rewrite gzo_w_size, gzo_fill_window_loop. apply gzo_fill_window_high. Qed.
Hint Rewrite gzo_fill_window : gzo.

Lemma gzo_setdict_inner : forall k s str n,
  setdict_inner k (gzo s c) str n = (gzo (fst (setdict_inner k s str n)) c, snd (setdict_inner k s str n)).
Proof.
  ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##8Jp%1p'2g01E9S10g01EXQ10g0000S11g001PS12Q12g009fS13g00YmQ11Q12O2S14g01F9S15f3g01MbS16f2p,1cO2S17f1f0O4g00^?S18!s\%Q16g00kIS19!s7'5f3f2!sR%S1:O3!sf%g00mDS1;!sL':O3O4O3i201npB1120i213str!s3$1i221s!s1$2S1<i231kpB0123!sf'2g00IOS1=Q14Q!t\-Q!tW-g01GR!tZ,>!tZ'Q!tU,>!tU$2!t&$0!s+$1!s+$2Q10Q1<!t</1nS1?Q14g00;XS1@!s1$1H1S1Ag00`7S1Bg009IS1Cf0g01HOS1Dg01HmS1EO1O2S1Fg007ZS1GO2O1S1HQ15f4g01IRS1IQ17f!sL$Jg00ZjS1Kf1Q1DQ!sc'LQ1FO!ub/JQ1LO4n010!s#$20000!v+$3Q14f0!v4>J\S1Mf5O1!wq%O4S1N!v;6N!wj'41p!v4$4Q!ux$Q!us$Q!u6&Q1I!sk$2S1OQ!tt5O!tt?!sp'AQ1BQ1C!ug1PQ!vG'QQ15f5Q1IQ16f!tv&f!zp$RQ1Kf2!s\/SQ1P!tO0RQ1S!tO5!v:6f0!uz4f0!uy%!ut-1!sY$O!sO'1!u?1!tx%f0Q!tV3!s9$!tUH!sq1Q1If3!ub%T!s{4Q!s:$O4S1U!t#1S1V!x>6V!x>'51d!uH$5!x2$@!s%$!u<,f0Q15f6!tb$If4f3O2S1W!~e'XQ1Kf3!w8/YQ1C!wJ1Z!tr0XQ1Y!upN!tM+WQ1YQ!sr2W!sr6S1[!uc6[!uc%f0f4Q!vY+3Q!#37>U!sm6U!#3#$i261bn0112601!tE%pB2126Q1Jg0290!{i%O6Q15Q1Mf4O1!#4#&g01LMS1\f4!s8'!sL/Q!#6V&Q1\f4!s4+O6!#4A4i272IH!s2$7!#5c$f0O4!s0%o").
Qed.

Lemma gzo_setdict_outer : forall f s, setdict_outer f (gzo s c) = gzo (setdict_outer f s) c.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [setdict_outer]. autorewrite with gzo.
  destruct (MIN_MATCH <=? ds_lookahead s); [|reflexivity]. cbv zeta.
  rewrite gzo_setdict_inner. destruct (setdict_inner _ s _ _) as [s1 str1]. cbn [fst snd]. cbv beta iota.
  autorewrite with gzo. apply IH.
Qed.
End GZO.


(* ===================================================================== *)
(** ** the insert loop changes only ins_h, prev and head *)

Definition z3 (s : deflate_state) : deflate_state := set_ins_h (set_prev (set_head s arr0) arr0) 0.

Lemma z3_step : forall s str, z3 (sd_step s str) = z3 s.
Proof. intros s str. reflexivity. Qed.

Lemma z3_inner : forall k s str n, z3 (fst (setdict_inner k s str n)) = z3 s.
Proof.
  induction k as [|k IH]; intros s str n; [reflexivity|].
  rewrite setdict_inner_step. destruct (negb (n - 1 =? 0)); [rewrite IH|]; apply z3_step.
Qed.

Lemma z3_fields : forall s t, z3 t = z3 s ->
  ds_w_size t = ds_w_size s /\ ds_window t = ds_window s /\ ds_window_size t = ds_window_size s
  /\ ds_w_mask t = ds_w_mask s /\ ds_hash_size t = ds_hash_size s /\ ds_hash_mask t = ds_hash_mask s
  /\ ds_hash_shift t = ds_hash_shift s /\ ds_insert t = ds_insert s /\ ds_strstart t = ds_strstart s
  /\ ds_lookahead t = ds_lookahead s /\ ds_match_start t = ds_match_start s /\ ds_high_water t = ds_high_water s
  /\ ds_strm t = ds_strm s /\ ds_wrap t = ds_wrap s /\ ds_block_start t = ds_block_start s.
Proof.
  intros s t E.
  repeat split;
    [ apply (f_equal ds_w_size) in E | apply (f_equal ds_window) in E | apply (f_equal ds_window_size) in E
    | apply (f_equal ds_w_mask) in E | apply (f_equal ds_hash_size) in E | apply (f_equal ds_hash_mask) in E
    | apply (f_equal ds_hash_shift) in E | apply (f_equal ds_insert) in E | apply (f_equal ds_strstart) in E
    | apply (f_equal ds_lookahead) in E | apply (f_equal ds_match_start) in E | apply (f_equal ds_high_water) in E
    | apply (f_equal ds_strm) in E | apply (f_equal ds_wrap) in E | apply (f_equal ds_block_start) in E ];
    exact E.
Qed.

(** fill_window's precondition one outer pass later: the insert loop's state with strstart += lookahead - 2,
    lookahead = 2 *)
Lemma fw_wf_after_inner : forall ws hs s s1,
  fw_wf ws hs s -> z3 s1 = z3 s -> arr_len (ds_prev s1) = ws -> arr_len (ds_head s1) = hs ->
  0 <= ds_ins_h s1 < 2 ^ 32 ->
  (forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s1) i < 65536) ->
  (forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s1) i < 65536) ->
  2 <= ds_lookahead s ->
  fw_wf ws hs (set_lookahead (set_strstart s1 (ds_strstart s + (ds_lookahead s - 2))) 2).
Proof.
  intros ws hs s s1 HW E PL HL IH PB HB L2.
  destruct (z3_fields s s1 E) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  destruct HW; constructor; dsr; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15;
    try assumption; try lia.
Qed.

(* ===================================================================== *)
(** ** fill_window: input moves into lookahead, strstart - block_start stays, ins_h stays a 16-bit hash *)

Lemma fw_cons : forall ws hs s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> 0 <= ds_hash_mask s < 2 ^ 16 -> 0 <= ds_ins_h s < 2 ^ 16 ->
  (exists k, 0 <= k /\ ws = 2 ^ k) ->
  ds_lookahead (fill_window s) + cs_avail_in (ds_strm (fill_window s)) = ds_lookahead s + cs_avail_in (ds_strm s)
  /\ ds_strstart (fill_window s) - ds_block_start (fill_window s) = ds_strstart s - ds_block_start s
  /\ 0 <= ds_ins_h (fill_window s) < 2 ^ 16
  /\ ds_hash_mask (fill_window s) = ds_hash_mask s.
Proof.
  intros ws hs s HW HL Hhm Hih POW.
  pose proof (fw_hash_mask _ _ (fwz_fill_window s)) as EHM.
  unfold fill_window in *. rewrite (wf_ws _ _ _ HW) in *.
  pose proof (wf_look _ _ _ HW) as L0.
  destruct (fw_loop_facts ws hs 263 s HW HL Hhm Hih POW ltac:(change (Z.of_nat 263) with 263; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia))
    as (HW1 & T1 & _ & IH1 & _).
  set (s1 := fill_window_loop 263 s ws) in *.
  destruct (fw_high_facts ws hs s1 HW1) as (_ & _ & _ & Est & Elk & Ebs & _ & Eih & _ & _ & _ & Estrm & _).
  rewrite Est, Elk, Ebs, Eih, Estrm.
  split; [exact (t_cons _ _ T1)|]. split; [exact (t_bs _ _ T1)|]. split; [exact IH1 | exact EHM].
Qed.
