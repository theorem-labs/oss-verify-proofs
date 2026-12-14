(*         (ZD2_U, deflateSetDictionary,           ): model facts for setdict's E1 body (SetDict6uC). (1) avo: fill_window
   and setdict_outer never read strm->avail_out, so they commute with setting it (the call's model has avail_out 0, the
   memory holds the driver's value, and fill_window's representation reads every z_stream scalar). (2) the outer loop's
   invariants across fill_window (DeflInvFw's fwt facts) and across the insert loop (only ins_h, prev, head change).
   Model only: no D6U / DU file. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel DeflateInvKeep DeflateInv DeflInvFw.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_SetDict6uM () := KReplay.lz_vm "##zuI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC9!tkU3D6U:SetDict6uM3avoC!uZs:set_window!t&g6ZIface8arr_blit!t~t9ds!t}&K!wT?1!uCn6wrap32C56Stdlib6ZArith6BinInt1Z3subI!xk72eq00!tWg9!ux&Lz:slide_hash!tA29Datatypes4bool00!t~=ltb!w^t;ds_strstar!xcu?set_block_!t/y<set!u5~set_match!u5z>ds!t-~!t-%!wE~!~3$inse!t%v:set!t&n!~q&3arrK!~Q;!#4&W!#8:2AVO>avo_!~N,!s|p!v3`!s|6<!s|$!|O^!sz6:avo!ttqC!ur'!{3b!t%6?avo!s}v@!u$'!vzr!v$+!#3=a!w};!#?8\!vz;!twu!{p+!#A5l<FillWinModel8fw!}u%!#=@<prod!#=@?eb!sC=add!#70ww_size!t%t=MIN_LOOKAHEADK!v2A1!wTt7fw_more!vn=eq!#AMucs_avail_in!t't7!#BR$mK!#D8@!vjh!#EY+8read_bufK!s}p6rb_dst!xhj!#Cc/ds_lookahead!ynt9fw!#@Jz=set!u0,!xTB2C!sF;3fst!xqq@fill!#65%_body!tJ=sn!#4St>!#Oj'!#4X[!#8]5=avo_!x;`!s{;!z;`!#BK:!#3\^!sz6A!#;S&!t{x!#39&!szj?!#?I+!xpo!#@H$!sxo<!yj&slide!#4%sC!}=3_eq!t3g!#Zc-fill!}wt8WIN_INIT!#61tds_high_water!#4$tset!t-b!y<6B!}2'!t$t>avo!v-r!#8T9high!#cjfgzo!urgGZO>gz!#SEr!s|+!#SEoGZO<!s|$!#OImGZO:gzo!ttqC!ur'!#RFqGZO?gzo!s}v@!u$'!vzr!v$+!#QLq!w}'!#SEl!vz'!twu!{p+!t{p=gz!#Bdq!s{'!#@go!}j'!#BdnGZOA!vr'!t{x!#Bdn!yn'!#Bdq!{g+!sxo<!yj&!#Bd[!sz6B!wp'!#=Jp!|f'!s|,".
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
Proof. ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##Jvp%1p%2p'2g0000S10g001QS11Q11g001oS12Q!s<$2MS13g003TS14f2g0050S15!sN%6DS16Q13f2p,1cO2S17O1S18g007_S19Q18f1g008=S1:g009OS1;f1f0O2O1S1<O6S1=O2S1>!sf'?!tD%9lS1@!s1%:FS1Ag00;_S1B!s9%<?S1Cg00<\S1Dg00>9S1Eg00?ZS1Fg00A8S1Gf0Q1:Q1;g00BYS1Hf0O1f2O2O1O2S1IQ1;Q1DQ1I!s<&2S1J!sT%D9S1KQ1J!s?,LO1S1Mg00EYS1NQ1LO1O2g00G4S1OQ1LQ1MO2Q1Ln010!s#$20101O1Q13Q1AQ!u,$Q1C!t>$EQ1FQ1GQ14f3Q!vf$Q16f3O1Q19!s0&f2!u0%f2f1!vG%PO6O2S1Q!s>%Q1HQ1Q!uD/R!uD'R!u',S!s:$KQ1S!s:,TO1S1UQ1NQ!s1%VO2S1WQ1OQ1TQ1UO2S1XQ1T!u>3!wc'YO3i201dpB0120Q12!u4$HQ1>O1!s1$@!u_$!uh;3!uk1Q13f3!t%%O1S1Z!uw$Zf2Q!ue%!s@%!v$&0f!u6$[!ue%\!ue'\!uQ,]!ue']!s:,^O1S1_!ue$^O1O2!u_$^Q1_O2Q1^!wt5!uV$11z!uV$1Q12g00HPS1`Q16f2O1Q1`!uZOf0Q19f0!uH+S1a!uK/!vX$a!x5/b!uN'b!u:,c!uN'c!s:,dO1S1e!uN$d!uN+dQ1eO2Q1d!uN:21a!uN$2!w~$0!ty$!zE$2!zE,2!zE+2O1f1Q1<!u-%f!u$-fO1!zU'gO2S1h!y4'i!s|$!v=<f0!uT%!}>+2S1j!uS'j!s:,kO1S1l!uS$k!uS+kQ1lO2Q1k!uS-000!uS&!zN1DQ1hO1S1m!zQC3Q1R!wW'[O2S1n!t]'n!t],oO1S1p!t]$o!t]+oQ1pO2Q1o!w28!yU+!w,'FQ1h!t%$mf!xV$qO2S1r!vV's!vV>!vS&K!vS/tO1S1u!t`$t!t`+tQ1uO2Q1t!v?FKQ1rO1S1v!v?@3Q1S!v<0wO1S1x!tF$w!tF+wQ1xO2Q1w!v$IEQ1r!uH$v!v$%yO2S1z!v$'{!v$;f!u?$Nf0!tF&f0!s;&O2f0!uhFNQ1zO1S1|!uh=3Q1T!tV'}O1S1~f0!uZ&}Q1~O2Q1}!uZC!z;%zO1S20!t88f0Q1V!s|'!t-%}!vWIOQ1zQ20O2S2!#75&22!vM7Wf0!s{10!s{1!ug$20Q1|O2S23!s]$B!sl2f!tB+!#:L,4!#3,+4!#3,'4O1f3!#7J%3!#4w%6O2S24!#38+2!sK$!#5:%25!#5:%25!s<&2S26!}-&26!s:,7!sK$7!s[%8!zG'3Q27!s2%!#<Z>f0Q28Q27!#:f8O3f0!vx-AQ1X!#;%'29!vr+!u{&AQ28!s`,!va%g00I_S2:Q10Q29O2!v]&29Q29O3S2;eQ2;e!t%$3Q1X!#;&&g00J9S2<!t?$O6!tR1T!tR,=!tR67!tR3Q!tM&=!tM,=Q2=O3S2>eQ2>!tM%}O1Q2<!t+$O6i231bn0112301!v2%pB2123!y[323Q22Q1{!#@^?23Q21Q1z!#>k92?O3S2@eQ2@e!ya${!z}$g00K!{2+O6!|?${!v9$LeS2A!|L$O6!}h$!s=%N9!s:+EQ1sQ1y!sk$OKQ1r!s3$O6Q1KQ1s!sT$PfQ1r!sT%FQ1iQ1q!sT$R=Q1h!s3$!tA&iO1Q2AQ1h!sR%!#=O$f!y|'g!s[$SUQ1f!s3$O6Q18g00U0f!{G$Q1HQ1?!t?$VBQ1>!s:%4Q17Q1=O2S2Bg00WYf2!s5$O6!#>sA2B!|;-B!#<M&O2S2C!|;'C!s<&2S2D!|;'D!s:,EO1S2FQ1NQ2E!#7A&2EQ2FO2Q2E!x542?O3e!tc%g00XoS2GQ17f1f0O3!|r$Gf2!s4%!z2'ei244more!z;$4i252ws!s2$5i261!s1%6o").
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
  ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "#$#dp%1p%2p%3p'2g0000S10g001QS11g001oS12g00ZIS13Q!sA$;_S14O2S15Q!s9$Q11Q15Q14!s5+O2S16g00ZiS17g00[FS18f0g009OS19g00[cS1:g002MS1;f1p,1cO2S1<O1S1=g00]>S1>O2O2g00<\S1?Q!sB%@!s8$^]S1A!t9%g00XoS1BQ1<!t/$_=S1C!sS&DO3g008=S1EQ18Q1Df0O2O1O4Q!sd'Q1<Q1DO4n010!s#$20000!uA$5g00`VS1Fg00a3S1Gg00bPS1Hf1O1O1g007_S1IO2!ss'4f1g00ciS1JO4!v8/g00dIS1K!sF$e`S1L!t\$?f!sm%g7S1M!s{$2O1f0O3!sw+g00hUS1Ng00j0S1Of1!s_$!sS$!uA$2O1S1Pg00kOS1QO4S1Ri201xi212s2i221nn20011!uM$120121122!ud1S1Si232s1i245more1!sZ33124S1T!uA%9lS1UQ15f0!tv+Q1;g00koS1V!u/+lLS1Wf2f!xz$XO3!xP%g00mkS1Y!s^'XO3O4O3i251ppB0125Q12Q!yo66Q17Q18f0Q19Q1:f1O1Q!y7%!vg&O2S1Z!xF-Bf1f0Q1C!sB$3Q!xp&C!vY+!xt/f1!sO'!xw4S!v&9[!tf$U!tx?1!tx%Q1;f2!{E'\!u+/Q1\O1S1]O2S1^!u0/Q1\!t`$!sG&_!u5,_f1!{#4\Q1_!u-J!ww/Q!wr'f0!wc'Q!w^'f0!w]%!wX-0!sY$!vs&E!uQ$9g00nHS1`!||&aQ1M!s1&bO2Q1@!z]%c!t,,0!vQ=!uw,!t/&8!t5+Q1`!v$&d!t0$!s1$eO2S1fQ1]!t3%g!v7%S1h!v:3gO4S1i!v=]!xNCf2!xB+S1jQ1?f2!zK%k!zK02f1!uG/!s\%M!sR%!s[+O1S1lO3S1m!uy'l!uN'n!zm/2Q1l!ziLo!xM4Q1oO3O4S1pO3i261d!xV$6!xV$1!|k+1!{FFf0!{5+]!#5_+1!yB&!uj$g!tM,!wb$!wQ/1!wQ>!tj$71z!tj$7!tj'?!tjGjf0!t[:!wG%f!~_%S1q!tj,!w5%q!|n9q!|nLp!|C&!u#+M!u#Dk!tx>9Q1d!uC%!y8-r!u+3r!u+9r!u+]`!u+af0!{B9s!u03s!u09s!u0WZ!ti$4!u%;!#:M+!u$'3f2!}I03!}I%3!u,'3!u,'tO3S1u!#7j&v!u3'tf!#<o%w!u60;f!u[&S1xQ1t!#7A^!u<BuQ!tI0f3!t=MS1y!~u6y!#8E$f0!xv$6!vO1V!s2'KQ1mQ!#@R&!sA$m!ug'zO1S1{Q1MQ!s1%|O2S1}O1S1~Q1nO3S20O3S2!#Cu&2!tK+1Q!s@%3O!yu%U!uh'5Q1FQ1GQ1HQ1vO!zT$IO2S!vO0vQ1JO4S2!xd0f0Q1R!#A36S26!vA3!wA8!tK2u!tK-7!sY-u!tK&8!ws1K!s@$!vC+uO1S29!v7$u!ym%Q1wO3S2:!tt<;!tt01S2<!wx52<O3O4S2=!#=B5OQ2!#D]%Q22O1Q23O2S2>O2!#<|3!u`$24Q25!uN-Nf0O1Q1QO4S2?!vO2!t>+!#9&'!vB%mO1O1S2@!#3@,!vd&f0!vY&A!t42!ty&!yt0!vW/v!}K$!s-$S2B!vW-CO3S2D!uW&1;Q2D!uN%O1!yj-CO3O2!uh'!uE&!vu1!uB,!#9Z+!u?$S2E!u=327!u3Mf0Q!t}0FO3S2G!t}-G!t}6F!t}WM!t}&H!t}_Q29!#;[$!t}&IO3S2J!t}-J!t}6I!t}Z!#3P62EQ2H!sl%nO3S2KO3S2LO1S2M!uNT2:O3S2N!#JM%Y!s<0O!u$R!|Z%N!|]$!tw%M!sy-K!ux%S2PO1!|e:!t{0f0!|`&Q!|`>FQ2@!|<&R!#48&!sx,!#N50Q1Bf4f3!#:f/4!|A$f4!#:f&4!#:f%2SO3S2T!tv'JO!#9k1N!y332T!}?,2T!}?%2T!#4m&E!v+$Sf3O2O1O3S2UO3S2V!#3y&V!yA0U!vG%!vD,!w?5!#7+<!ui/2TQ!#Se2Q2U!#6C9!#6@2W!#6@5W!#;:&g00I_S2X!sx$5O2!w;&!z%0!th-28!ss68!ss%eQ2:Q16!ts-!x-%!w4<f0O3S2Y!vZ'Y!vZ-f0!vY6!ta:6!ta66!#=j+!wQ%X!tY4P!t$-S2Z!uq,ZQ2ZO3e!u5D!sA'1f1f0O4S2[O3S2\!uE'\!xy0[!uFL1R!#@25R!w%&!|<$2!s+$!tE%2!xp&501!xm%6127S2]pB2125!u:<2N!tu'NO1Q!~~%!w2G;!w26;!tj&i281bn0112801020101!tT$8!#4[%2!w8&O1g00ohS2^Q2PO1O6!#6l&L!sF,11=S2_Q2L!sF%|Q2_!#<W$6Q1{g00LeS2`!s8+!#<v$z!#<v$ag012RS2b!sE+OQ22Q2>O2g013fS2cQ21!s6$O6Q1KQ1zQ!#C/'dg015?S2eQ1mQ1}!s<$O!#Bx32aQ!#^A/!si$!}V4d!}VH!~`>Q2R!sD-m!t16K!~aJf!w}6f!}l'!#Ft?f2!#5d&]Q1eO2S2gO1S2hQ1lO3S2iO3S2j!t&%S2k!{W-!s@$l!#FW>x!#E2,m!u_-x!#E2%nQ!#F2Vf3!s}-o!sX+f3!s|&p!#F01f3!#8='!#Lz/O1Q1tO3S2q!#F&;r!tl1S2s!w,6s!#F&$t!#F&8j!}='kO1Q2lO2S2u!#F&;mQ2nQ!#Em4t!#Em6f2!{t%vQ!#?-2AQ2n!vg-!#AV5!v1-!wl$!}V$xO1S2w!v6-xO3S2y!#Ac,y!}u'!xt-x!#AcEt!#Ea3!#[n$!u-2o!u-Lf0Q!tx0zO3S2{!tx-{!tx6z!txWM!txb!z3&!#E[&!t|$|O3S2}!t|-}!t|6|!t|X!~79?!#_}/O1!~9&~O3S30O1S3!uXU2qO3S32!#Eb2!s<$!u/S!#Eb,30Q18Q3!v#/~!#Eb%34!#Eb;!t{$!#ER4t!#ER/v!#38$35!#3X&!#ER:f4!t5'!#DyCf4!w%,!#Eu-O1Q2SO3S36O3S37!xY&37!xP/36!#Djif4!#9-436!#9-F0S3!#Ct538!#B9'!#Dd%n!#Aq+n!#>u9p!#5o5p!#Dd'qQ16Q!#@AC!ye$!vG$2O1Q3!#DMKr!tJ6r!tJ&!#@<,0!#@<134!zb+2^Q34!#@7,30!sA,_Q30!sA%eQ2_!|Q$6Q1]Q2`!s2'!#;3$\O1O1S39Q2b!s?'OQ2kQ2uO2Q2cQ2j!s1$!#?x%\Q!#<P&3:Q2ef2Q2g!s6$!#?r439!#?r2\!x_6:!x_H!#<N>3!#O6,2!#?q5~!yiJ!#Dp53;!wU5!#Dk,ag016Sf1!vT%bQ2_!s2'@Q2`!s2'=g017j!s4'!#{_$Q1cO3g019<!#qx$c!v_/T!ud:[!#HM5[!#Ab'W!#HD$g01:PS3!s~$!w|%W!t@$O2Q3<!s0&O6i292wspB0129i2:1!s1%:o").
Qed.

Lemma avo_fill_window_loop : forall f s ws, fill_window_loop f (avo s c) ws = avo (fill_window_loop f s ws) c.
Proof.
  induction f as [|f IH]; intros s ws; [reflexivity|]. cbn [fill_window_loop].
  rewrite avo_fill_window_body. destruct (fill_window_body s ws) as [s1 brk]. cbn [fst snd]. cbv beta iota.
  destruct brk; [reflexivity|]. autorewrite with avo. destruct (_ && _); [apply IH | reflexivity].
Qed.

Lemma avo_fill_window_high : forall s, fill_window_high (avo s c) = avo (fill_window_high s) c.
Proof. ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##u#p%1p%2p%3p'2g0000S10g001oS11Q!s1$2MS12g003TS13f0g01<5S14g001QS15g006DS16Q12f0p,1cO2S17O1S18g00[FS19g00<\S1:Q!s>%;g00g7S1<!s6&=O2S1>g008=S1?g00;_S1@Q!t%$<?S1Ag01=IS1Bg009OS1Cg00nHS1D!sf&EQ1>O2S1FO2Q1BQ1Fn010!s#$2!uG%GO1g007_S1HO5S1IO2!tv%!uV%9lS1JQ10Q1@!s+$Ag01>cS1KQ12f1!uH'LO1S1MQ1DQ!s1%NO2S1O!sZ+Q1MQ19Q1:!sE$Q1<!sM&PO2S1QO2S1Rg01@BS1Sf0!sP$Q!sb$5!sb$BQ1CQ1NQ!sP%T!u>&T!u>3UO2S1VO2!tD4QQ1BO2S1WO2S1XQ1SQ13Q1LQ14!t0$6!t[&Y!sV$?!tG-!tD%MO2S1Z!s4$W!s4&[O2Q1ZQ1[!tR3\O1Q1HO5O2S1]!tK$KQ1]O1Q1\O2O2Q1L!sX-100!s401!sE4Q1!uD/Kf1O1Q1Df1O1O2S1^!sB59Q1:!s0%<!sL'_O2S1`!ul%f1!uk+!sL%_!ug1!w0%D!sB&O2S1a!w4&a!u`3b!u`+!tD$_Q1bO2O2S1c!td8_!wJ&dO2S1e!t\:!sU&!wI2D!sC-O2S1f!s<$d!s8-gO2Q1fQ1g!ts3h!wU-i!wU'iO1Q1hO2S1jO2S1kf1!wZ?S1l!sG3!{['mO3i201dpB0120Q!~p$!wx$3f0!uP'8!tA$!}?$n!uP4EQ1nO2S1o!s4$9Q1>!vD&p!s?&qO2Q1oQ1q!uO3r!uO&S1s!}e-Q!}`0!}5+R!w5$2!w80Y!{}$?Q1UO1S1t!vD&!sp'VO2S1u!sf'XQ!}M+Kf0!{3^mO3!vJ-5!su+5!u/1Af0Q1N!~#-f0!~Z$Q!ta,!s9$WO2!uP7f0!}|5f0O2S1v!}{%!s3%wO2Q1vQ1w!vz3x!yK+!xW'y!yQ'yO1Q1x!us\i211z!ux$1!ux+!yD4!v1%!y@5!s?$O2S1z!s8$p!s8-{O2Q1zQ1{!uA1!{c-|!w,7!}#+NO2S1}!s>5QO2S1~!w=/!sA+WO2S20!yo9!}}9N!}g,21!#6L&!s8+2O2Q21Q22!wT223O1S24!z^29f0Q23!zCa1Q11g00HPS25Q16!w=$2!vA2!v2+~!u`4!zR$Q!|H7!sZ&!v<6f0!v;'!uH+S26!uK+Q1KQ26O1!uQ_i221a!uV$2!yy':!|s8!x]69f0Q1PO2S27!|h8!#7L$27!#9&6NQ27O2S28O2Q1BQ28!x639!|d2Q19Q27Q29!ua%!#9%427!#5c$2:!t[>!z&6!ys%2:!ys-;!ys&;!tc3<!|1,2=!wN1=O1Q2<!yye!td$<!wIL!#=V%f0O2S2>!wM?>!wM:>O2S2?!wM&?!uh3@!wM7>Q2@!wM<!#:2%2A!wMXA!wM-B!wM&B!tc3C!wM-D!wM1DO1Q2C!wMjD!#9e8!tq&f0!ux,`!ua=!#Ai5f0!#Ad$2E!w=&E!uX3F!w=61_Q2F!w=/e!v~O!tD%!vz+GQ1gO2Q!s-$!tK3H!v}-I!v}1IO1Q2H!v}g!#A0$S!#:m/!#6S$!{;%!s0$<!#:P%2J!#EN80O1Q2JO2S2K!vh&K!uC3L!uC-M!z_$JQ2LO2S2NO2S2O!#=J%2P!ta$!xV/!#GU'`f0!w94i!v6'j!v%A0!#@gE!v%>!#=t8D!sC-O2S2Q!#D>%2J!}2&R!sC-SO2Q2QQ2S!v83T!v8-U!xO'UO1Q2TO2S2VO2S2W!v='X!v=>!u5$c!sP'Y!vJ+f0!uq10!y;20!v8AA!uu+D!uB'Z!t&$@!tW/f!}N12!yW+!s0$<f2!s`%[O2S2\!w/,2!w/,2O1Q2[!yw9!sB%O2S2]O2S2^!yz$]!vh3_O!#LJ-2[Q2_O2O2S2`!v3'a!ts72[!wu&bO2S2c!tk<!sX'!xt4!sC,O2S2dQ1CQ2b!s8-eO2Q2dQ2e!u#3f!xi-g!xi'gO1Q2f!u/%h!{E'2f!#FT&2i!wr1S2j!~Q2!sH3!uG$!wj02\Q2`!s2'cQ2hf2!s{3k!s{1!sG3!t[%O!|8$`!x|9!vd'3!vd,3!y++!s0$<f3!v?%l!xd93O1Q2lO2S2m!#3]%m!v`3n!xa1lQ2n!vX%o!vX'!x^-!tM&2l!x^&pO2S2q!tx=!sX&!x^4!sC,O2S2r!x^$p!s8-sO2S2tQ2rQ2s!u#3u!xa-v!xa'vO1Q2u!u/%w!xV'xQ12f3!s4'y!wF1!xa2!xP-2o!xG'qQ2wf3!s^?!x4-2^!x41!v2'4!v2,4!x++!s0$<f4!ue%z!vA+f0!x',4O1Q2zO!#J73{!wx1zQ2{O2!#Nr'2|Q2|O3f0g00I_S2}!t[0!wg2!yN&B!sx,2p!sp,~O2!uC&2~Q2~O3S30eQ30eQ!s|G2m!yp4m!tv-31!t++31Q31O3S32eQ32ei231bn0112301!w,&B2123!t['aQ2aO3S33eQ33eQ2c!|MA!wG3K!s,%!zS4!sC,O2S34!#:%&z!{R$!s@-5O2Q34Q35!w_236!zX,37!zX&37O1Q36!zX$38!#4;+4!s1%!#3n<38f4!#38;2t!z&95!ua,5!uD%5!ua-f0!u`&!sB,O2!u]&!zU%!s?$<!s?'!um&!s4$!ub3!#LD+S3:!ub':O1Q39!xS/;Q3;!u$%}!{{@!wZ+34!t#-<!t#'<O1Q34!t#/=!yT,=Q3=O3S3>eQ3>e!t8M5!t8-?!t8'?O1Q35!t8/@!t8,@Q3@O3S3AeQ3Ae!za?xQ2xO3S3BeQ3B!tb'2y!|_,yQ2yO3S3CeQ3C!sq10!sq1jQ12Q2k!xl'S3DeQ3D!tL?!#7X%`Q!#@Q,!v/$!sk&!#FpC2Q1l!t>,EeQ3E!vv+L!u:+1LQ1LO3S3FeQ3F!u:?!#6M%Z!t\'!#AG'2JO2S3GQ2P!sA5RO2S3HQ2XQ17!t}A7!|T:!t@,3GQ2!#aL&3HQ2Wf0!sy?!sD3!xy'IO3S3JeQ3J!#Ge&2U!vq&2VO2g01AbS3KQ2U!s6$O6!sL'M!sL'NO2Q3KQ2M!s1$O6Q1Eg016Sf0O1O6Q1=g011=!s4';g00Le!s4'8g00U0!s4'K!u]$|!wm&1g01C<S3LQ1|!sF%nQ3L!sR'3Q17Q1sO2S3Mg00WYS3Nf0!s8$!sE,IO2S3OQ!s@%I!s@%!ye/AQ1nQ1E!#>P/nQ1!#TY%3O!|P$>Q1G!#SW1nQ1p!sJ&M!|t'MO1Q1r!sO%!xKR3IO3e!th%g01DRS3PQ17O!zt$3Pf0O!#=&'ei241spB0124o").
Qed.

Lemma avo_fill_window : forall s, fill_window (avo s c) = avo (fill_window s) c.
Proof. intros s. unfold fill_window. rewrite avo_w_size, avo_fill_window_loop. apply avo_fill_window_high. Qed.
Hint Rewrite avo_fill_window : avo.

Lemma avo_setdict_inner : forall k s str n,
  setdict_inner k (avo s c) str n = (avo (fst (setdict_inner k s str n)) c, snd (setdict_inner k s str n)).
Proof.
  induction k as [|k IH]; intros s str n; [reflexivity|].
  rewrite !setdict_inner_step. autorewrite with avo.
  destruct (negb (n - 1 =? 0)); [apply IH | reflexivity].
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
Proof. ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##Jvp%1p%2p'2g0000S10g001QS11Q11g001oS12Q10g01F1S13g003TS14f2g0050S15!sN%6DS16Q13f2p,1cO2S17O1S18g007_S19Q18f1g008=S1:g009OS1;f1f0O2O1S1<O6S1=O2S1>!sf'?!tD$09lS1@!s1%:FS1Ag00;_S1B!s9%<?S1Cg00<\S1Dg00>9S1Eg00?ZS1Fg00A8S1Gf0Q1:Q1;g00BYS1Hf0O1f2O2O1O2S1IQ1;Q1DQ1I!s<&2S1J!sT%D9S1KQ1J!s?,LO1S1Mg00EYS1NQ1LO1O2g00G4S1OQ1LQ1MO2Q1Ln010!s#$20101O1Q13Q1AQ!u,$Q1C!t>$EQ1FQ1GQ14f3Q!vf$Q16f3O1Q19!s0&f2!u0%f2f1!vG%PO6O2S1Q!s>%Q1HQ1Q!uD/R!uD'R!u',S!s:$KQ1S!s:,TO1S1UQ1NQ!s1%VO2S1WQ1OQ1TQ1UO2S1XQ1T!u>3!wc'YO3i201dpB0120Q12!u4$HQ1>O1!s1$@!u_$!uh;3!uk1Q13f3!t%%O1S1Z!uw$Zf2Q!ue%!s@%!v$&0f!u6$[!ue%\!ue'\!uQ,]!ue']!s:,^O1S1_!ue$^O1O2!u_$^Q1_O2Q1^!wt5!uV$11z!uV$1Q12g00HPS1`Q16f2O1Q1`!uZOf0Q19f0!uH+S1a!uK/!vX$a!x5/b!uN'b!u:,c!uN'c!s:,dO1S1e!uN$d!uN+dQ1eO2Q1d!uN:21a!uN$2!w~$0!ty$!zE$2!zE,2!zE+2O1f1Q1<!u-%f!u$-fO1!zU'gO2S1h!y4'i!s|$!v=<f0!uT%!}>+2S1j!uS'j!s:,kO1S1l!uS$k!uS+kQ1lO2Q1k!uS-000!uS&!zN1DQ1hO1S1m!zQC3Q1R!wW'[O2S1n!t]'n!t],oO1S1p!t]$o!t]+oQ1pO2Q1o!w28!yU+!w,'FQ1h!t%$mf!xV$qO2S1r!vV's!vV>!vS&K!vS/tO1S1u!t`$t!t`+tQ1uO2Q1t!v?FKQ1rO1S1v!v?@3Q1S!v<0wO1S1x!tF$w!tF+wQ1xO2Q1w!v$IEQ1r!uH$v!v$%yO2S1z!v$'{!v$;f!u?$Nf0!tF&f0!s;&O2f0!uhFNQ1zO1S1|!uh=3Q1T!tV'}O1S1~f0!uZ&}Q1~O2Q1}!uZC!z;%zO1S20!t88f0Q1V!s|'!t-%}!vWIOQ1zQ20O2S2!#75&22!vM7Wf0!s{10!s{1!ug$20Q1|O2S23!s]$B!sl2f!tB+!#:L,4!#3,+4!#3,'4O1f3!#7J%3!#4w%6O2S24!#38+2!sK$!#5:%25!#5:%25!s<&2S26!}-&26!s:,7!sK$7!s[%8!zG'3Q27!s2%!#<Z>f0Q28Q27!#:f8O3f0!vx-AQ1X!#;%'29!vr+!u{&AQ28!s`,!va%g00I_S2:Q10Q29O2!v]&29Q29O3S2;eQ2;e!t%$3Q1X!#;&&g01G8S2<!t?$O6!tR1T!tR,=!tR67!tR3Q!tM&=!tM,=Q2=O3S2>eQ2>!tM%}O1Q2<!t+$O6i231bn0112301!v2%pB2123!y[323Q22Q1{!#@^?23Q21Q1z!#>k92?O3S2@eQ2@e!ya${!z}$g01HN!{2'O6!|?${!v9$IdS2A!|L$O6!}h$!s=%K8!s:+EQ1sQ1y!sk$LJQ1r!s3$O6Q1KQ1s!sT$MeQ1r!sT%FQ1iQ1q!sT$O<Q1h!s3$!tA&iO1Q2AQ1h!sR%!#=O$f!y|'g!s[$PTQ1f!s3$O6Q18g01Qof!{G$Q1HQ1?!t?$SAQ1>!s:%4Q17Q1=O2S2Bg01TXf2!s5$O6!#>sA2B!|;-B!#<M&O2S2C!|;'C!s<&2S2D!|;'D!s:,EO1S2FQ1NQ2E!#7A&2EQ2FO2Q2E!x542?O3e!tc%g00XoS2GQ17f1f0O3!|r$Gf2!s4%!z2'ei244more!z;$4i252ws!s2$5i261!s1%6o").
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
Proof. intros s. unfold fw_insert. cbv zeta. split_ifs; reflexivity. Qed.
Hint Rewrite gzo_fw_insert : gzo.

Lemma gzo_fill_window_body : forall s ws,
  fill_window_body (gzo s c) ws = (gzo (fst (fill_window_body s ws)) c, snd (fill_window_body s ws)).
Proof.
  ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "#$#dp%1p%2p%3p'2g0000S10g001QS11g001oS12g00ZIS13Q!sA$;_S14O2S15Q!s9$Q11Q15Q14!s5+O2S16g00ZiS17g00[FS18f0g009OS19g00[cS1:g01F1S1;f1p,1cO2S1<O1S1=g00]>S1>O2O2g00<\S1?Q!sB%@!s8$^]S1A!t9%g00XoS1BQ1<!t/$_=S1C!sS&DO3g008=S1EQ18Q1Df0O2O1O4Q!sd'Q1<Q1DO4n010!s#$20000!uA$5g00`VS1Fg00a3S1Gg00bPS1Hf1O1O1g007_S1IO2!ss'4f1g00ciS1JO4!v8/g00dIS1K!sF$e`S1L!t\$?f!sm%g7S1M!s{$2O1f0O3!sw+g00hUS1Ng00j0S1Of1!s_$!sS$!uA$2O1S1Pg00kOS1QO4S1Ri201xi212s2i221nn20011!uM$120121122!ud1S1Si232s1i245more1!sZ33124S1T!uA%9lS1UQ15f0!tv+Q1;g00koS1V!u/+lLS1Wf2f!xz$XO3!xP%g00mkS1Y!s^'XO3O4O3i251ppB0125Q12Q!yo66Q17Q18f0Q19Q1:f1O1Q!y7%!vg&O2S1Z!xF-Bf1f0Q1C!sB$3Q!xp&C!vY+!xt/f1!sO'!xw4S!v&9[!tf$U!tx?1!tx%Q1;f2!{E'\!u+/Q1\O1S1]O2S1^!u0/Q1\!t`$!sG&_!u5,_f1!{#4\Q1_!u-J!ww/Q!wr'f0!wc'Q!w^'f0!w]%!wX-0!sY$!vs&E!uQ$9g00nHS1`!||&aQ1M!s1&bO2Q1@!z]%c!t,,0!vQ=!uw,!t/&8!t5+Q1`!v$&d!t0$!s1$eO2S1fQ1]!t3%g!v7%S1h!v:3gO4S1i!v=]!xNCf2!xB+S1jQ1?f2!zK%k!zK02f1!uG/!s\%M!sR%!s[+O1S1lO3S1m!uy'l!uN'n!zm/2Q1l!ziLo!xM4Q1oO3O4S1pO3i261d!xV$6!xV$1!|k+1!{FFf0!{5+]!#5_+1!yB&!uj$g!tM,!wb$!wQ/1!wQ>!tj$71z!tj$7!tj'?!tjGjf0!t[:!wG%f!~_%S1q!tj,!w5%q!|n9q!|nLp!|C&!u#+M!u#Dk!tx>9Q1d!uC%!y8-r!u+3r!u+9r!u+]`!u+af0!{B9s!u03s!u09s!u0WZ!ti$4!u%;!#:M+!u$'3f2!}I03!}I%3!u,'3!u,'tO3S1u!#7j&v!u3'tf!#<o%w!u60;f!u[&S1xQ1t!#7A^!u<BuQ!tI0f3!t=MS1y!~u6y!#8E$f0!xv$6!vO1V!s2'KQ1mQ!#@R&!sA$m!ug'zO1S1{Q1MQ!s1%|O2S1}O1S1~Q1nO3S20O3S2!#Cu&2!tK+1Q!s@%3O!yu%U!uh'5Q1FQ1GQ1HQ1vO!zT$IO2S!vO0vQ1JO4S2!xd0f0Q1R!#A36S26!vA3!wA8!tK2u!tK-7!sY-u!tK&8!ws1K!s@$!vC+uO1S29!v7$u!ym%Q1wO3S2:!tt<;!tt01S2<!wx52<O3O4S2=!#=B5OQ2!#D]%Q22O1Q23O2S2>O2!#<|3!u`$24Q25!uN-Nf0O1Q1QO4S2?!vO2!t>+!#9&'!vB%mO1O1S2@!#3@,!vd&f0!vY&A!t42!ty&!yt0!vW/v!}K$!s-$S2B!vW-CO3S2D!uW&1;Q2D!uN%O1!yj-CO3O2!uh'!uE&!vu1!uB,!#9Z+!u?$S2E!u=327!u3Mf0Q!t}0FO3S2G!t}-G!t}6F!t}WM!t}&H!t}_Q29!#;[$!t}&IO3S2J!t}-J!t}6I!t}Z!#3P62EQ2H!sl%nO3S2KO3S2LO1S2M!uNT2:O3S2N!#JM%Y!s<0O!u$R!|Z%N!|]$!tw%M!sy-K!ux%S2PO1!|e:!t{0f0!|`&Q!|`>FQ2@!|<&R!#48&!sx,!#N50Q1Bf4f3!#:f/4!|A$f4!#:f&4!#:f%2SO3S2T!tv'JO!#9k1N!y332T!}?,2T!}?%2T!#4m&E!v+$Sf3O2O1O3S2UO3S2V!#3y&V!yA0U!vG%!vD,!w?5!#7+<!ui/2TQ!#Se2Q2U!#6C9!#6@2W!#6@5W!#;:&g00I_S2X!sx$5O2!w;&!z%0!th-28!ss68!ss%eQ2:Q16!ts-!x-%!w4<f0O3S2Y!vZ'Y!vZ-f0!vY6!ta:6!ta66!#=j+!wQ%X!tY4P!t$-S2Z!uq,ZQ2ZO3e!u5D!sA'1f1f0O4S2[O3S2\!uE'\!xy0[!uFL1R!#@25R!w%&!|<$2!s+$!tE%2!xp&501!xm%6127S2]pB2125!u:<2N!tu'NO1Q!~~%!w2G;!w26;!tj&i281bn0112801020101!tT$8!#4[%2!w8&O1g01UnS2^Q2PO1O6!#6l&L!sF-WCS2_Q2L!sF%|Q2_!#<W$6Q1{g01IdS2`!s8+!#<v$z!#<v$ag01XXS2b!sE+OQ22Q2>O2g01YlS2cQ21!s6$O6Q1KQ1zQ!#C/'dg01[ES2eQ1mQ1}!s<$O!#Bx32aQ!#^A/!si$!}V4d!}VH!~`>Q2R!sD-m!t16K!~aJf!w}6f!}l'!#Ft?f2!#5d&]Q1eO2S2gO1S2hQ1lO3S2iO3S2j!t&%S2k!{W-!s@$l!#FW>x!#E2,m!u_-x!#E2%nQ!#F2Vf3!s}-o!sX+f3!s|&p!#F01f3!#8='!#Lz/O1Q1tO3S2q!#F&;r!tl1S2s!w,6s!#F&$t!#F&8j!}='kO1Q2lO2S2u!#F&;mQ2nQ!#Em4t!#Em6f2!{t%vQ!#?-2AQ2n!vg-!#AV5!v1-!wl$!}V$xO1S2w!v6-xO3S2y!#Ac,y!}u'!xt-x!#AcEt!#Ea3!#[n$!u-2o!u-Lf0Q!tx0zO3S2{!tx-{!tx6z!txWM!txb!z3&!#E[&!t|$|O3S2}!t|-}!t|6|!t|X!~79?!#_}/O1!~9&~O3S30O1S3!uXU2qO3S32!#Eb2!s<$!u/S!#Eb,30Q18Q3!v#/~!#Eb%34!#Eb;!t{$!#ER4t!#ER/v!#38$35!#3X&!#ER:f4!t5'!#DyCf4!w%,!#Eu-O1Q2SO3S36O3S37!xY&37!xP/36!#Djif4!#9-436!#9-F0S3!#Ct538!#B9'!#Dd%n!#Aq+n!#>u9p!#5o5p!#Dd'qQ16Q!#@AC!ye$!vG$2O1Q3!#DMKr!tJ6r!tJ&!#@<,0!#@<134!zb+2^Q34!#@7,30!sA,_Q30!sA%eQ2_!|Q$6Q1]Q2`!s2'!#;3$\O1O1S39Q2b!s?'OQ2kQ2uO2Q2cQ2j!s1$!#?x%\Q!#<P&3:Q2ef2Q2g!s6$!#?r439!#?r2\!x_6:!x_H!#<N>3!#O6,2!#?q5~!yiJ!#Dp53;!wU5!#Dk,ag01\Yf1!vT%bQ2_!s2'@Q2`!s2'=g01^0!s4'!#{_$Q1cO3g01_!#qx%c!v_/T!ud:[!#HM5[!#Ab'W!#HD$g01:PS3<!s4%O6Q1W!t@$O2Q3<!s0&O6i292wspB0129i2:1!s1%:o").
Qed.

Lemma gzo_fill_window_loop : forall f s ws, fill_window_loop f (gzo s c) ws = gzo (fill_window_loop f s ws) c.
Proof.
  induction f as [|f IH]; intros s ws; [reflexivity|]. cbn [fill_window_loop].
  rewrite gzo_fill_window_body. destruct (fill_window_body s ws) as [s1 brk]. cbn [fst snd]. cbv beta iota.
  destruct brk; [reflexivity|]. autorewrite with gzo. destruct (_ && _); [apply IH | reflexivity].
Qed.

Lemma gzo_fill_window_high : forall s, fill_window_high (gzo s c) = gzo (fill_window_high s) c.
Proof. ltac2:(KReplay.run1z (kr_t_SetDict6uM ()) [] "##u#p%1p%2p%3p'2g0000S10g001oS11Q10g01F1S12g003TS13f0g01<5S14g001QS15g006DS16Q12f0p,1cO2S17O1S18g00[FS19g00<\S1:Q!s>%;g00g7S1<!s6&=O2S1>g008=S1?g00;_S1@Q!t%$<?S1Ag01=IS1Bg009OS1Cg00nHS1D!sf&EQ1>O2S1FO2Q1BQ1Fn010!s#$2!uG%GO1g007_S1HO5S1IO2!tv%!uV$09lS1JQ10Q1@!s+$Ag01>cS1KQ12f1!uH'LO1S1MQ1DQ!s1%NO2S1O!sZ+Q1MQ19Q1:!sE$Q1<!sM&PO2S1QO2S1Rg01@BS1Sf0!sP$Q!sb$5!sb$BQ1CQ1NQ!sP%T!u>&T!u>3UO2S1VO2!tD4QQ1BO2S1WO2S1XQ1SQ13Q1LQ14!t0$6!t[&Y!sV$?!tG-!tD%MO2S1Z!s4$W!s4&[O2Q1ZQ1[!tR3\O1Q1HO5O2S1]!tK$KQ1]O1Q1\O2O2Q1L!sX-100!s401!sE4Q1!uD/Kf1O1Q1Df1O1O2S1^!sB59Q1:!s0%<!sL'_O2S1`!ul%f1!uk+!sL%_!ug1!w0%D!sB&O2S1a!w4&a!u`3b!u`+!tD$_Q1bO2O2S1c!td8_!wJ&dO2S1e!t\:!sU&!wI2D!sC-O2S1f!s<$d!s8-gO2Q1fQ1g!ts3h!wU-i!wU'iO1Q1hO2S1jO2S1kf1!wZ?S1l!sG3!{['mO3i201dpB0120Q!~p$!wx$3f0!uP'8!tA$!}?$n!uP4EQ1nO2S1o!s4$9Q1>!vD&p!s?&qO2Q1oQ1q!uO3r!uO&S1s!}e-Q!}`0!}5+R!w5$2!w80Y!{}$?Q1UO1S1t!vD&!sp'VO2S1u!sf'XQ!}M+Kf0!{3^mO3!vJ-5!su+5!u/1Af0Q1N!~#-f0!~Z$Q!ta,!s9$WO2!uP7f0!}|5f0O2S1v!}{%!s3%wO2Q1vQ1w!vz3x!yK+!xW'y!yQ'yO1Q1x!us\i211z!ux$1!ux+!yD4!v1%!y@5!s?$O2S1z!s8$p!s8-{O2Q1zQ1{!uA1!{c-|!w,7!}#+NO2S1}!s>5QO2S1~!w=/!sA+WO2S20!yo9!}}9N!}g,21!#6L&!s8+2O2Q21Q22!wT223O1S24!z^29f0Q23!zCa1Q11g00HPS25Q16!w=$2!vA2!v2+~!u`4!zR$Q!|H7!sZ&!v<6f0!v;'!uH+S26!uK+Q1KQ26O1!uQ_i221a!uV$2!yy':!|s8!x]69f0Q1PO2S27!|h8!#7L$27!#9&6NQ27O2S28O2Q1BQ28!x639!|d2Q19Q27Q29!ua%!#9%427!#5c$2:!t[>!z&6!ys%2:!ys-;!ys&;!tc3<!|1,2=!wN1=O1Q2<!yye!td$<!wIL!#=V%f0O2S2>!wM?>!wM:>O2S2?!wM&?!uh3@!wM7>Q2@!wM<!#:2%2A!wMXA!wM-B!wM&B!tc3C!wM-D!wM1DO1Q2C!wMjD!#9e8!tq&f0!ux,`!ua=!#Ai5f0!#Ad$2E!w=&E!uX3F!w=61_Q2F!w=/e!v~O!tD%!vz+GQ1gO2Q!s-$!tK3H!v}-I!v}1IO1Q2H!v}g!#A0$S!#:m/!#6S$!{;%!s0$<!#:P%2J!#EN80O1Q2JO2S2K!vh&K!uC3L!uC-M!z_$JQ2LO2S2NO2S2O!#=J%2P!ta$!xV/!#GU'`f0!w94i!v6'j!v%A0!#@gE!v%>!#=t8D!sC-O2S2Q!#D>%2J!}2&R!sC-SO2Q2QQ2S!v83T!v8-U!xO'UO1Q2TO2S2VO2S2W!v='X!v=>!u5$c!sP'Y!vJ+f0!uq10!y;20!v8AA!uu+D!uB'Z!t&$@!tW/f!}N12!yW+!s0$<f2!s`%[O2S2\!w/,2!w/,2O1Q2[!yw9!sB%O2S2]O2S2^!yz$]!vh3_O!#LJ-2[Q2_O2O2S2`!v3'a!ts72[!wu&bO2S2c!tk<!sX'!xt4!sC,O2S2dQ1CQ2b!s8-eO2Q2dQ2e!u#3f!xi-g!xi'gO1Q2f!u/%h!{E'2f!#FT&2i!wr1S2j!~Q2!sH3!uG$!wj02\Q2`!s2'cQ2hf2!s{3k!s{1!sG3!t[%O!|8$`!x|9!vd'3!vd,3!y++!s0$<f3!v?%l!xd93O1Q2lO2S2m!#3]%m!v`3n!xa1lQ2n!vX%o!vX'!x^-!tM&2l!x^&pO2S2q!tx=!sX&!x^4!sC,O2S2r!x^$p!s8-sO2S2tQ2rQ2s!u#3u!xa-v!xa'vO1Q2u!u/%w!xV'xQ12f3!s4'y!wF1!xa2!xP-2o!xG'qQ2wf3!s^?!x4-2^!x41!v2'4!v2,4!x++!s0$<f4!ue%z!vA+f0!x',4O1Q2zO!#J73{!wx1zQ2{O2!#Nr'2|Q2|O3f0g00I_S2}!t[0!wg2!yN&B!sx,2p!sp,~O2!uC&2~Q2~O3S30eQ30eQ!s|G2m!yp4m!tv-31!t++31Q31O3S32eQ32ei231bn0112301!w,&B2123!t['aQ2aO3S33eQ33eQ2c!|MA!wG3K!s,%!zS4!sC,O2S34!#:%&z!{R$!s@-5O2Q34Q35!w_236!zX,37!zX&37O1Q36!zX$38!#4;+4!s1%!#3n<38f4!#38;2t!z&95!ua,5!uD%5!ua-f0!u`&!sB,O2!u]&!zU%!s?$<!s?'!um&!s4$!ub3!#LD+S3:!ub':O1Q39!xS/;Q3;!u$%}!{{@!wZ+34!t#-<!t#'<O1Q34!t#/=!yT,=Q3=O3S3>eQ3>e!t8M5!t8-?!t8'?O1Q35!t8/@!t8,@Q3@O3S3AeQ3Ae!za?xQ2xO3S3BeQ3B!tb'2y!|_,yQ2yO3S3CeQ3C!sq10!sq1jQ12Q2k!xl'S3DeQ3D!tL?!#7X%`Q!#@Q,!v/$!sk&!#FpC2Q1l!t>,EeQ3E!vv+L!u:+1LQ1LO3S3FeQ3F!u:?!#6M%Z!t\'!#AG'2JO2S3GQ2P!sA5RO2S3HQ2XQ17!t}A7!|T:!t@,3GQ2!#aL&3HQ2Wf0!sy?!sD3!xy'IO3S3JeQ3J!#Ge&2U!vq&2VO2g01`VS3KQ2U!s6$O6!sL'M!sL'NO2Q3KQ2M!s1$O6Q1Eg01\Yf0O1O6Q1=g01WC!s4';g01Id!s4'8g01Qo!s4'K!u]$|!wm&1g01b0S3LQ1|!sF%nQ3L!sR'3Q17Q1sO2S3Mg01TXS3Nf0!s8$!sE,IO2S3OQ!s@%I!s@%!ye/AQ1nQ1E!#>P/nQ1!#TY%3O!|P$>Q1G!#SW1nQ1p!sJ&M!|t'MO1Q1r!sO%!xKR3IO3e!th%g01DRS3PQ17O!zt$3Pf0O!#=&'ei241spB0124o").
Qed.

Lemma gzo_fill_window : forall s, fill_window (gzo s c) = gzo (fill_window s) c.
Proof. intros s. unfold fill_window. rewrite gzo_w_size, gzo_fill_window_loop. apply gzo_fill_window_high. Qed.
Hint Rewrite gzo_fill_window : gzo.

Lemma gzo_setdict_inner : forall k s str n,
  setdict_inner k (gzo s c) str n = (gzo (fst (setdict_inner k s str n)) c, snd (setdict_inner k s str n)).
Proof.
  induction k as [|k IH]; intros s str n; [reflexivity|].
  rewrite !setdict_inner_step. autorewrite with gzo.
  destruct (negb (n - 1 =? 0)); [apply IH | reflexivity].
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
