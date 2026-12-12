(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/BoundFw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz FillWinModel RefDeflSafeLW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BoundFw () := KReplay.lz_vm "##T=I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00!t/g9!t/&Lz6rb_dst00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3eqb!sa,4Init9Datatypes4bool!sc?ltbC!vNs;cs_avail_in!t't7ds_strmK!vL?1!v/25Logic2eq00!t_g7BoundFw3fwTC!wA;3fst!w^=prod00K!sFA1!{1t5cstrm!u|i!t#0:set_window!t&g6ZIface7arr_upd!t}t9ds!t|u9arr_slice!t~t8cs_input!x#ucs_next!}bw=cset!~i,!#43;su!#43t7cs_emi!vOu8set_strm!vMztota!#68w<!t,$!xZ{7ds_wrap!#7>?2!sD=8positive03!{Jwet_adler!t&g!#=R+;!sz$32!#4Rw8cs!u&%!vSG2!uOq9crc!uM&!}l<add!#6;m6wrap64!vdt;cs!|a+K!#>T:1C!s@78eq_ind_r!#==<list01I4!vB&9micromega:ZM!s1';!vW%!uC$!#Cl-!sr80K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE3!sIE!#4lG!u/E3Op201K!v>A1!v}<8B!uo&C!z4@CZ!sT$Checker_soundK!#JE@1!sxA=!sx0C!z&<4find!|_<transC5!vg+!v_&6IntDef!#>K%!sE>ad!t&97f_equal!#3Gf!#IV&C!#4B$_sub_!s1&l!#=,yout_rev!vt+5Lists4List:rev_append!#D+w!tI'!#97o8read_buf".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition fwT (s : deflate_state) : Z := wrap64 (cs_total_in (ds_strm s) - cs_next_in (ds_strm s)).

Lemma wrap64_sub_wrap64_l : forall a b, wrap64 (wrap64 a - b) = wrap64 (a - b).
Proof. intros a b. rewrite !wrap64_mod. apply Zminus_mod_idemp_l. Qed.

Lemma fwT_read_buf : forall s dst n, fwT (fst (read_buf s dst n)) = fwT s.
Proof.
  ltac2:(KReplay.run1z (kr_t_BoundFw ()) [] "##sCp%1p%2p%3p'2g0000S10g001QS11g002hS12g003FS13g003cS14Q!s9$4CS15f0g004`S16g006=S17f2O1O1S18O2f0Q18n010!s#$2!t+%9g007VS1:O2S1;Q14Q14g0084S1<!t#%8NS1=g009^S1>Q10Q12!sJ%:;S1?!s7%O2S1@!tK$:[S1A!s;%f4Q1:O4Q!sK$g00;;S1BQ1@Q11!s:%Q1BO2S1Cf3Q!sZ&Bg00<TS1Df5g00>0S1E!tS%?CS1Ff5O1!t3$@^S1G!s?%B3S1HQ17f5O1O1g00CMS1I!s7+S1J!uJ$2Q15f3Q16!s@-KO2f3Q1K!v13LO4S1MO4O2S1Ng00DiS1O!s^&g00FHS1PQ1KQ1LO!uo$QO4S1R!u9+f4g00FeS1SQ!s]%4O1Q1P!tJ&4!tJ%T!td,2Q1TO2!s,$!tX3U!t/%VQ!ud$Q!u_%!sh$Q!uZ%!st&WQ1UO4S1XO2S1YO4S1Zi203dsti213offn011!sz$21112101!t|'2g00H>S1[f1g00IXS1\g00K7S1]!tp$BQ!y~$LUS1^f!w#%MnS1_g00NLS1`O1O2S1ag00O1S1b!wd$PMS1cg00QgS1df0O1!u506!u5-!s2$S1e!v',4!vE&!s@&fO!y\$f!v73gO4S1hO2O2!tt+Q!to%Q!tj$SAS1iQ!tm$1S1jO2S1kQ!tm&SfS1lQ!th'!sk$f0!t/1!t=3mg00U>S1n!u-$mO1Q1gO2O2g00U[S1oQ1ng00VmS1p!sE-1!tn%!tz$qi221xi231si242stn2001122000121123124!tE01O3O1Q1=!xR$3!u0$XJS1r!vG$=f3O1O2!|X$<!s8%Q!}S,!|j&!|y'Cf0Q1RQ1Z!xt6q!tV7!tH12!sz$!v~$5!v~$!vv%!w@%4!tN-[Q1Df7Q!}i$Q1Ff7O1f2!xj07!xj-!s2$S1s!xj,5!xj&!s@&tO2f5Q1t!wS3uO4S1v!}U%wQ1\Q!zi'f0Q1b!}&&7!}&&tQ1u!|S%xQ1cQ1d!t/-yQ1v!yY4!s_$jO2!sq$xQ1lQ!sN+S1zQ1x!t]-1!y@0101S1{Q!y;&{O1!tI&Q!y6$Q1p!s;-!y1$!w'%7!xM,dS1|!v&$o!u2$!sZ%!{r+}!yl$S1~!s@$e!s4%20O2S2!vt$2!wQ%f0!sf'p!ub,22Q1sO2S23O1S24O3i251zpB0125!s`$2!~i%YBg00YbS2!#5A$ZNQ!s0'n!sG%[LS26Q12f2O2f1Q!s2%3O2O4g00[jQ12!sU$\Hg00\lS27!s8']Wg00^6S28Q28g00^VS29g00_6!t#%_aS2:!s1%`DS2;!s1&gS2!yv%`O2S2=Q!s4&!~:&2S2>O3Q!sT$!sA%g00aJ!sC+?Q2>O3O3g00aoQ!t-$Q2=Q2?O3!u#$bVO7g00c6Q!tw&Q29!~4$cXf0f2Q1r!#;0$dJS2@O!w#%!s6$jf0f2O2Q2@O3dg00eV!te$:f1O3O4i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!wU$9i2:4__x2!s4$:i2;4__x3!s4$;S2A!wt+!}/'PQ1nf0f!}G$nf2f!#3|%P!tp%O3pB1129!s+$:!s+$;S2!|9$sQ1uQ22O3i2<7__arith!t_$<!t%&2!|Q%}Q1eO2S2CO3S2D!tE/Q22!{5$S2E!zR$s!s4&FO2S2GQ23O3S2Hg00f5S2I!{@%g00fSS2Jg00g2S2K!ze&8!ze%L!~l,6!~l&!s@&MO2f6Q2M!~l22NO2Q2K!#3Z%!sR&OQ2N!}g$2PO1S2QQ2QQ1oQ2JQ2LQ2OO2S2R!zS$gQS2S!vm%!v9$!{r,!s5%f0!s[$!ts'9!t,%!#=R,7!ts&!s@&UO2f7Q2U!ts3V!ts/!sR&WQ2V!ts%XO1i2=1f!xR$=!}t$oQ!#87%!tf+oO2S2YO6Q!u#'!uH$PQ2Rf0O6O6i2>1H!sh$>f0O1!x7$>!~h'oQ1~O1Q20O!}C%gnS2ZQ1~!s8%6!xB'!#3=+!#7s%6!#7s+6O1f1Q1hO4O2!#6s&!#6k&6!#6k%f!#;]%S2[!#6k+!#>-%h!s?%\!#5v%2\!#<3'!#5v+!s;,!{'$S2]O1S2^!#9%$2^!s<$1!un$CO1S2_O3e!#9u+2]!#6N$6O1!s>$3Q1^!th%j!#:J:8!uU,8O1f3!#:J/!yb$Q!yb%4S2`!uo/!#9d28!uw%2M!z7+aQ1l!uw&!so&`!ub$2a!#960S2b!v0'bO1!se&!v0-!s;+!#9$,8!#9$$Q!#8{'2G!#8N6!{R+cO1O!#3G$5Q2AQ!~\$!uN$Q2LO3!~Q&2H!~81L!tE$!s1$!|]'Q2cO3Q!~#'Q2XO1S2dQ2d!|k'TQ2WO2S2eO1Q!|fO:!y9%!|c'8!|c&!s=$S2fO2f8Q2!#D222g!|c/!si%2!yg$O1!|X0!|D5XQ2e!|D%!|?=2EO1Q2F!w:$2ZQ2E!s3%6S2h!|=:!#?r'z!#>B&z!#>B6z!#>B/S2iO1S2j!{J&j!{J&24!{B1iO!#>j+eQ!tQEx!tQ'x!tQ7x!tQ2kO1S2l!tQ&l!tQ:k!tQ/i2?1bn0112?01!#A2$!v_$?!s:7!#Ey6!#KD%!u+$N!|e/!}o%Q1NO1S2m!#ED-bQ1Q!#3]&QO1S2nQ1MO!#CF/2m!#CB+QQ1lQ!sJ-Q!#C??2o!}='oO1!#O@%!}=-!s;+!#<L%LO!#GK'5!v/$!y_$1!#Jq$3Q1^f!sD$!u3'S2p!#404f5!#3U5S!u/$MO2S2q!uc&2qO1S2r!uc4!#H^&!ug&2q!ug$!sN'S2sQ2q!ujAt!uj't!uj7t!uj0!uc-!#4%-!#E~-!#QC$2uQ1UO2S2v!s@$W!s4&wO2S2!z7$!#E~8!#TB$2yQ1JO2S2zO1S2{!#4e31JQ1LQ2y!#4e'!#@8%xQ1PQ2uQ1WO2S2|O3!#4{0y!u?$S2}!ta$J!s4&~O2S30Q2zO3S31!#5/,!#4I$!#H>$!s1$e!#:w&32O1S33Q33!sO&!#AT&34!#5JK!#Ak%!t#$s!#Ke&35!#4dB32Q34!#4dCvO1Q2w!#4d'v!s3%!#=x8f4!#=_'g00iNS36Q1Vg00jlS37!sV$Xg00kKS38Q1VO1O3O2S39!zV&39O1Q1X!u5%:!ya&3:O1!x`$!ya/!s;,!ya&S3;!#3t$3;!#=k,|!#=P%!|1-!tp,Q1Y!~['Y!tF-<!tF'<!tF7<!tF2!#R3'!#>^&4O!#>^:f6!}T82[Q1hO2S3=!#=w%3=O!#@l&Q3=!#=s13>!tm'>O!#@}4!s;,!tm-6!|p330!|C12_!{|5eQ1gQ1}!{|+31Q2D!{7,35O1S3?Q3?!{E'!#Ou%3@!ztGP!zYD5Q3@!zYD}O1Q2~!zY+}!s3%6S3A!z\9!#5u'bQ36Q1QQ!zR&MQ38Q1Q!zM'B!wO'BO1!#5R&3C!w>'CO!#504!s;,!zM+D!zM&D!#;C&{!zH3!t\'2s!#63&s!t%6!s;,!#632eQ!u^C3B!u''B!u'7B!u'4E!u'&E!u'Eq!u''q!u'7q!u'<!#=yhf3!#=x/2p!#;1&OQ17!#;p$!#dM&3O1O1S3F!#D<+1Q3FO2!s,$!#D013G!x[%H!#I-/!sh$Q!#DD$!s2%3GO4S3IO2S3J!#4j&JO1S3KQ3IO!#<B2!t]$!#<B%3JQ1lQ!sN,3J!#<??3L!x0'L!tE%!x01!s;+!#?'$3G!#?'+3!#B4%@1r!v}$@01!#`3'!w6-0!w6?4Q1@Q1;!w?+f2!#kE,!#aE/!#f|'BQ1Df3!#Lt+3O1f0!vl,3H!yx&H!vd&O4O2Q3HO4!#ic+2!x7,2!x7&8Q19!w`%M!sr-M!sr&!s-$9O4O2O4!#he<Q1[f1!#DF0aQ1bf0!x/%!#g|1V!x`&!s-$UO4S3N!xF/!#fy$Q!#ft+!sE%!#ft/!x<6O!x<'OO!#9R&S3P!x?-PO!#9U-!tH$!#fUL2O1O3S3QeQ3Qe!x>5g00lgf2f1f0O3!sZ0ei2A1npB012A!s+$0!s+$3o").
Qed.

Lemma fwT_insert : forall n s str, fwT (fill_window_insert n s str) = fwT s.
Proof.
  induction n as [|n IH]; intros s str; [reflexivity|].
  cbn -[fwT update_hash Z.ltb Z.eqb Z.add Z.sub Z.land arr_get arr_set wrap16 negb].
  destruct (negb (ds_insert s =? 0)); [|reflexivity].
  destruct (_ <? _); [unfold fwT; dsred; reflexivity|].
  rewrite IH. unfold fwT; dsred; reflexivity.
Qed.

Lemma fwT_slide : forall s ws more, fwT (fw_slide s ws more) = fwT s.
Proof. intros s ws more. unfold fw_slide, slide_hash. destruct (_ <? _); unfold fwT; dsred; reflexivity. Qed.

Lemma fwT_body : forall s ws, fwT (fst (fill_window_body s ws)) = fwT s.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  set (s1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then fw_slide s ws (fw_more s) else s).
  set (m1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then wrap32 (fw_more s + ws) else fw_more s).
  assert (E1 : fwT s1 = fwT s) by (subst s1; destruct (_ <=? _); [apply fwT_slide | reflexivity]).
  replace (if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then (fw_slide s ws (fw_more s), wrap32 (fw_more s + ws)) else (s, fw_more s))
    with (s1, m1) by (subst s1 m1; destruct (_ <=? _); reflexivity).
  cbv beta iota zeta.
  destruct (cs_avail_in (ds_strm s1) =? 0); [exact E1|].
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as [s2 n] eqn:E2.
  pose proof (fwT_read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as E2'. rewrite E2 in E2'. cbn [fst] in E2'.
  cbn [fst]. unfold fw_insert. dsred. destruct (MIN_MATCH <=? _).
  - rewrite fwT_insert. rewrite <- E1, <- E2'. unfold fwT; dsred; reflexivity.
  - rewrite <- E1, <- E2'. unfold fwT; dsred; reflexivity.
Qed.

Lemma fwT_loop : forall n s ws, fwT (fill_window_loop n s ws) = fwT s.
Proof.
  induction n as [|n IH]; intros s ws; [reflexivity|].
  rewrite fill_window_loop_step. destruct (fill_window_body s ws) as [s1 b] eqn:E.
  pose proof (fwT_body s ws) as E'. rewrite E in E'. cbn [fst] in E'.
  destruct b; [exact E'|]. destruct (_ && _); [rewrite IH; exact E' | exact E'].
Qed.

Lemma fwT_high : forall s, fwT (fill_window_high s) = fwT s.
Proof.
  intros s. unfold fill_window_high.
  destruct (_ <? _); [|reflexivity]. destruct (_ <? _); [unfold fwT; dsred; reflexivity|].
  destruct (_ <? _); [unfold fwT; dsred; reflexivity | reflexivity].
Qed.

Lemma fwT_fill_window : forall s, fwT (fill_window s) = fwT s.
Proof. intros s. unfold fill_window. rewrite fwT_high, fwT_loop. reflexivity. Qed.

Definition fwB (s : deflate_state) := (ds_strstart s, ds_block_start s, ds_w_size s).
Definition nbP (s : deflate_state) : Prop := ds_block_start s < 0 -> ds_w_size s - MIN_LOOKAHEAD <= ds_strstart s.

Lemma nbP_fwB : forall s s', fwB s' = fwB s -> nbP s -> nbP s'.
Proof. intros s s' E H. unfold fwB in E. injection E as E1 E2 E3. unfold nbP in *. rewrite E1, E2, E3. exact H. Qed.

Lemma fwB_read_buf : forall s off n, fwB (fst (read_buf s (RB_window off) n)) = fwB s.
Proof.
  intros s off n. unfold read_buf. cbv beta iota zeta. dsred.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [reflexivity|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; unfold fwB; dsred; reflexivity.
Qed.

Lemma fwB_insert : forall n s str, fwB (fill_window_insert n s str) = fwB s.
Proof.
  induction n as [|n IH]; intros s str; [reflexivity|].
  cbn -[fwB update_hash Z.ltb Z.eqb Z.add Z.sub Z.land arr_get arr_set wrap16 negb].
  destruct (negb (ds_insert s =? 0)); [|reflexivity].
  destruct (_ <? _); [unfold fwB; dsred; reflexivity|].
  rewrite IH. unfold fwB; dsred; reflexivity.
Qed.

Lemma nbP_body : forall s, nbP s -> nbP (fst (fill_window_body s (ds_w_size s))).
Proof.
  intros s H. rewrite fill_window_body_eq.
  set (s1 := if ds_w_size s + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then fw_slide s (ds_w_size s) (fw_more s) else s).
  set (m1 := if ds_w_size s + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then wrap32 (fw_more s + ds_w_size s) else fw_more s).
  assert (P1 : nbP s1).
  { subst s1. destruct (Z.leb_spec (ds_w_size s + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s)); [| exact H].
    unfold fw_slide, slide_hash. destruct (_ <? _); unfold nbP; dsred; intros _; lia. }
  replace (if ds_w_size s + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s
           then (fw_slide s (ds_w_size s) (fw_more s), wrap32 (fw_more s + ds_w_size s)) else (s, fw_more s))
    with (s1, m1) by (subst s1 m1; destruct (_ <=? _); reflexivity).
  cbv beta iota zeta.
  destruct (cs_avail_in (ds_strm s1) =? 0); [exact P1|].
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as [s2 n] eqn:E2.
  pose proof (fwB_read_buf s1 (ds_strstart s1 + ds_lookahead s1) m1) as E2'. rewrite E2 in E2'. cbn [fst] in E2'.
  cbn [fst]. unfold fw_insert. dsred. destruct (MIN_MATCH <=? _).
  - eapply nbP_fwB; [| exact P1]. rewrite fwB_insert. rewrite <- E2'. unfold fwB; dsred; reflexivity.
  - eapply nbP_fwB; [| exact P1]. rewrite <- E2'. unfold fwB; dsred; reflexivity.
Qed.

Lemma w_size_body : forall s ws, ds_w_size (fst (fill_window_body s ws)) = ds_w_size s.
Proof.
  intros s ws. pose proof (fwG_body s ws) as E. unfold fwG in E.
  injection E as E _ _ _ _ _ _.   exact E.
Qed.

Lemma nbP_loop : forall n s, nbP s -> nbP (fill_window_loop n s (ds_w_size s)).
Proof.
  induction n as [|n IH]; intros s H; [exact H|].
  rewrite fill_window_loop_step. pose proof (nbP_body s H) as B. pose proof (w_size_body s (ds_w_size s)) as W.
  destruct (fill_window_body s (ds_w_size s)) as [s1 b] eqn:E. cbn [fst] in B, W.
  destruct b; [exact B|]. destruct (_ && _); [| exact B]. rewrite <- W. apply IH. exact B.
Qed.

Lemma nbP_high : forall s, nbP s -> nbP (fill_window_high s).
Proof.
  intros s H. unfold fill_window_high.
  destruct (_ <? _); [|exact H]. destruct (_ <? _); [unfold nbP in *; dsred; exact H|].
  destruct (_ <? _); [unfold nbP in *; dsred; exact H | exact H].
Qed.

Lemma nbP_fill_window : forall s, nbP s -> nbP (fill_window s).
Proof. intros s H. unfold fill_window. apply nbP_high. apply nbP_loop. exact H. Qed.

Definition CF (s : deflate_state) := (ds_level s, ds_strategy s, ds_wrap s, ds_status s, fwT s).

Lemma CF_fields : forall s s', CF s' = CF s ->
  ds_level s' = ds_level s /\ ds_strategy s' = ds_strategy s /\ ds_wrap s' = ds_wrap s /\ ds_status s' = ds_status s /\ fwT s' = fwT s.
Proof. intros s s' E. unfold CF in E. injection E as E1 E2 E3 E4 E5. auto. Qed.

Definition CF4 (s : deflate_state) := (ds_level s, ds_strategy s, ds_wrap s, ds_status s).
Lemma CF_split : forall s s', CF4 s' = CF4 s -> fwT s' = fwT s -> CF s' = CF s.
Proof. intros s s' E4 ET. unfold CF4 in E4. injection E4 as E1 E2 E3 E4. unfold CF. rewrite E1, E2, E3, E4, ET. reflexivity. Qed.

Lemma CF4_read_buf : forall s dst n, CF4 (fst (read_buf s dst n)) = CF4 s.
Proof.
  intros s dst n. unfold read_buf. cbv beta iota zeta. dsred.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [reflexivity|].
  destruct dst; dsred; (destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]); unfold CF4; dsred; reflexivity.
Qed.

Lemma CF4_insert : forall n s str, CF4 (fill_window_insert n s str) = CF4 s.
Proof.
  induction n as [|n IH]; intros s str; [reflexivity|].
  cbn -[CF4 update_hash Z.ltb Z.eqb Z.add Z.sub Z.land arr_get arr_set wrap16 negb].
  destruct (negb (ds_insert s =? 0)); [|reflexivity].
  destruct (_ <? _); [unfold CF4; dsred; reflexivity|].
  rewrite IH. unfold CF4; dsred; reflexivity.
Qed.

Lemma CF4_slide : forall s ws more, CF4 (fw_slide s ws more) = CF4 s.
Proof. intros s ws more. unfold fw_slide, slide_hash. destruct (_ <? _); unfold CF4; dsred; reflexivity. Qed.

Lemma CF4_body : forall s ws, CF4 (fst (fill_window_body s ws)) = CF4 s.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  set (s1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then fw_slide s ws (fw_more s) else s).
  set (m1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then wrap32 (fw_more s + ws) else fw_more s).
  assert (E1 : CF4 s1 = CF4 s) by (subst s1; destruct (_ <=? _); [apply CF4_slide | reflexivity]).
  replace (if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then (fw_slide s ws (fw_more s), wrap32 (fw_more s + ws)) else (s, fw_more s))
    with (s1, m1) by (subst s1 m1; destruct (_ <=? _); reflexivity).
  cbv beta iota zeta.
  destruct (cs_avail_in (ds_strm s1) =? 0); [exact E1|].
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as [s2 n] eqn:E2.
  pose proof (CF4_read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as E2'. rewrite E2 in E2'. cbn [fst] in E2'.
  cbn [fst]. unfold fw_insert. dsred. destruct (MIN_MATCH <=? _).
  - rewrite CF4_insert. rewrite <- E1, <- E2'. unfold CF4; dsred; reflexivity.
  - rewrite <- E1, <- E2'. unfold CF4; dsred; reflexivity.
Qed.

Lemma CF4_loop : forall n s ws, CF4 (fill_window_loop n s ws) = CF4 s.
Proof.
  induction n as [|n IH]; intros s ws; [reflexivity|].
  rewrite fill_window_loop_step. destruct (fill_window_body s ws) as [s1 b] eqn:E.
  pose proof (CF4_body s ws) as E'. rewrite E in E'. cbn [fst] in E'.
  destruct b; [exact E'|]. destruct (_ && _); [rewrite IH; exact E' | exact E'].
Qed.

Lemma CF4_high : forall s, CF4 (fill_window_high s) = CF4 s.
Proof.
  intros s. unfold fill_window_high.
  destruct (_ <? _); [|reflexivity]. destruct (_ <? _); [unfold CF4; dsred; reflexivity|].
  destruct (_ <? _); [unfold CF4; dsred; reflexivity | reflexivity].
Qed.

Lemma CF_fill_window : forall s, CF (fill_window s) = CF s.
Proof.
  intros s. apply CF_split; [| apply fwT_fill_window]. unfold fill_window. rewrite CF4_high, CF4_loop. reflexivity.
Qed.

Definition GZ (s : deflate_state) : Z := ds_gzhead s.
Definition INS (s : deflate_state) : Z := ds_insert s.

Lemma GZ_read_buf : forall s dst n, GZ (fst (read_buf s dst n)) = GZ s.
Proof.
  intros s dst n. unfold read_buf. cbv beta iota zeta. dsred.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [reflexivity|].
  destruct dst; dsred; (destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]); unfold GZ; dsred; reflexivity.
Qed.
Lemma INS_read_buf : forall s dst n, INS (fst (read_buf s dst n)) = INS s.
Proof.
  intros s dst n. unfold read_buf. cbv beta iota zeta. dsred.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [reflexivity|].
  destruct dst; dsred; (destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]); unfold INS; dsred; reflexivity.
Qed.

Lemma GZ_insert : forall n s str, GZ (fill_window_insert n s str) = GZ s.
Proof.
  induction n as [|n IH]; intros s str; [reflexivity|].
  cbn -[GZ update_hash Z.ltb Z.eqb Z.add Z.sub Z.land arr_get arr_set wrap16 negb].
  destruct (negb (ds_insert s =? 0)); [|reflexivity].
  destruct (_ <? _); [unfold GZ; dsred; reflexivity|].
  rewrite IH. unfold GZ; dsred; reflexivity.
Qed.
Lemma INS_insert0 : forall n s str, INS s = 0 -> fill_window_insert n s str = s.
Proof.
  intros n s str H. destruct n as [|n]; [reflexivity|].
  cbn -[update_hash Z.ltb Z.eqb Z.add Z.sub Z.land arr_get arr_set wrap16 negb].
  unfold INS in H. rewrite H. reflexivity.
Qed.

Lemma GZ_slide : forall s ws more, GZ (fw_slide s ws more) = GZ s.
Proof. intros s ws more. unfold fw_slide, slide_hash. destruct (_ <? _); unfold GZ; dsred; reflexivity. Qed.

Lemma INS_slide0 : forall s ws more, INS s = 0 -> ws <= ds_strstart s -> INS (fw_slide s ws more) = 0.
Proof.
  intros s ws more H Hs. unfold INS in *. unfold fw_slide, slide_hash.
  destruct (_ <? _) eqn:E; dsred; [| exact H].
  dsred in E. rewrite H in E. apply Z.ltb_lt in E. lia.
Qed.

Lemma GZINS_body : forall s ws, GZ (fst (fill_window_body s ws)) = GZ s
  /\ (INS s = 0 -> MIN_LOOKAHEAD <= ds_w_size s -> INS (fst (fill_window_body s ws)) = 0).
Proof.
  intros s ws. rewrite fill_window_body_eq.
  set (s1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then fw_slide s ws (fw_more s) else s).
  set (m1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then wrap32 (fw_more s + ws) else fw_more s).
  assert (E1 : GZ s1 = GZ s /\ (INS s = 0 -> MIN_LOOKAHEAD <= ds_w_size s -> INS s1 = 0)).
  { subst s1. destruct (Z.leb_spec (ws + (ds_w_size s - MIN_LOOKAHEAD)) (ds_strstart s)) as [L|L].
    - split; [apply GZ_slide | intros H Hw; apply INS_slide0; [exact H | lia]].
    - split; [reflexivity | intros H _; exact H]. }
  destruct E1 as [G1 I1].
  replace (if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then (fw_slide s ws (fw_more s), wrap32 (fw_more s + ws)) else (s, fw_more s))
    with (s1, m1) by (subst s1 m1; destruct (_ <=? _); reflexivity).
  cbv beta iota zeta.
  destruct (cs_avail_in (ds_strm s1) =? 0); [split; [exact G1 | exact I1]|].
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as [s2 n] eqn:E2.
  pose proof (GZ_read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as G2. rewrite E2 in G2. cbn [fst] in G2.
  pose proof (INS_read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as I2. rewrite E2 in I2. cbn [fst] in I2.
  cbn [fst]. unfold fw_insert. dsred. destruct (MIN_MATCH <=? _).
  - split.
    + rewrite GZ_insert. rewrite <- G1, <- G2. unfold GZ; dsred; reflexivity.
    + intros H Hw. rewrite INS_insert0; [unfold INS; dsred; fold (INS s2); rewrite I2; exact (I1 H Hw)|].
      unfold INS; dsred. fold (INS s2). rewrite I2. exact (I1 H Hw).
  - split; [rewrite <- G1, <- G2; unfold GZ; dsred; reflexivity|].
    intros H Hw. unfold INS; dsred. fold (INS s2). rewrite I2. exact (I1 H Hw).
Qed.

Lemma GZINS_loop : forall n s, GZ (fill_window_loop n s (ds_w_size s)) = GZ s
  /\ (INS s = 0 -> MIN_LOOKAHEAD <= ds_w_size s -> INS (fill_window_loop n s (ds_w_size s)) = 0).
Proof.
  induction n as [|n IH]; intros s; [split; [reflexivity | intros H _; exact H]|].
  rewrite fill_window_loop_step. destruct (GZINS_body s (ds_w_size s)) as [G I]. pose proof (w_size_body s (ds_w_size s)) as W.
  destruct (fill_window_body s (ds_w_size s)) as [s1 b] eqn:E. cbn [fst] in G, I, W.
  destruct b; [split; assumption|]. destruct (_ && _); [| split; assumption].
  replace (fill_window_loop n s1 (ds_w_size s)) with (fill_window_loop n s1 (ds_w_size s1)) by (rewrite W; reflexivity).
  destruct (IH s1) as [G' I']. split; [rewrite G'; exact G|].
  intros H Hw. apply I'; [exact (I H Hw) | rewrite W; exact Hw].
Qed.

Lemma GZINS_high : forall s, GZ (fill_window_high s) = GZ s /\ INS (fill_window_high s) = INS s.
Proof.
  intros s. unfold fill_window_high.
  destruct (_ <? _); [|split; reflexivity]. destruct (_ <? _); [unfold GZ, INS; dsred; split; reflexivity|].
  destruct (_ <? _); [unfold GZ, INS; dsred; split; reflexivity | split; reflexivity].
Qed.

Lemma GZINS_fill_window : forall s, GZ (fill_window s) = GZ s /\ (INS s = 0 -> MIN_LOOKAHEAD <= ds_w_size s -> INS (fill_window s) = 0).
Proof.
  intros s. unfold fill_window. cbv zeta. destruct (GZINS_high (fill_window_loop 263%nat s (ds_w_size s))) as [G I].
  destruct (GZINS_loop 263%nat s) as [G' I'].
  split; [rewrite G; exact G' | intros H Hw; rewrite I; exact (I' H Hw)].
Qed.
