(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeLW0.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeLW0 () := KReplay.lz_vm "##xMI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<DeflateState=d!s3%_state00!t&cFillWinModel5fw_wf!szd>RefDeflSafeLW04FWX000C56Stdlib6ZArith6BinInt1Z2ltC!v?n<ds_lookahead!t#o=MIN_LOOKAHEADC47Corelib4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!sF=bool!sF/7Numbers7BinNums1Z!vi>3leb!sC=add!sC=sub!vKo9ds_w_size!s|o;ds_strstartK!w%A1C!|#n8fw_slide!s{o7fw_mor!szc6ZIface6wrap32!xO=eq!xOp;cs_avail_in!s~o7!xQ%mK!{h?1K!|NA!xkc9!t`&Lz8read_bufK!sxk6rb_dst!z_q9fw_inser!#6Io=set!#6J+!w:B2C!sF;3fst!uco6wf_ws!#6b2!#7$$3and!#9b?e!yo@2!sD=8positive!sKI3!uho5wf_sl!~:=mul!#4Howf!xe$!u9sws!wz82eq00!y7uz!{qo>ds_windo!#:sh!t|3ins!t|o9ds!~m&!}k=list01I4!yj&9micromega:ZM!s1';!z#%!t\$!#@C>!sr$0K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE5!sIE!t7F!#5+G!uRE3Op2!#=6>!va$1!wH<8B!v:&C!zW@CZ!sT$Checker_soun!#:>2!#3b+1!srA=!sr0C!zG<4find!#C3h9!#C3$_i!#H_<>pow_pos_nonneg!#8J<pow!#6T74True!#;Q=:pow!t'&!#3'A2K!v^@!#3'/2!y7D5Psatz06!sOK2!tl<3nat!sEC1!t5K5!sOK7!v+N1!#5K?1!#5,E8!sJF5!}KI3!vH<6option!x'8!#3+13!t^F3!t^I!#4eE7!#C3=N0!#L[<8leb_spec!#7q;8BoolSpec!#?`p;!#P7&_wf!ygK!#80>3Pol!#6L-!#F15!#E?o8fw_constC:!s{`!#[I12WF:FWX0!#SK%!w}<eq!w}B7reflect00!#Yv73no!#K0o;!#Od&_wf!#Moods_hash_shif!#^<s!t$$mask!#E%rw!s|t8!#F#$_h!#PK<snd!zKt=!zK$!xK'!#=jh7arr_len!w;tindow!s|o7ds_prev!z6x!#a%r7ds_!#fHr>ds_match_sta!#Y%qds_high_water!t$o:cs_next!#_Vq8cs_inpu!u|p;cs_tota!#aSvwrap!uwsadl!wsd!~e/get!#afa!#qN6!#D^F7!#J&75False00!#6Gs9!#=l$ame!t%t>!t%$!#c^j!#eV+@fill!#Zj&bodyC!wpnC!t'3_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Record FWX0 (s : deflate_state) : Prop := {
  fx0_insh : 0 <= ds_ins_h s < 65536;
  fx0_hw : ds_high_water s <= ds_window_size s }.

Section WF.
  Variables ws hs : Z.

  Lemma FWX0_same : forall s s', FWX0 s ->
    ds_ins_h s' = ds_ins_h s -> ds_high_water s' = ds_high_water s -> ds_window_size s' = ds_window_size s -> FWX0 s'.
  Proof.
    intros s s' X E7 E9 E10. destruct X. constructor.
    - rewrite E7. assumption.
    - rewrite E9, E10. assumption.
  Qed.

  Lemma FWX0_same' : forall s s', FWX0 s ->
    0 <= ds_ins_h s' < 65536 -> ds_high_water s' = ds_high_water s -> ds_window_size s' = ds_window_size s -> FWX0 s'.
  Proof.
    intros s s' X E7 E9 E10. destruct X. constructor.
    - exact E7.
    - rewrite E9, E10. assumption.
  Qed.

  Lemma FWX0_slide : forall s more, FWX0 s -> FWX0 (fw_slide s ws more).
  Proof.
    intros s more X.
    unfold fw_slide. cbv zeta. unfold slide_hash in *. dsred. destruct (Z.ltb_spec (ds_strstart s - ws) (ds_insert s));
      destruct X; constructor; dsred; assumption.
  Qed.

  Lemma FWX0_read_buf : forall s off n, FWX0 s -> FWX0 (fst (read_buf s (RB_window off) n)).
  Proof.
    intros s off n X.
    unfold read_buf. cbv beta iota zeta. dsred.
    set (len := if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)).
    destruct (Z.eqb_spec len 0) as [L0|L0]; [exact X|].
    destruct X.
    destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; constructor; dsred; assumption.
  Qed.

  Lemma FWX0_insert : forall n s str,
    ds_insert s = Z.of_nat n -> fw_wf ws hs s -> FWX0 s -> 0 <= str -> ds_insert s = ds_strstart s - str ->
    FWX0 (fill_window_insert (Z.to_nat (ds_insert s)) s str).
  Proof.
    induction n as [|n IH]; intros s str Hn HW X Hstr Hins.
    - rewrite Hn. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert]. exact X.
    - rewrite (fill_window_insert_step (ds_insert s) s str) by lia.
      replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb]. cbv zeta.
      pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_hsr _ _ _ HW) as Lhs. pose proof (wf_sl _ _ _ HW) as Vsl.
      pose proof (wf_hmask _ _ _ HW) as Vhm. pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wmask _ _ _ HW) as Vwm.
      pose proof (wf_pl _ _ _ HW) as Vpl. pose proof (wf_hl _ _ _ HW) as Vhl. pose proof (wf_hs _ _ _ HW) as Vhs.
      pose proof (wf_look _ _ _ HW) as Vlook.
      set (s3 := set_head (set_prev (set_ins_h s _) _) _).
      assert (Hh : 0 <= update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) <= ds_hash_mask s).
      { apply update_hash_range. rewrite Vhm. lia. }
      set (s4 := set_insert s3 (ds_insert s3 - 1)).
      assert (X4 : FWX0 s4).
      { subst s4 s3. constructor; dsred.
        - rewrite Vhm in Hh. lia.
        - exact (fx0_hw _ X). }
      assert (HW4 : fw_wf ws hs s4).
      { subst s4 s3. destruct HW; constructor; dsred; try assumption; try lia.
        - rewrite arr_len_set. assumption.
        - rewrite arr_len_set. assumption.
        - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wf_hb; rewrite Vhm in Hh; lia | apply wf_pb; exact Hi].
        - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | apply wf_hb; exact Hi]. }
      destruct (Z.ltb_spec (ds_lookahead s4 + ds_insert s4) MIN_MATCH) as [Sm|Bg]; [exact X4|].
      replace (Z.to_nat (ds_insert s - 1)) with (Z.to_nat (ds_insert s4)) by (subst s4 s3; dsred; reflexivity).
      apply (IH s4 (str + 1)); subst s4 s3; dsred; try assumption; lia.
  Qed.

  Lemma FWX0_fw_insert : forall s, fw_wf ws hs s -> FWX0 s -> FWX0 (fw_insert s).
  Proof.
    intros s HW X. unfold fw_insert.
    destruct (Z.leb_spec MIN_MATCH (ds_lookahead s + ds_insert s)) as [Big|Small]; [| exact X]. cbv zeta.
    pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hmask _ _ _ HW) as Vhm. pose proof (wf_hsr _ _ _ HW) as Lhs.
    set (s2 := set_ins_h (set_ins_h s _) _).
    assert (Hh : 0 <= ds_ins_h s2 < 65536).
    { subst s2. dsred.
      match goal with |- 0 <= update_hash ?t ?a ?b < 65536 =>
        pose proof (update_hash_range t a b ltac:(dsred; rewrite Vhm; lia)) as R end.
      revert R. dsred. rewrite Vhm. intros R. lia. }
    assert (X2 : FWX0 s2) by (apply (FWX0_same' s); [exact X | ..]; subst s2; dsred; try reflexivity; exact Hh).
    assert (HW2 : fw_wf ws hs s2) by (revert Hh; subst s2; dsred; intros Hh; destruct HW; constructor; dsred; try assumption; lia).
    replace (Z.to_nat (ds_insert s)) with (Z.to_nat (ds_insert s2)) by (subst s2; reflexivity).
    remember (Z.to_nat (ds_insert s2)) as n eqn:Hn.
    rewrite Hn. apply (FWX0_insert n s2 (ds_strstart s - ds_insert s)); subst s2; dsred; try assumption; try lia.
    revert Hn. dsred. intros Hn. rewrite Hn, Z2Nat.id by lia. reflexivity.
  Qed.

  Lemma FWX0_high : forall s, fw_wf ws hs s -> FWX0 s -> FWX0 (fill_window_high s).
  Proof.
    intros s HW X. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook. pose proof (wf_wsz _ _ _ HW) as Vwsz.
    pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_ins _ _ _ HW) as Vins.
    unfold fill_window_high, WIN_INIT, MAX_MATCH.
    destruct (Z.ltb_spec (ds_high_water s) (ds_window_size s)) as [C1|C1]; [| exact X]. cbv zeta.
    destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [C2|C2];
      [| destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [C3|C3]; [| exact X]];
      destruct X; constructor; dsred; try assumption.
    - destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))); lia.
    - destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
  Qed.

  Lemma FWX0_body : forall s, fw_wf ws hs s -> FWX0 s -> ds_lookahead s < MIN_LOOKAHEAD ->
    FWX0 (fst (fill_window_body s ws)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefDeflSafeLW0 ()) [] "#+\$p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g001LS11p,2wsp,2hsf0O3g002`S12f1O1g0045S13g004QS14f2!s:$5jS15O2g007DS16g007bS17Q!sy$8BS18O2S19Q!s9+bS1:Q19Q18!s:%Q1:O2S1;g009@S1<g009]S1=!tX$g00::S1>g00:WS1?f3O1Q15O2!t@$;mS1@f3O1!s4$=ES1A!sw%g00=eS1Bf3!sl'?:S1C!sQ$3g00@NS1DQ1=Q!s:%!sK$O2O1O4Q!si'f3!sC&O4n010!s#$20000!u/$9g00A[S1Eg00B8S1Fg00CPS1Gf1O1O1S1Hg00DdS1IO2S1J!s|'8f1g00EBS1KO4!uu+!su%EbS1L!sF$G4S1M!tl$@f1O1Q14!s|$2O1f0O3!sr+g00HFS1Ng00I\S1Of1!sZ$!sS$f0O2O!wg%K6S1PO4S1Qi201xi212s2i221nn20011!uK$120121122!ub1S1Ri232s1i245more1!sZ33124!x<$2g00KVS1S!u_&0O3O1i251ppB0125g00L3!yt-3f2O4g00MFS1Tg00MaS1Ug00N=S1Vg00N[S1WQ!s%:g00O@S1X!w2%Y!s,%ZO1S1[O1S1\!s7%]O1S1^O1S1_!xP&S1`Q1U!s3$Q1V!t%7^O1!s$,S1aO1S1bO2S1cO2S1dg00Oe!u<-4f3O4Q1U!wt&4!wt%4!zP&Q7S1e!t7'!t{&f!tY+g!sJ%T!su-5f4!su&IQ14f5!sn&Rh!sJ-6f5!vW$T:S1h!yT$?f6!{&'3g00T!sx/7f6O4Q!sO$g00UgS1if7O1Q1g!sR$WB!sR-8f7O4Q1T!tO%g00XUS1jf8O1O2!s:$!s2$Q1@!s9%O2Q16!tO$g!s+$!t[%DQ1>Q1>f0Q14f:!sa%@!s/%O1!sB%!sW$!sC3S1kO3i261z!yF$6!t&'!sW-9!sW'!s/$S1l!tE+f0Q1kO3!s`':!s%%g00YkS1mg00ZKS1n!{u$[7S1oQ!s3'WS1p!sP%\5S1qQ1:f2O2f1Q!s2%3O2S1rO4S1sg00\SS1tQ1:!sa$]1S1ug00]US1v!s;'^@S1wg00^_S1xQ1xg00_?S1yg00__S1z!t9%`JS1{!tq${!s7&mS1|!s1%aPS1}!sB$fO2S1~g00b3S2!#3,$XO2S21O3S22Q!s9&!yo&2S23O3!s;%g00bVS24!s@+5O3S26g00c;S27Q26!yV$cbS28O7g00dBQ!u9&Q1yO2S29g00ddf0f2g00eVS2:Q18Q1KO2!w5$8g00f0f0f!xq$KO3dg00f\!t^$If1O3O4S2;i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!x2$:i2;4__x2!s4$;i2<4__x!xN%<!xN+!z1'!y9%eQ1ff0O2S2<f1O2f2O2S2=Q2=O3pB112:!s+$;!s+$<f0!z7&!zG&!|L&i2=7__arith!td$=!{6$l!xJ$g;S2>Q1lg00hKS2?Q1f!~9$[O1S2@O2S2AQ13!}p$fO2S2B!}~&2@O2!s?%g00i3S2CQ1f!s<$S2DO2pB1000!s+%S2E!~['!si$Fg00iPS2Gg00ilS2H!s`%f1!{Q$000i2>2Ha!v5$>S2IQ2FQ2G!tF'!t'/!sF$Jp-0!v[-:g00jPS2KQ1ng00k0S2Lg00k\S2M!sD%lES2N!s1&nS2OQ!s%-g00mMS2PO1O1S2QO1S2RO1S2SO1S2TO2S2UQ!sn$Q!si$Q2SO2S2V!s:1RO2S2WQ!t>'ml!s-%nU!{h'!sO'OQ!t8$2S2XO3!s;'PO2S2YO3!s$%g00o>S2ZO2Q1m!~?$O3Q!~I&Q!~D$Q!~J'ojS2[!{W$f2!~H&4O2S2\O4f1Q1rO4Q!~G+10HS2]!|/,wQ!~8$Q1yg010lS2^!sB7Q1u!s=9z!tV$!~@%IO2S2_g011PS2`!~0,!}q'1S2aO2S2bO4Q28O7!s{A2bQ2`Q25!sS&O7g0127S2cQ1xO1Q!u:9!syB_!sy$3!sy&S2dQ!su^g012YS2e!t$$5Q!#4_$`Q22!t,+f!t,C!w39g013<S2g!sB7f6O6!u[B1Q2`!wY'bO!t\,hO7!t^,^!v\\6!x+I6g013`S2ig014G!t[$~g014jQ1[O1O3S2j!xH+O8!s$%Q29Q2;!#6_$!#6S$!#6J$!#6B$!#6:$!#62$i2?4__x4!s4$?i2@4__p!#6j$@!~t2!#>?'f3O2S2kQ1Uf3f2!#>-$!s>$2O2S2l!#A+$f4f3O2!#6|%!sK&Tf7!s[$!vm%2!sw+!#7P/!}#$mf5O2f6O2S2n!#5|$2nQ2DO2!#5n0!s+2!#7r1!s+$?!s+$@f0Q1`Q1jf<O1Q1@!s,%4f<!#80%f3f6f7f8O9!#8,$i2A6__sat0!s6$Ai2B!s6%1!s6$BO2O6Q1if9O1f1O6!#9g&Cf9O1Q1lO3S2oeQ2og015HQ!#Kz%!uZ$?!#9S$=!s%$V!~4'\!#E-%2pQ1V!~F/qO2!sM$!#=H%rO!w&$s!#AT'g015jS2tQ1UQ!s=-Q13!#:f&2sO2Q1<!sD/O3Q1<!td2;O1Q!t,%Q1@f;!sk%8Q!t$%!sQ1<!sQ+S2u!vk&!tA+!sC$uO2Q12Q!#Ij&!#L?-!s5$;f1!#Mf'Q1Bf>!t,&Cf>!{9%vQ!#NE'>!#NE9>!sU'!#NE3R!#KR6O3O1f1!uC5=!uC-wQ1@f=!vu&6N!#G$,!t;'f=!{u,2KQ1nQ2L!#:X0QO2S2x!#:X&17fS2y!s1%8O!s-%90!x=+zQ!#:U$YO3O3Q!#:ADQ1rf2Q!#:A%O4f1!s2,!#:7&!#7vX!#6z$1!#EO$!#9g&YO2S2{!sC'!s+$!#5d$2pO2!s1'qO2S2|O3!#6#&!zj'O3S2}O3O3S2~!#8{/!#8x^Q2{Q27Q21!#72&30!su+!uWP1!t}-!}8$24!#6M$!}=%3!u7$!#9}%!u/'!#6WPQ!#65+UQ1=f0Q1>f2!z%&f!|>$hQ1:f3f!xZ$!sJ$2!sJ%!tL$2f3!#5B3!#F&5?f?!#5#$?!#4x&1f8O5!#4t$f4O7Q1TQ!#Z\-Q2vO3Q1Tg019NS32f>Q2v!#72%!#4s$4Q2v!#5t$!}C$!s='@!s=&>Q1@!}K/3O!#8+&!t611Bf?!~5+?!~5$33!tI$Q32f?Q33!tD233!tD%?!tD1!s=%>!uZ/!tD'!#3j08Q19Q1EQ1FQ1GQ1Bf@!tM+@!tM%4O1O1Q1IO2!#Xz'Q34Q!#Yj2Q1L!s=$!#Ya%Q3!#Tl$!s-$!#Qc$!#4J&@!#4J-3Q1Q!#Y0DO3O1f0!vI4A!tz+AO1O!vF,BQ1BfB!sC+B!u?%5!vY35!vY%B!vY25!vY+B!vY4!t,$CQ1BfC!t,+C!t,%6!t,36!t,%C!t,26!t,+C!t,0!w^BD!t>+D!t>%7!w^77!w^97!w^-7!w^&7!w^3D!w^\32fEQ1BfE!tr+E!wV$!v/11BfF!sG+F!u;%8!vB%F!vB28!vB+F!vB2!sv1G!sv+G!sv%9!sv%G!sv29!sv+G!sv-!w8BH!t'+H!t'%:!w87:!w89:!w8-:!w8&:!w83H!{p]!u{-I!tv+I!w<$!ux$I!ux11BfJ!sM+J!sM'!v0$J!v0-g01:cfKQ1CfKO1fI!vB&BfK!sc+K!sc'BfL!s;+L!t<%0!#\U5M!#@u$@!s/%S3;!sG$!tf%DQ1=f0!uy+!#FP+2q!s;&S3<Q14fN!sk'!s/$S3=!#]4+!t?%=Q3;!sY+>!t1+f0Q!sR/!#9S'!#>m$!#>k+s!#>G'!#;WF6Q2!x~$?Q27Q!#\j,Q1|!sF$|!sF$!#NQ%5O3S3@!#=]'!#;PU!vJ%=Q2=f0O2!vC/f0!#;\$f2O2!#Z6<N!y$%N!#Z6'!#Z'+3>O1Q2>Q3>Q2AQ2EQ2IQ2J!tJ-!#C7:OQ2TO1S3AO2S3B!sB'y!s+$zQ2UO3!s:'!#WJ'XQ2YO3S3C!#V_$!#C?$!t+3!#Wd%Q2x!#Cf%S3D!#Ci1O!#Ck82\!#Ck-S3E!#Vz%S3F!#Cl`~!#U_/!#BgB!#B:,!#S|:!#UMC!#ThZ!#XuG_O2S3G!uJ$!#D?+HQ!#TNi3?!#TNG3?Q2iQ!#T25!#D[N!#T+$Q!zk/!#Dd,3!#Dd&2O!#Dd&4f!}M$k!sM&5f4O!#Sr&3O2S3IO!#Sd'_!sB%Uf4!#S}4=!}9,1f!#Sy&f7O2f5O2S3JO2Q13Q3J!#T%D!#T/=!#E}$PO1Q1@!s,%4fP!#F+&BfIfJfKfL!#T$+C!#Sp$2!s6$Ci2D!s6%!~J%D!#T$$CfMO1fC!#T$+!#9~&M!#9~,!uS&!#6v$!#7c0O3!#6m%3!#O7$!#<+;f2!#;p'S3K!#wU+2!#;r6f2!#;q'f!tN$4!se$!#wF'!#;[I!#82$g01<?S3LQ1H!tM$g01<aS3M!uh'!s<$3Q1JO2Q3KQ18Q!sB,!u0$3!u0'!#>\5!#T-+8f5!uA$S3N!uD35!uD,!#E6%5!#:R$O!vz2R!vz'!s/$S3PO3S3Q!#>CL1!u-0!#Ht'3S3Rf6!u303NO3O1ei2E2A0!vF$Ef0O1g01=DS3SQ3R!s3%]S3!#v=/Q3OQ3Pf@Q2!|k$3OO2!#]t/!#7c2xQ3CO3S3U!#7X1S3V!#<Y6!#5Tr3HQ!#c<95O6!#54,!#4uF@!#QuW!s+$!#a81!#QZ$f1O2Q2<!#3g-1O2!#3k%!#`[/2qf!#Q~%f4!#3E5!#336@f0Q1cQ1@fS!z0%S!#3/&NfOO6!#>,&!#5~-:Q!wZ/p!s7$Ef!#<@'qQ1:!#4|$Wf3!#<D+O4S3X!#<<`1!#Aj+!#Y#$24!#}f,3YO2S3ZQ25O!#XHh3Q27Q2{!sr3!#ClF!#XK&23O3S3[!#Co95O3Q2{O3Q3Z!#XJ&!sC%1~!#D&%\!ya]?i2F4__x5!s4$FQ!x12!#Fa&1>f4!#D1$!s9&2f4O3S3]!z<%!z?%3!#Di14O2S3^!#:]&O2Q2m!z'H!#gA$F!#E1$!z-2Q14f6O1Q1@f6O1f8f9O!u]%=O9!#X94!#4M$:Q3QO3S3_O!#Tl&5Q3_O!#SR1_O!#6I'3!s@-@!s@&@!s@4j!s@&j!s@2g01?5S3`!sE%3`!sE5@OS3a!sE&a!sE5AhS3b!sE&b!sE5C>S3c!sE&c!sE-!$+5'1DSS3d!uq0e!~d%3eQ3P!#Ve'S!#8,/5!|,%fQ1I!#N<$3!#3;+!#9E$S!#9E&!s/$S3g!#?m$1IQ!t<+1Lf!#U_+!$-6$4f!#U]'!sr-T!sr'!s/$S3hO3S3iO!#_B1!to/!uh$!sl%3fQ3e!#]y+!s$3!xv=1Lf6!tm,!#Y4%6!tm&3gO3S3jO3S3k!y@+6Q3k!y@3k!s^,!y@2k!zX+!y@3!s@$j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!#E&&!y#,!uX$l!y#&lQ3g!y#:6!y#%m!y#13h!xd88!vu,!#Yg%8!xd6U!xd'!s/$O3S3n!xaAk!xa+mQ3l!xa;!#o:;3i!#@{9!#`|7!#34'n!#`w,9!yT09!u],!#[N%9!u]6V!u]'!s/$S3oO3S3pO3S3q!yb3q!sl,!yb2!s@$@!s@4j!s@&j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!yb5!uK$r!yb&rQ3o!yb:9!yb%s!#3c<W!vR'!s/$S3t!y}8;!wF,;!vX%;!wF6X!sr'!#r,$3uO3S3v!z$Aq!z$+sQ3r!z$=!y'$:!y'0!#_o+!$3g,!#3Y$tO3S3wO3S3x!xh3x!sQ,!xh2!s@$@!s@4j!s@&j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!xh5!uK$y!xh&yQ3t!xh::!xh%z!#3L1u!xM8<!vh,!#~G+!xM4Y!xM'Y!#3L&{!xJAx!xJ+zQ3y!xJ9!#3J<v!#3J@32f<!#3B,{!#gk4!yA-=!uW,=!uW%=!uW6Z!uW'!s/$S3|O3S3}O3S3~!s[,!yK2!s@$@!s@4j!s@&j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!yK5}O3S40!yK%40Q3|!yK:=!yK$41!#35<[!vA'!s/$S42!yf8?!w5,?!vX%?!w56\!sr'!s/$S43O3S44!yiA~!yi'41Q40!yi;!xt:>!te,>!te%>!te&42O3S45O3S46!s@,!xY1!s@%@!s@4j!s@&j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!xY4!u:%7!xY&7Q42!xY:>!xY%8!#VW$49!x\+43!xA8@!vZ,@!v@%@!xA6]!xA']!#3%%4:!x>@46!x>+8Q47!x>7!#3#;44!#?KA!xq4!t[$!u2+!xL1!y>/A!ub,A!sV%A!ub6^!ub'!s/$S4;O3S4<O3S4=!y?%A!y?5!s@$j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!y?5!tx$>!y?&>Q4;!y?:A!y?%?!y?&@O1S4A!~x6_!v,'!s/$S4B!y]8C!vy,C!vy%C!vy%S4C!su0`!su'!s/$S4DO3S4E!ycA=!yc+?Q4>!yc9!xa:B!tf,B!tf%B!tF%FO1S4GQ4BO3S4HO3S4I!xL%B!xL5!s@$j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!xL5!tx$J!xL&JQ4B!xL:B!xL%K!#8@%S4L!~e'D!x-8D!vF,D!vF%D!x-'M!x-0a!x-'a!~h'N!x'AI!x'+KQ4J!x'5!~f=E!~fH!x^-!tY$1!u:&!x32!y'/E!uc,E!uc%E!uc'O!uc0b!uc'!s/$S4PO3S4QO3S4R!y%%E!y%5R!y%%E!y%5!s@$a!s@4b!s@&b!s@4c!s@&c!s@-!y%5!t^$S!y%&SQ4!#W7:E!y%%T!#>C<c!ue'!s/$S4U!yA8G!v\,G!v\%G!v\'V!su0d!su'!s/$S4WO3S4X!yDAR!yD+TQ4S!yD7!xB:F!td,F!td%F!td'YQ4UO3S4ZO3S4[!x#%F!x#5[!x#%F!x#5!s@$a!s@4b!s@&b!s@4c!s@&c!s@-!x#5!t^$\!x#&\Q4U!x#:F!x#%]!~&+^!~&'W!wg8H!v%,H!v%%H!v%'_!wg0e!wg'e!~&'`!wdA[!wd+]Q4\!wd3!~$=X!~$H!x?-!tW$!wo$H!wo4!xd/I!ua,I!ua%I!ua'a!ua0f!ua'!s/$S4bO3S4cO3S4d!xe%I!xe5!s@$a!s@4b!s@&b!s@4c!s@&c!s@-!xe5!tD$!#aw%4eQ4b!xe:I!xe%!#aw=g!uK'!s/$S4!#aw8K!vB,K!vB%K!vB'h!su0h!su'!s/$S4iO3S4j!y$Ad!y$+fQ4!#az3!w~<J!tb,J!tb%J!tb'kQ4gO3S4lO3S4m!wc%J!wc5!s@$a!s@4b!s@&b!s@4c!s@&c!s@-!wc5!tD$n!wc&nQ4!#`[:J!wc%o!}J+p!}J'i!wK8L!ug,L!ug%L!ug'q!wK0i!wK'i!}J'r!wHAm!wH+oQ4n!wH1!}H=j!}HG!w{/!tU$!wS$L!wS4!xH/M!u_,M!u_%M!u_'s!u_0j!u_'!s/$S4tO3S4uO3S4v!xI%M!xI5!s@$b!s@4c!s@&c!s@-!xI5!t&$w!xI&wQ4!#YX:M!xI%x!}-=k!u1'!s/$S4y!xa8O!v$,O!v$%O!v$'z!su0l!su'!s/$S4{O3S4|!xdAv!xd+xQ4w!xd3!wb:N!t`,!$8p+!t`%}Q4yO3S4~O3S50!wG%N!wG4!s@%b!s@4c!s@&c!s@-!wG5!t&$!ua$UQ51Q4y!wG:N!wG$52!|j'53!|j'{!w/8P!uM,!$0E+!uM$54!w/0m!w/'m!|j&55!w+@50!w+'52Q51!w+/!|h=|!|hH!w_-!tS$!w7$P!w74!x+/Q!u],Q!u]%Q!u]'6!u]0n!u]'!s/$S57O3S58O3S59!x,%Q!x,5!s@$c!s@-!x,4!sh%:!x,&:Q57!x,:Q!x,%;!|N=o!to'!s/$S5<!xE8S!uf,!#zS+!uf%=!su0p!su'!s/$S5>O3S5?!xHA9!xH+;Q5:!xH1!wF:R!t^,R!t^%R!t^'@Q5<O3S5AO3S5B!w'%R!w'5!s@$c!s@-!w'5!sh$C!w'&CQ5<!w':R!w'%D!|2+E!v`&5>!vk8T!u3,T!u3%T!u3'F!vk0q!vk'q!|2'G!vhAB!vh+DQ5C!vh,!|0<5?!|0H!wC-!tQ$!vs$T!vs4!wh/U!u[,U!u[%U!u['H!u[0r!u['!s/$S5IO3S5JO3S5K!wi%U!wi>!sN$L!wi&LQ5I!wi:U!wi%M!{n=s!tU'!s/$S5N!x%8W!uL,W!uL%W!uL'!#Qd0t!su'!s/$S5PO3S5Q!x+AK!x++MQ5L!x+/!w&:V!t\,V!t\%V!t\'RQ5NO3S5SO3S5T!vg%V!vg>!sN$U!vg&UQ5N!vg:V!vg%V!{R+W!{R'P!vO8X!tq,X!tq%X!tq'X!vO0u!vO'u!{R'Y!vLAT!vL+VQ5U!vL'!{P=Q!{PH!w#-!tO$!vW$X!vW=1LfY!uY,Y!uY%Y!uY'Z!uY0v!uY'!s/$S5[O3S5\O3S5]!w?&]Q5[!w?:!%7~$5^!{$=w!t,'!s/$S5_!wW8[!t|,[!t|%[!t|'`!su0x!su'!s/$S5aO3S5b!wZ@!vY,\O3!we+^Q5]!we,!vc:Z!te,Z!te%Z!te'cQ5_O3S5dO3S5!#Nj%5eQ5_!vH:Z!vH%!#Nj&S5g!za'a!v08\!tI,\!tI%\!tI'!#NR0y!v0'!s/$S5iO3O3S5j!v0Hd!v0-fQ5!#N]%!zm=b!zmB!vc'5j!v0&jQ5i!v0:]!v0%k!yR={!uQ'!s/$S5l!vH8_!vH,!$8`%_!vH'm!su0|!su'!s/$S5nO3S5o!yRI1Lf]!t6,]!t6%]!t6'p!t60z!t6'!s/$O3S5q!w,-k!#56,q!z>$3!v=8^!v=%r!yG+s!yG'n!u}8`!tm,`!tm%`!tm't!tm0}!tm'!s/$O3!uwL^!t0,^!t0%^!t0'uQ5lO3S5v!u_-r!u_-v!u_%!yo=o!#~1A!v:1`!t3%!yN;~!uX'!s/$S5w!vO8b!uE,b!uE%!#fB$5xO1S5y!sx/p+01@!s{&!s2+S5zO3S5{!v^La!t?,a!t?%a!sn%|O1S5}Q5wO3S5~!va,!uc%a!s5$!vj,~!vj%g01E0S60fbQ5xQ5zfcO4!v~-:Q!th$1Q1Lfc!tG,c!tG%c!x#&61!u]3A!u]-!#uR$3Q1;!ws-!$7#6f0O3O3S62Q32ff!s=,1O3S6!{E$!v1%!#w8+f!xH$S64Q!#]<%!$hf-!sJ'3!sJ%5Q!#\`%3!#7L4f4O3S66O2S67Q1UQ66!uG3G!uG-!#hU$2O2!yg3j!|{$68!|{'69!ym5p+01I!ss-!#a~$!yp3f7O3O2S6:!y%1!w^,f6!w]%!{p9f7!{o>i2G2X2pB112GS6;i2H4Hpos!s7$Hi2I2Hn!s2$Ii2J3HS!sP%Ji2K3HL!s3%Ki2L3HC!s3%Li2M3HW!s3%Mf0!xP?!%+\+1f0O4!x]%<Q32fi!sJ62f1O!w_$=!xj7!%To,f2!sr$1S6>Q!#[8%!xw6!sW,4f3!sW'?Q!#YU%!y+6!sW,5f4!tX%@O2S6A!y9$@!xD3J!xD-J!y9;m!#3z,S6B!y69L!sp-L!y68!ti,8f7!uB$2S6C!yC;!sT,7f6!up'D!wi0f8!wx2Of9!~K$4f9O1f8O2O2S6EO3S6Ff!$`t'?fT!$li'S6GQ1d!s@%g01FOS6H!s1%G]S6I!$AS&gO3S6J!sg'i!#K1$!s;$K!s;&!s]'I3S6L!#Gy$!t1+!$_8&3b!#Ef$!%3o&!%6P'6NO3S6O!tU+JGS6PfZ!tt$h!si$Q!xW'!sZ%!s>%2!%V+$h!%V+'a!~%%R!un%S!ti2K`S6T!#B%$!s~+U!ti'a!#=o$>!sv,!ti&VO3S6W!y~-`!$+2&3!s2&Q2@!t?%X!sL,1j!$%Q&U!s2&!#@2%!sP%Y!sM'!#=@%S6ZQ1UQ5|Q1gO2S6[!sp+g01M4S6\!#yd&3Q!s2%!$gs%S6]!ti-c!#wK&3!s2&!sL+^!sw/NOS6_!#w#&3Q!s2%Q!%Lh$1VQ1\O1S6`O2S6a!sd%b!sa+OiS6cQ1GfeO1!u/%d!uk-!|;$f!wK%e!t'&e!tR+f!sM$=Q!sg%g!|b%F!s2+S6gO2!ws+Q@S6h!sB+!sg%i!u;/RUS6jQ1Gfh!sc%k!t>&kQ!u+'l!sU/SmS6m!#j^&UQ!s2%Q1f!sQ%n!yA'mfjO1!xm+3!sh/UAS6oQ1Gfk!t?%p!t?&p!t?&!}x%S6q!sr,k!t1%!#4T,!sh%l!sh%r!sh&r!sh2s!|t$!sY&f0O2S6tQ13f0!y4$O2S6u!tg/VVS6v!t@$IfnO1!#<h$!#A-%6w!uC$]O1S6x!t2,i2N1ipB112NS6y!t=&!t3&!$lh&2S6z!u/-!t0%Lfo!t0'!#eE%6{Q!}#%!#4v'!s{$|!s{4h!s{&}!s{4Tfp!s{'~!s{&~!s{770!s{1!yC%Q!y>%p!y>'O2!t/4!sG$qO1!t4&7!{_&71Q!v3/!t4'2g01WdS73!#6X0p!#6X%pO1fo!uA$74f!#5U&1?Q74!#6T'eS75fJQ1deS76fI!#46-Q6I!sP$O!#6T$eS77fH!#6W'!sA$!s?'8fG!s`1L!s`&!t4,9fF!#6Z'!sb%6N!s?$:fE!sb'P!th'h!sZ%;fDQ6SeS7<fC!t-1T!t-,!sR&=fB!#5w'!t-&V!s?$>fA!#3~,`!sB$S7?!vv&?!#5i%eS7@f@!#3#,j!sO&A!}<%7AQ1@!s9&B!sW&C!%#`/!%Zg$6`O2S7DQ!%ZT'6`O!#<K&6a!#HQ0S7E!%Y_%!%Z/$6`!%Z/+pB012>S7F!%Z%/!sh0!sF$Gp-0!s%%!w]$!s%4!%%::3AO1S7HO2S7I!%$P,X!%$n'S7J!sc&!s/+!sl+!sY,V!%%P$7K!s\+L!s\'L!s\33BQ!sN+!%%J-!%&3%!$lA<!s+5q!#FA$2S7Mf7!%F^,!s2/5!sM&6O2O4!$ly0!$q~C!%ZE:Y8S7N!$l:U!wc$24Q2!$9+$27Q2_!$jz&6S7OQ!%YSbi!$lR9{O3S7P!$lZ$3Z!$nX4!t#F!%ZT+7Q!$lw$!$u9W2d!$u9:9!$u9/!s|R!sy9:!%ZJC!wX'1!$Rr$2`Q1~!u^+R!$qrb_!%,{07S!%/<v!%/1%!$s$&S7T!v,;;O6S7U!uKE!zGce!te$!$uZ$!$sU0!zF$V!z<T`Q3[!uU+W!%08+!$t?V!$t7$i2O4__x6!s4$Oi2P4__x7!s4$P!${J$i2Q4__p!%mH$Qi2R4__p!%<6$R!#6kA1hQ1:f5Q1IO3g01Y\S7X!#MD&!#NF-^f3!%0A$!#8i&f3O2S7Y!#Mv0TQ2lf8O2Q1Tf:Q1Uf8!#D3%Q2k!#:G&_!#5\$Zf!#Qy'f:!tM$Q!tH,UQ1=f:!sp%eQ1ff9O2S7[!#:v$1IQ1=f7!#N?$!tN/!s+D!$v`=!s+$O!s+$P!s+$@!s+$Q!s+$R!$~1%!#:o$m!#nr$S7\Q1Uft!#Q`12!#RR,!s2%O2!sZ&!#H^$p+01mO1O1S7]!sM,!$wx&!s5&ftQ!#p3$fnfof;fDfOp+01hp+02EOA!$x5$!%34$i2S!%3D$4!s6$Si2T!s6%!%S$$Ti2U!s6%!%$%$U!va'4!#>Y%^O2S7_e!#>W/7DQ7EQ7FQ!#=CC1!#=LB2OQ7HO1S7!#NI$7a!sG07`O2S7b!#=;+3D!%?W,S7c!#=1&c!%?9C!%??%!%oB%4!#<9%8O2S7dO4f2!sG26!sG&!yp$eO4!%oe$!#=T?:O2S7ff:!#=H,!s2/5!s2-3!s_&7M!sI/!#=_G!#9+O<O6S7g!#4DA5Q2`!#<[/7PQ3ZO3Q2b!#<M'!#95b1Q27!%q|,!#eV$7h!%,,m!#;E&3Y!t&%i!t&J!voQ=O6S7jQ!#<>F!t#:!#:r<>!#>tF!#C3\!%`t+!%1U$7k!#C@5!wP`7h!%2n,bQ2{!%2Vh7iQ27Q3Z!yCh!%2g$b!{G&`Q!#=YR!%3O'e!z:'5!%31&!sq+S7l!#=o0!#=s\!#=k$!#=c$i2V4__x8!s4$Vi2W4__x!sf%Wi2X5__x1!#M|$X!#>6$!#>-$!#=~H!s%+!#=0%!%3f0!%:_%!#=w$!#=-'1f8!#g\&f3!s2%Tf>Q1Uf<!#Z{&7mQ1TQ7Zf@!s\+=!#=d2!s<'>f;f9O!%5O+=f;O3S7n!#>-%=f<!#>-'!$d$%!s>$9!#>K$!s9&!sE$<!tJ%o!#><O!#>HZV!s+$W!s+$X!#>Z:7\!#<F$ftO2S7p!#>0&!#=y&1mO1!#i@%!s0$!#>5&!#>0+p,2ws!#>5'Q!$/@$fofpfqf;!#><+1op+020!#>F$F!#>F-!#><$!#>2$!#>$,=Q7BQ7^!#X`$2S7qef=!#Za,\!#>D%!#^l%7r!#b/%eS7sf<!#W+,c!sO&!%#s%7t!sO,uf;!sx-_!sO&v!sO&v!#_f%eS7w!z9$!sL$cQ1G!sO&xO1S7y!sG$zf9!#Wv,FQ!sB%!#^J%7{!tA,|f8!uT'yQ!sG$!#]D'7x!#BS$eS7}f7!tg-j!su&!#^D%7~!tg+80f6!sO-m!tg%8!#cT%8!#cP&eS82f5!#ZQ%8!#cO6!#b`$Q1Ofq!#]f%qO1fp!|c$1S83O1S84!tM%84!#dy&85!zU%eS86f4!t,-fO3Q!sC-7f3!uY$u!#_h3IQ1Ofr!t@&rO1fq!t#%8!#_y%89!tB&9!#_y5eS8:f2!sn$!#bp5Q!sk,;!sk&;!#at5eS8<f1!sY$!#b`5!sk-=!sk&=!sk9>f!#bd;83!#b`?!t2$!t4'!#^i%8?!uf9@OOi2Y5wf_ibpB012Yi2Z5wf_h!s5%Zi2[5wf_p!s5%[i2\5wf_w!s5%\i2]6wf_ad!#N/$]i2^!s6%!%R5$^i2_7wf_wra!&I6$_i2`5wf_ti!s5$`i2a8wf_inlen!s8$ai2b5wf_a!sG%bi2c5wf_n!s5%ci2d!tk$w!s5$di2e!u1$h!s5$ei2f5wf_ms!s5$fi2g5wf_sl!s5$gi2h7wf_look!s7$hi2i6!tK$!sV%ii2j9wf_hshift!s9$ji2k8wf_hmas!s[%ki2l!tP$!s{%li2m6!sZ$r!s6$mi2n!sE$!sy%ni2o8wf_w!sf+oi2p!vn$!sf%pi2q6wf_ws!&F-$qi2r!v~$!sE%ri2s!sE%!t,%si2t!sE$!t,%tfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OLn300!%TI&1L112t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y!#y%38!}M&8O1f7!}M%AO3S8Bg01Z9f9Q6Ef1!%Tb&c!&Hv&!#g<$cQ6E!$?9$9O1O3e!sM&6_!sM06_!sM%!s=&!sM+!&12$!sM+1i!sM%!s=&3eO6Q12!s:$g01[TQ1Of:!t{&:O1f9O2O!vV%3i2u2X!%]3$uS8Ci2v3HW!s6%v!$&N0!%pw&1NQ8AO1Q1P!#|J%8De!x+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$!|k%1!tP$2i2w1d!$'D%501!$'A$w126f[fWfSfOf7f3f1!%L/%!#RX$Gi2x3_H!&7^$x!tF%!st%n211!xu'2!s/&i2y1!te%y!tk%!sQ=!sL%i2z3_H!#Y\$z!sS'0!sS<{3_H!uI%{!sSE|3_H!#3S$|!sSE}3_H!s3%}!sSE~2_!u\%~!sRC!s+$J!sLHK!sLHL!sLHM!sL=i301apB213!%^V,i311bi321ri331en10213113201021013311!yc$2131!s+$2!%dy+N!%dy,f0O6i343Hm!sM%!#YE$3i352X!s8%5i363HS!w_$36i373HL!s3%7!u'+!#3e$1!w?4383HC!sS%8!sSE93HW!sS%9!sS?2130i3:2Sl!sR$:f0O!$<d$!%;Y$2wO2Q3LQ!%2p$2Q3MQ49Q1E!s7'O2!%g&+?!$0S&2Q!%e=4@!$0p'!~L1!%e=2B!%e=$8E!%e=2BQ4GQ!&'b'8F!%dfN4@f@!tE08EO3O1e!xq,Q4AQ!%d:/BQ4F!t=&fA!#5d%4FO2Q!#Lz1!#]J2V!%uq3WO3Q3UO!&9q=!%_Ib{Q2i!#P{&5!#Sb%3ZQ!&8g$!#Rpg1!%{?23\!%{4%!#Tni3ZQ27!%vsL!#[3CiQ2}!sr37S!#Sn`!xi313f3!&9F'4!%t+%!#;r&f!$B['If2!%fY%!#Qk&6f4O3Q13!s[&!#O\%4O2S8G!#Q#Xf0Q1?!%69$!&3++Q!%6E$Q!&3x$f5f9f<f@!%sH&!uA1!&%V1!%|1b5!yF37V!yF&1!#w4R!#pl$[!#pl'!#Y8'!%y0b!wQ$2!wl,1O2f0!wl%!%ds&1!%k`&!%dZ0!%wf9!w;&C!%:a,!wU&f9!&>j&!%dE>8FO3S8H!#Or$32fBQ8HO!$_q,14Q8!%'X%!%9\2@!s@&!%9v6!s@%!%9v6!s@$!%9v7!s@%!%9v6!s@%!%9v6!s@%!%9v?!uX%I!{Y%8I!#7u&!#NN%!%9['!&;i%!$+o&!$O>-DQ4MQ!&:q'8J!$N^?8H!#9k$>Q4KQ8I!$ce+!s$3!wZ=1LfCQ4C!ta'3S8KO3S8L!wk+CQ8L!wk3L!xn+!wk3L!y%+!wk3!s@$j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!wk5!uX$M!wk&M!wT+O!$Wo6CO1O1S8N!$T^1!wg%!x/7EQ4OQ!&>-&S8O!x/AL!x/'8NQ8M!x/;!$Vx;8J!%bOV!tc$!xN'F!xz0FQ4YQ!&?s'8PO3S8Q!xm3!$wE%F!xm5!s@$@!s@4j!s@&!%9N6!s@$!%9N7!s@%!%9N6!s@%!%9N6!s@%!%9N?!uK%R!xm&R!ud'!}Z'^!xQ,G!xQ:HQ4_Q!&A;'8S!xQAQ!}Z+]Q8R!xQ=!wT$!$Yj0GQ4V!tW'3S8TO3S8U!wT3!$ri%G!wT5!s@$@!s@4j!s@&j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!wT5!uK$V!wT&!ud+!}C9G!}C%W!}C4H!wp:IQ4aQ!&D5&S8!%B;@8U!}C+WQ8V!wp9!}A=S!%`FCI!}9-XO!%`F>JQ4kQ!&En&S8YO3S8!$l2%J!xV5!s@$@!s@4j!s@&j!%8:3`!s@%!%907!s@%!%906!s@%!%906!s@%!%90?!u:%!$,t%8[!uS'!}+'p!x:,K!x::LQ4qQ!&H$&S8\!x:AZ!}++oQ8[!x:;!wE:KQ4h!tY'3S8]O3S8!$g[%K!wE5!s@$@!s@4j!s@&j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!wE5!u:$_!wE&_!w-+!|u8K!|u%`!|u4L!wa:MQ4sQ!&;|$O3S8a!waA^!|u+`Q8_!wa7!|s=\!%^:R!t[$!x$$M!x$4!xa/NQ4}Q!#X<$O3S8bO3S8c!xG%N!xG5!s@$j!%863`!s@%3`!s@4a!s@&!%9+6!s@%!%9+6!s@%!%9+?!tx%d!xG&d!u9'!xG&!%8i'1C!%<L$!x'6PQ54Q1C!%6\$S8e!x'Ac!x''52Q8d!x'9!w%:OQ4z!tW'3S8fO3S8g!w%%O!w%5!s@$j!s@33`!s@%3`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@-!w%5!tx$h!w%&h!vj+!|J8O!|J%i!|J4P!wE:QQ56Q1C!%9Q$S8!%Jn@8g!|J+iQ8h!wE5!|H=e!%[tR!tY$!wd$Q!wd4!xE/RQ5@Q1C!%7]$S8kO3S8l!x'%R!x'5l!x'%R!x'5!s@$a!s@4b!s@&!%9$6!s@%!%9$?!t^%m!x'&m!tw'!|-'E!wg,S!wg:TQ5FQ1C!%6Z$S8!&+p@8l!|-+DQ8m!wg7!ve:SQ5=!tU'3S8oO3S8p!ve%S!ve5p!ve%S!ve5!s@$a!s@4b!s@&b!s@4c!s@&c!s@-!ve5!t^$q!ve&q!vN+!{j8S!{j%r!{j4T!w%:UQ5HQ1C!%9M$S8s!w%Ap!{j+rQ8q!w%3!{h=n!%Y\R!tW$!wH$U!wH4!x%/VQ5RQ1C!%7s$S8tO3S8u!wg%V!wg5!s@$a!s@4b!s@&b!s@4c!s@&!%8|?!tD%v!wg&v!t]'!{N'W!wK,W!wK:XQ5XQ1C!%6X$S8w!wKAu!{N+VQ8v!wK5!vI:WQ5O!tS'3S8xO3S8y!vI%W!vI5!s@$a!s@4b!s@&b!s@4c!s@&c!s@-!vI5!tD$z!vI&z!v2+!{28W!{2%{!{24X!ve:YQ5ZQ1CfY!uX%!%Q^@8y!{2+{Q8z!ve1!{0=w!%WDR!tU$!w+$Y!w+4!we/ZQ5cQ1CfZ!u3%}O3S8!&&z%Z!wK5!&&z%Z!wK5!&&z%Z!wK>}O3S9!&&z%90!tC'!zn'g!w/,[!w/:\Q5hQ1Cf\!tz$91!w/A!&%w'5fQ9!&%w1!v,<[Q5`!tQ'3S92O3S9!vf$a!s9%!v,0!s@%b!s@4c!s@&c!s@-!v,4!t&%!&R[%94!un+!zR8[!zR$95!zR4\!vI:]Q5pQ1Cf]!u>%6!vI@9!%18'95Q94!vI/!zP<91!%U+R!tS$1!$zT%!vh2!wI/^Q5uQ1Cf^!u1%7O3S98!w/%^!w/5!s@$c!s@-!w/5!sh$9!w/&9!t%'!z6's!vk,_!vk:`Q5tQ1Cf`!t`%!&'o@98!z6+rQ99!vk1!ui:_Q5m!tO'3S9;O3S9<!ui%_!ui5!s@$c!s@-!ui5!sh$=!ui&=!uR+!yr8_!yr%>!yr4`!v,:aQ5}Q1Cfa!t|%!%VV@9<!yr+>Q9=!v,,!yp=:!%RlR!tQ$!vL$a!vL4!w,/bQ5yQ1Cfb!u/%@O3S9A!vk%b!vk>!sN$B!vk&B!sg'!vk9b!vk%C!vk4c!vk:d!%:J+dO1Q!%xs&O1Q1C!s1$3S9D!w$AA!w$+CQ9B!w$/!u~:cQ61!tb'3S9EO3S9F!u~%c!u~>!sN$G!u~&G!uK+!u~8c!u~%H!u~4d!u~:e!u~,e!u~%e!u~,e!tw%I!u~AF!u~+HQ9G!u~'!y~=D!%QBR!tO$!vE$e!vE=1Lff!uB,f!uB%f!uB,f!uB%JO3S9K!vk&K!s?'!vk36e!v_4g!v_:h!tC,h!tC%h!tC,h!tC%L!v_@!u^,JO!#8`'6eQ9K!vj,!uh:g!tK,g!tK%g!tK,g!tK%MO3S9N!uh&N!uA+!uh3g!uh4h!uh:i!tC,i!tC%i!tC,iO1O3O3S9O!uhHM!uh-gQ9N!uh%!yR=L!%P#I9O!ug&O!tc'!ug&!%BP+C!%pL&!uW4l!uW,l!uW%l!uW,l!vt%P!xAI1Lfj!st,j!st%j!st,j!st%Q!u}-8!~Y-Q!xn$!%Nw8!%2y$9R!w~4l!uM:m!tW,!$Tn$!%n<%!tW$m!w~%!uJJk!sq,!&^2%k!sq,k!uJ%S!uJ,9R!uJ-S!uJ%!xR=P!xRA!%AJ+C!%mw&!ua4o!tn,o!tn%!%lO$9T!tq%o!tq%U!ugLn!sw,n!sw%n!ug,!&so$9VO!%Mh1n!s5$!up,V!up&60foQ9T!tW&fm!%Mg1!te$1Q1Lfp!tD,p!tD%p!tD,p!#5b$!%MJ,!%M-$sQ!%Ly,!%Lg$t!sQ%!s8%5Q!%bF%3!{v$!%L='C!%`$$!%Eh4w!uL%!y|2!%^`$!%KF16!$-F$H!s+$I!s+$J!s+$K!s+$L!s+$!%Iy+!%IP$vQ!%I6,!%Ho$w!u#/?Q!%_n%!u#%!%H''C!%\y$!u#5z!u#8!%[+$!%G&1!%Fc46Ff6Q!%F$$6JQ6KQ6MQ6OQ6QQ6SQ6UQ6WQ6XQ6YQ6ZQ6[Q6]Q6^Q6bQ6dQ6fQ6iQ6lQ6nQ6qQ6sQ6yQ6|Q70Q72Q!%82/74Q75Q76Q77Q78Q79Q7:Q7;Q7<Q7=Q7>Q7@Q!%4M1!$tt3!ug$!s%:!%2N2!$tV&!$tK'!$>S'7IO3!'4p3!$>p'xO3Q!'5L&!$tw+9W!t/&!s/+!t852U!'RD-S9X!sY'X!$@73!tY+aO3Q2V!%3hJ!$uX%\!$uc'7df6!$un19Q!$ud$!$uf37M!$u81!%3dc!$oR`!$rf%9Y!%3b29Z!$?h`!%2a$!t5$24Q1!t5&[!$?x3!%2ya!%-\F!$vrF5!$u^`!$y4C!w6'24Q7kO1!~r$!%3B/9\!$u+E!%2mC!w|b3Z!$Gn,{!$tR,!$Gnk9[!$AN6!%9\:!x?Xb!'%68!%2e2!$sth!s+$V!s+$W!s+$!$sU&!$sLDhQ1:f7!$Ow$!%2M0f7O2Q!%247:O2Q3]Q1Tf=Q1Uf;!%27&8!%Gm%f<!sv1S9]Q13f:!$r`%>f;Q2rO2S9^!#Eo$h!$s[&!s%$eQ1ff:O2f9O2f;O2O3Q!$s^%I!sg$f:O!%2KR!s+/!$s5Z!$s/%f0Q!%2K'Cp+02:!#<H$!%240!s<$1S9_!sK,Q1?!s0+@!s0&!%2H-:!%2H2qf;fD!$s2'l!$s2'3O!$r~$!$s2<!%1yC!y$@!#<-E!%HC/Y!#;e1`!#;2&`!'IqH!#:];:Q7f!#:]13W!%0]+e!%GV-!%0]]!%0BH9Y!#:4&!#88gb!$Sgj!%&KM!uv;jQ!#8EG!#=wU!%+<$!%-1j2b!#8f6!{3$7kO2S9a!#8qnY!#8q5!%6$2!t0aa!#8q8!#;y]!$Ya4l!#9e~!#9e'X!#9kQ!%-9,!$pW$!#8R%1f6O!%,{+6O3Q7mQ!#93,8Q!#9%77[f:!#8z'!sA&f:O3Q13f<!$Zy$!%,6~!%,6F!#9,$!%+{+!#8hB!#8c+!%+{?!#8m6p+027OE!#8rBqeQ7sQ7uQ7wQ7zQ7|Q7}Q80Q82Q86Q87Q8:Q8<Q8>Q8@O!xg%Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!+6P$!$|X$c!s+$d!s+$!$fn$f!s+$g!s+$!${F$!${j$j!s+$!$yd$!$y<$m!s+$!$|N$o!s+$!$|{$q!s+$!$yP%!s+$!$yG~!$yGe8BQ8C!wG$vQ!$vDa!$v?R!sb$!$v81!uf,!$qs5I!$rAGz!sLH{!sLH|!sLH}!sLH!$ui~!$uiyp!$ud1!$uU,0!$uU:i3;2N!{a$3;!sZ$20!s[$!t#$02!t2$!s'$i3<2b!t1%<!sg%i3=5Hmore!s5$=!#bp;18Q1;!+/g49O!+V?&Q!+Jh&!+-b/9!$e\'!';/%!$wN&9!$wN,!+-_-9!sR'!+-_Lei3>4Vins!u9$>i3?4Vwsz!s4$?i3@3Vw!sA%@i3A5V!%/_$213Ai3B3Vsl!s3$Bi3C3L!sO&Cg01]4!+X=%O2g01^N!s4+O6i3D5H!%0N&3Di3E1X!s1$Ei3F2HW!s2$Fi3G1!wZ%Go").
Qed.

  Lemma FWX0_loop : forall n s, fw_wf ws hs s -> FWX0 s -> ds_lookahead s < MIN_LOOKAHEAD ->
    FWX0 (fill_window_loop (S n) s ws).
  Proof.
    induction n as [|n IH]; intros s HW X Hl.
    - rewrite fill_window_loop_step. pose proof (FWX0_body s HW X Hl) as B.
      destruct (fill_window_body s ws) as [s1 brk]. destruct brk; [exact B|].
      destruct (_ && _); cbn [fill_window_loop]; exact B.
    - rewrite fill_window_loop_step. pose proof (FWX0_body s HW X Hl) as B. pose proof (fill_window_body_wf ws hs s HW Hl) as C.
      destruct (fill_window_body s ws) as [s1 brk]. cbn [fst] in B. destruct C as (HW1 & _ & _).
      destruct brk; [exact B|].
      destruct (Z.ltb_spec (ds_lookahead s1) MIN_LOOKAHEAD) as [Lo|Hi]; cbn [andb].
      + destruct (negb (cs_avail_in (ds_strm s1) =? 0)); [| exact B].
        exact (IH s1 HW1 B Lo).
      + exact B.
  Qed.

  Lemma fill_window_FWX0 : forall s, fw_wf ws hs s -> FWX0 s -> ds_lookahead s < MIN_LOOKAHEAD ->
    FWX0 (fill_window s).
  Proof.
    intros s HW X Hl. pose proof (wf_ws _ _ _ HW) as Vws.
    unfold fill_window. rewrite Vws.
    pose proof (FWX0_loop 262 s HW X Hl) as X1.
    destruct (fill_window_loop_wf ws hs 263 s HW Hl) as (HW1 & _ & _).
    change (fill_window_loop 263 s ws) with (fill_window_loop (S 262) s ws) in HW1 |- *.
    exact (FWX0_high _ HW1 X1).
  Qed.
End WF.
