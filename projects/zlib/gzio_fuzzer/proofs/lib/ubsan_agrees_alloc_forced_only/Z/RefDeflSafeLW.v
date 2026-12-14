(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeLW.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSafeLW () := KReplay.lz_vm "##~?I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC!tox;ds_strstart!t0y?set_block_!t4~<set!u?~!u?+match!u?~e:set_window!t/l6ZIface8arr_bli!u0z9ds!u/&K!{L?1!uMs6wrap32!|K=su!|Kz>ds!y#~!y#&>ds!|M~!|M&9ds_insert!#4P+4Init9Datatypes4bool!#4p-!sF$5Logic2eq!s@4!s`-prod00!u0l5ZProg3blk!tA<6option!tCn!z'&3arr!szl=RefDeflSafeLW3fwG!xLy8set_prev!t,~head!#5h}!z[%!t/l9!t/&Lz?slide_hash_loop!#3M;6to_na!#:]zds!tQ%size!t1y7ds!wk~9ds_w!u4~7ds!{$%!#4,68f_equal2K!#41@1!#7H|lit_buf!uw};ds_self_blk!t0y=!#=V'!t2};!x5&!t0~!{M&!t0}Bds_pending_bu!wW%!#?b;ad!#5lzcs_next_in!}$}strm!wmzcs_avail!u6|8cs_inputK!#@@:1!#35<list01I4!xE&9micromega:ZM!s1';!xZ%!u#$!#A4>!sr$0K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!#KS<8positive03!sKG!spH!uVE3Op2!z9?!ve$1!wL<8B!v>&C!z[@CZ!sT$Checker_soundK!#IQ@1!sxA=!sx0C!zQ<4find!#==8eq_ind_r!sD<transC5!w,+!v}&6IntDef!#O1%!sc77!#>@%!#3Qk!#Hi0A!#Pq$_sub_!#P|%!#4bkFillWinModel8fw_slideI!t,x5fw_wf00I!vDy3FWX!#][=2le!#Uo?2!#Pi73and!#O,t7arr_len!#=O<mul!#D\|!#BE%!#D\|!#H]$mas!#A:y!#Kv'!t1}=!#M%'hift!yl>!#NQ}lookahead!y>=p!#`6m!#@N0!#Z1$_h!v}~igh_water!#Ck|total!#E{~_wrap!#Dq|adl!v=n!#4,-get!#:Mx15CHAIN!t'z@!t'$_!#Y,+!t6l!#Z3+:!t+v!u<1:!u<&ame!~:<>pow_pos_nonneg!#:=74True!#;;=:pow!sf&!#K4A2K!#K4L2!#E<C5Psatz06!sOK!#Gp>3Pol!#F0-!#=R53!t6K!#ZA<3nat!sEC1!vBN1!#Mj?1!#MLE8!sJF5!sJF3!#J2H3!#L;D!#JU<!#ig&2!#GE76!#HH$!zd<8ltb_spec!#OD;8BoolSpec00K!}Hx!#Dl$1!#mu9x!#n7:or!}3>4land!wCI5".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition fwG (s : deflate_state) :=
  ((ds_w_size s, ds_hash_size s, ds_lit_bufsize s,
    (ds_self_blk s, ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s)),
   ds_strstart s - ds_block_start s,
   cs_next_in (ds_strm s) + cs_avail_in (ds_strm s),
   cs_input (ds_strm s),
   wrap32 (ds_strstart s - ds_match_start s)).

Lemma fwG_read_buf : forall s off n, fwG (fst (read_buf s (RB_window off) n)) = fwG s.
Proof.
  intros s off n. unfold read_buf. cbv beta iota zeta. dsred.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [reflexivity|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; unfold fwG; dsred; cbn [cs_next_in cs_avail_in cs_input];
    (apply (f_equal2 pair); [apply (f_equal2 pair); [apply (f_equal2 pair); [apply (f_equal2 pair); [reflexivity | try reflexivity; lia] | lia] | reflexivity] | reflexivity]).
Qed.

Lemma fwG_insert : forall n s str, fwG (fill_window_insert n s str) = fwG s.
Proof.
  induction n as [|n IH]; intros s str; [reflexivity|].
  cbn -[fwG update_hash Z.ltb Z.eqb Z.add Z.sub Z.land arr_get arr_set wrap16 negb].
  destruct (negb (ds_insert s =? 0)); [|reflexivity].
  destruct (_ <? _); [unfold fwG; dsred; reflexivity|].
  rewrite IH. unfold fwG; dsred; reflexivity.
Qed.

Lemma wrap32_sub_wrap32 : forall a b, wrap32 (a - wrap32 b) = wrap32 (a - b).
Proof. intros a b. rewrite !wrap32_mod. apply Zminus_mod_idemp_r. Qed.

Lemma fwG_slide : forall s ws more, fwG (fw_slide s ws more) = fwG s.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeLW ()) [] "##N&p%1p%2p'2g0000S10g001VS11Q11g0024g002QS12g0043S13g005YS14g007<S15g008bS16f2g00:CS17!s`%;\S18f2O1g00=<S19Q!s5%f!s7$ZS1:g00?1S1;f1f0O2O1O6O2S1<Q1:Q1;g00?NS1=Q1<O1f1!sF$2S1>Q1;Q12Q1>!s<&2S1?!sU%A3S1@Q1?!s?,A!tK$BXQ1AO1O2g00D8S1BQ1Bg00DXS1Cg00E2S1DQ!s%61Q1!tA$E!s-&F!sE/g00ERS1Gg00FeS1HQ1G!to%IQ!s3-J!s3/K!s3/LO2S1M!t$&N!s-&Og00GGS1PO2S1Q!s;&Rg00H[S1Sg00J6S1Tg00KUS1UQ1BQ10f0g00M4S1VQ13Q14Q15Q16f4Q!wN$Q18f4O1Q!wD%4O1f3!v}%f3f2!w:,W!s;%Q1=Q1WO1f3!w5'X!w5'X!s<&2S1Y!s:$@Q1Y!s:,Z!sK$ZO1O2Q1Zn010!s#$20101S1[g00NUS1\g00P8S1]g00PXS1^Q1[O1S1_!wn$R;S1`!s8$Q1_g00SYS1a!sH&bO4O2S1cQ1\Q1]Q1b!sX$U9S1dQ1cO1Q1bQ!sK%O1Q1Sf4O1O3!v9$VWS1eQ!vl$Q!vj$W5S1f!s7%O2Q1fQ1OQ1P!s/$N!sK$fQ!w_$!s/$FQ1L!s/$E!s8'1!s%$af3O1Q1^f3O1O4g00WUS1g!s4%!sM$!x[+!s4$J!s40I!s40G!s4'g00Y:S1hf3!s2$Z\S1i!t-+\@S1j!s4+]bS1k!s4+_DS1l!s4%O4S1m!wf$;Q12f3O1f!wf$n!wz%!s7'O2S1oO4S1pg00`mS1qg00aJS1rg00bkS1s!su$1g00dIS1tQ!s7'O2S1uO4S1vg00ekS1w!sA+S1x!ur&!vn;m!td,!tZ&O2S1yO4S1zQ!s}%{Q1xO4S1|!zO'n!zX+!uC,}O!~m$S1~!sC'!sz&=!sz&20O1S21Q1e!t['Q!tg+O2Q1vQ!t7$!s%$e!tu'O!u%+O2Q1pQ!tb$!s%$e!u7'N!uC+O2!uE$mQ1oQ1yg00gJS22!sB$mO2!y<'1g00gdg00hDS2!xD%i0Q!s0'P!sG%inS24Q1!uR$f1Q!s2%3O2!xI$jLQ1!wN%jjg00kNS25!s8'l9g00lXS26Q26g00m8S27g00mX!t#%nCS28Q11Q!s+$g00nfS29!s1%oIS2:O2S2;Q!s9+nQ2:!v]%<O3!s[%!sC'10S!sC+=Q2<O3O3g0118!sM';Q2=O3O4g011_O7g012?Q!ty&Q27O2g012af0f2Q22Q1Bg013SS2>O2Q1C!s6%43f0f2O2Q2>O3dg014_!vc$9f1O3O4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5S2?!wv+!t[$1!|N%f0f!xU$;f2f!uo$@!s4%!ts$O3pB112!s+%4!s+$5S2Af0Q1@!#6e&2!#44$i267__arith!ti$6O:!uz$1Q1uO2!s3&PQ1xO2O:g015>!sB$!{e+}O2S2BO!tm,f0!{],4!{]%4!wa%C!t>%71z!uQ$7Q2?Q!tc%=!tc2!tX%!ue&2BQ20O3!us/!sO&f3!uj$!sf+O!wf$C!xk$5\!tv%g016:S2DQ2DQ12f5O1f4O2!s4$=!s4'O2S2EO1S2FQ2FQ1:!sR,!sK&O2S2GO1g016YS2H!wT%!vu$7!wc+!s5%f0Q!t:+6O1f5!t:+!s4&O2O1i281f!uz$8!vJ$!w8+!sz+:O2O6Q!t8'!sH$EQ2Gf0O6O6i291H!se$9f0O1!vK$9Q1~g0176!w['O6O:S2I!vT$R!~w$!#9Z$!#9GYQ1TQ1UQ!#=]13!#=]+3!#=]'3O1f2!u%$@!#=W%2J!#=W+2J!#82%!vs$K!#=W%2K!#8H'2L!#=W%2L!s:,M!sK$M!s[%N!#<U&^Q2NO1S2OO1Q1`!s3$Q2OQ1a!s>&PO4O2S2Q!sV&2PO1Q1dQ2QO1Q2PQ!sF'RO1!sr$R!#;e$g!s0+!#;oXQ1h!sh$Q1i!sp+j!s0+k!s0+l!s0&O4!u{'RO1S2S!ur$RO1O2O4Q1qQ1rQ1s!sC&TO1Q1tQ2T!sE'w!s2%4!w#&2S!w&$!sd%!u:'!xg%|Q21O4S2UO3e!y+'S!tw&Sf3O1O3eQ!yGt2M!ws-MO1S2V!ws&MO1Q2V!ws$!s>$W!wS%X!ws'W!ws&XO1Q2WQ!sF'Y!ws&Y!ws+Y!wsdY!ws&Y!ws+Y!ws+Y!ws+Y!ws1YO1S2Z!ws$Y!ws4!sC$[!ws&[!ws-[!ws/Z!ws$Y!ws+!wb3Y!wb/i2:1bn0112:01!#F9$!~X$:!sW+g018_f2f1f0O!}E$Sf2!sa&;4morepB012;i2<2ws!s2$<i2=1!s1%=o").
Qed.

Lemma fwG_body : forall s ws, fwG (fst (fill_window_body s ws)) = fwG s.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  set (s1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then fw_slide s ws (fw_more s) else s).
  set (m1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then wrap32 (fw_more s + ws) else fw_more s).
  assert (E1 : fwG s1 = fwG s) by (subst s1; destruct (_ <=? _); [apply fwG_slide | reflexivity]).
  replace (if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then (fw_slide s ws (fw_more s), wrap32 (fw_more s + ws)) else (s, fw_more s))
    with (s1, m1) by (subst s1 m1; destruct (_ <=? _); reflexivity).
  cbv beta iota zeta.
  destruct (cs_avail_in (ds_strm s1) =? 0); [exact E1|].
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as [s2 n] eqn:E2.
  pose proof (fwG_read_buf s1 (ds_strstart s1 + ds_lookahead s1) m1) as E2'. rewrite E2 in E2'. cbn [fst] in E2'.
  cbn [fst]. unfold fw_insert. dsred. destruct (MIN_MATCH <=? _).
  - rewrite fwG_insert. rewrite <- E1, <- E2'. unfold fwG; dsred; reflexivity.
  - rewrite <- E1, <- E2'. unfold fwG; dsred; reflexivity.
Qed.

Lemma fwG_loop : forall n s ws, fwG (fill_window_loop n s ws) = fwG s.
Proof.
  induction n as [|n IH]; intros s ws; [reflexivity|].
  rewrite fill_window_loop_step. destruct (fill_window_body s ws) as [s1 b] eqn:E.
  pose proof (fwG_body s ws) as E'. rewrite E in E'. cbn [fst] in E'.
  destruct b; [exact E'|]. destruct (_ && _); [rewrite IH; exact E' | exact E'].
Qed.

Lemma fwG_high : forall s, fwG (fill_window_high s) = fwG s.
Proof.
  intros s. unfold fill_window_high.
  destruct (_ <? _); [|reflexivity]. destruct (_ <? _); [unfold fwG; dsred; reflexivity|].
  destruct (_ <? _); [unfold fwG; dsred; reflexivity | reflexivity].
Qed.

Lemma fwG_fill_window : forall s, fwG (fill_window s) = fwG s.
Proof. intros s. unfold fill_window. rewrite fwG_high, fwG_loop. reflexivity. Qed.

Lemma fwG_fields : forall s s', fwG s' = fwG s ->
  (ds_w_size s', ds_hash_size s', ds_lit_bufsize s', (ds_self_blk s', ds_window_blk s', ds_prev_blk s', ds_head_blk s', ds_pending_buf_blk s'))
  = (ds_w_size s, ds_hash_size s, ds_lit_bufsize s, (ds_self_blk s, ds_window_blk s, ds_prev_blk s, ds_head_blk s, ds_pending_buf_blk s))
  /\ ds_strstart s' - ds_block_start s' = ds_strstart s - ds_block_start s
  /\ cs_next_in (ds_strm s') + cs_avail_in (ds_strm s') = cs_next_in (ds_strm s) + cs_avail_in (ds_strm s)
  /\ cs_input (ds_strm s') = cs_input (ds_strm s)
  /\ wrap32 (ds_strstart s' - ds_match_start s') = wrap32 (ds_strstart s - ds_match_start s).
Proof.
  intros s s' E. unfold fwG in E.
  apply pair_equal_spec in E; destruct E as [E E5].
  apply pair_equal_spec in E; destruct E as [E E4]. apply pair_equal_spec in E; destruct E as [E E3].
  apply pair_equal_spec in E; destruct E as [E1 E2]. repeat split; assumption.
Qed.

Record FWX (s : deflate_state) : Prop := {
  fx_chain : CHAIN s (ds_strstart s - 1) (ds_strstart s - 1);
  fx_insh : 0 <= ds_ins_h s < 65536;
  fx_ins : ds_insert s <= ds_w_size s;
  fx_hw : ds_high_water s <= ds_window_size s;
  fx_ad : 0 <= cs_adler (ds_strm s) < 2 ^ 64 }.

Section WF.
  Variables ws hs : Z.

  Variable wk : Z.
  Hypothesis Hwk : 0 <= wk /\ ws = 2 ^ wk.

  Lemma FWX_same : forall s s', FWX s ->
    ds_head s' = ds_head s -> ds_prev s' = ds_prev s -> ds_hash_size s' = ds_hash_size s -> ds_w_size s' = ds_w_size s ->
    ds_w_mask s' = ds_w_mask s -> ds_strstart s' = ds_strstart s -> ds_ins_h s' = ds_ins_h s -> ds_insert s' <= ds_insert s ->
    ds_high_water s' = ds_high_water s -> ds_window_size s' = ds_window_size s -> ds_strm s' = ds_strm s -> FWX s'.
  Proof.
    intros s s' X E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11. destruct X. constructor.
    - rewrite E6. apply (CHAIN_same s s'); assumption.
    - rewrite E7. assumption.
    - rewrite E4. lia.
    - rewrite E9, E10. assumption.
    - rewrite E11. assumption.
  Qed.

  Lemma FWX_same' : forall s s', FWX s ->
    ds_head s' = ds_head s -> ds_prev s' = ds_prev s -> ds_hash_size s' = ds_hash_size s -> ds_w_size s' = ds_w_size s ->
    ds_w_mask s' = ds_w_mask s -> ds_strstart s' = ds_strstart s -> 0 <= ds_ins_h s' < 65536 -> ds_insert s' <= ds_insert s ->
    ds_high_water s' = ds_high_water s -> ds_window_size s' = ds_window_size s -> ds_strm s' = ds_strm s -> FWX s'.
  Proof.
    intros s s' X E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11. destruct X. constructor.
    - rewrite E6. apply (CHAIN_same s s'); assumption.
    - exact E7.
    - rewrite E4. lia.
    - rewrite E9, E10. assumption.
    - rewrite E11. assumption.
  Qed.

  Lemma FWX_slide : forall s more, fw_wf ws hs s -> FWX s -> ws + (ws - 262) <= ds_strstart s -> FWX (fw_slide s ws more).
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefDeflSafeLW ()) [] "#$t=p%1p%2p%3p%4p'2g0000S10g001VS11g01:>S12p,2wsp,2hsf1O3g01;\S13f2O1g01=9S14g00`mS15!sP$g00?1S16!s3&1=US17g00onS18g010SS19Q19Q18!s%/g00oIS1:O1O1S1;O1!s/%<!s/%O1O2O2g002QS1=f3O1O2f2Q!tk04O3!s715Q13g018_S1>f!t^%f5O3O1f3g00DXS1?Q11g00SYS1@fQO1!sJ$!uZ$>3S1AQ14Q17!tw1<O1S1B!tk%CO1S1D!s]'2Q14!s0$!sZ4!s%%D!uA+!sc$E!uJ%Q!tS&1>NS1F!t^%;\S1GfSO1O2g01?f!sw'!v;&H!t>&S1IO3!sf+@CS1JfTO1Q!s=,Q!sx'U9S1KfUO1O!v?%!s^-AhS1LfVO1Q!wz&!t<$:O1O2S1M!sO,0PXS1NfW!ue$h!sh$!v?+:!s;'!uz&h!uz+E!u%%OO2S1P!ud'!te+R;S1QfY!te&h!te/CHfZ!tb'h!tb-!tF'g00=<S1Rg01DkS1Sf[!vM&FOS1TQ!s7%!s]$!wx$U!w2%!u$%Rg00BXS1Vf\O1!u&$Q!s2%Q1=!s9%!s;&Rg01FkS1Wf]!sO+5Q1=f^O1Q1Wf^!s<%I!t%1?NS1Xf_!sB%TQ!s2%g01HNS1YQ1HQ1UO2S1Z!ta21HkS1[f`!s^+!s2$Q!sN5JJS1\fa!sN+!s2$Q!t%&7Q1BO1S1]O2S1^!u@/0aJS1_g00bkS1`fb!|d%!u//dIS1aQ1`fc!w|%b!t/&b!tS+!uv%_Q1`fdO1O1Q!sV%d!sr'!xF&ekS1c!s?-!u61KnQ1`fe!t2%d!t2&dQ!t|'!sO,MPS1eff!wA+!s2$Q1H!|F,Q1efg!xV&:O1!zS,Rg01NnS1fQ1`fh!t9%g!t9&g!t9&pB1000!so,h!t'%!sj,Q!se%i!se%h!se&h!se21!sV+f0O2S1iQ1Tf0!y+$!uE1PMS1j!sV$GfkO1f1O3S1k!s|&k!u:$CO1S1l!t+,i201ipB112!t7+!t,%!~a&O2S1m!t~-!t,%Kfl!t,'n!t,&nQ1O!s},!sx:h!sx&o!sx4Qfm!sx'p!sx&p!sxD!x}%Q!xx%m!xx'!v2-!t+'!sG$nO1!t1'q!t1&qQ!v&/!t1'3fmQ13Q1>fn!#7z$mO3O1fjg01QeS1rfrQ16Q1=fr!y/-2S1sQ1s!xK0[fs!|z-sO1!uH&!sF$VftO1Q1@ft!z=+\fuO1Q1Jfu!|G0!y<&v!y<%t!sw&t!y<&g0043S1ug005YS1vg007<S1wg008bS1xfwg00:CS1y!y0&wO1!s{$!s0$!#<@&=ZS1z!#7G&fvO2O1O6O2Q!s;$Q1X!sR+!s@$2!uw&!s;-2Q16g00A3S1{!s>20g01SBf0!s[&x!vT1|Q1|p,2wkO4Q1rf0Q!s8$!#9W+@f1!#4'&!sM%2S1}O3!v9%!s8+~!sU'Lf3O1!t8$@!s0%!#7~-!#8j+Q1Kf4!u@%@!s/$!sD2Qf5!sD%N!s/$!t=&Q1Nf6!s>%!zF1Nf8!#451!{?,9!z4&20!x$%20!{?F@f9!sw:Kf:!sw'!yr&21!sw8rg01TjS22f9!v0&6Q1=p+01B!wH023!t=+S24Q24O3!so+!s+PQ1rQ1uQ1vQ1wQ1xfyQ!z2+y!z2+y!y1&Q!z,-x!z,5y!z,7y!z,1Q1{!s95!sL$!uT/5Q25O3S26!yg,zO1Q!yZ%!yM-|!yM+|!yMA}!yM'}!yM7~!yM'~!yM0p+01@!yP8!wW&!yS9p+01C!x]'7!x]&7!yVG!s`&!yY9p+01D!s}'8!s}&8!y\9Q22!xD/!s~$!xG+!t4&!xJ%!s3&!xM3!uW%!xP3!sS/!xS/!s>1S29!xY'!sW22S2:O1S2;!{@0C!xj1<!v#/S2=Q2=!{C[f0g01VHfz!{I0z!{I,z!{I+z!{I6y!{I5z!{I7z!{I5!s9/S2>!sO,!u`/?Q2?g00gJS2@g00GGS2AQ1Qfz!t&%?Q!s5$Q2>O1!s='3eQ2@!s>$K!sM1K!sM&K!sM-11Q1N!sM,!s5$!sM&N!sM2@!sM1@!sM$S2B!s@'!sP,L!sP1L!sw&!s=%3ef7Q1rfzQ!uS$O3eO:g015>S2CQ1!w$'1!sc%f0!~/$i211zpB0121g01WjS2D!#G5'2EQ1T!wh$HO2S2F!{y'U!{e%1RQ1Z!{c-000S2G!sK'!sY$Hg01XRS2Ig01XnS2J!t&%f1O3pB0000i222Ha!tN$2S2KQ2HQ2I!si'!t'/!sF$LQ!tl&]O2S2MQ!ta,]!ta,^!ta3N!s|&!tL&]!tL,!tF'O!tF1^!tF3P!tF%p!#<%%2Q!tH$~!t@'}!t@3R!t@/!s\$!tB5S!tB1}!tB3Tp-!#4Q$!s%&g01YRS2Ug00hDS2Vg01Z2S2Wg01Z^S2X!sI%[G!s-%\0!s-&Q!{V&g01\oS2Y!s=%]XS2Zg01^7S2[O!#7Z$!sB$Q2[O2S2\O3g01^VS2]O2g00gdS2^Q2VO1O3g00i0S2_!s5$g00iPS2`!sa$!s+3g01_BS2aQ11O1f4g00inS2bQ11f4O2O4f4Q!sC&O4f2!s2-1Q!sL%3O2O4g00jLS2c!sC$g01_`S2dg00kNS2e!s;&0l9S2fg00lXS2gQ2gg00m8S2hg01`DS2iQ!sQ&Q2fQ!sG$Q!sB%hS2j!sB7f6O6g00jjS2k!sb90mXS2l!#Mr$nfS2m!wm$!#VX'9!#Uq%!#H1$g01aLS2ng01b3S2o!sR$H!uT%11_S2pO7S2qO7g01bVS2rQ2gO1Q2d!tJ7Q!uE9Q!tx9Q!ts$Q!tB&RO2S2sQ2nQ!u#&9!#5f'tO4Q2pO7!snB!s]%:O2S2ug0118S2vQ!ut,!ss&w!ss&S2xO7Q!uF+xO8O8g012?!t1,hO2S2yg012af0f2Q2@g00D8S2zg013SS2{!#6f%zg0143f0f2O2Q2{O3dg014_!uN%f1O3O4S2|i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!}M$6i274__x2!s4$7i284__x3!s4$8i294__x4!s4$9i2:4__p!s^%:!}b2Q1Af4Q14f3!#Rx'!#QE&3!#7c&f1f2O!s4,2f3!#<V3126!s+$7!s+$8!s+$9!s+$:f0!#3?&e!#AD'!s2,p,2wkQ1}!#<7$Jp,3HwkO7i2;7__arith!us$;i2<6__sat3!s6$<i2=!s6%4!s6$=i2>!s6%5!s6$>i2?!s6%6!s6$?i2@!s6%7!s6$@i2A!s6%8!s6$A!#:^%fXO6Q2EQ2GQ2KQ2LQ2MQ2NQ2OQ2PQ2QQ2RQ2SQ!#5H'!#3p%Q!#3i%!~j&!ym$}Q!~f&!|%p!{v%u!zq+~Q!~s:3O6S30!{7/~O8Q2yQ2|!z,%!yy%!yp%!yh%!y61AQ1if!wq$!x{$1O2S31!x^4!xL$?!#=H+}O3S32!xC$!x9&!t7%;!w|%!wr%!wh%!w^%!wT%!wJ&2C!tI$M!s+$!#>8&6Q1@f{!#I+0!#>D$Q!#>j5!sd$6f0!#Au,33!sW,!#@%$MO2!x^/!#?z$fSO6Q!#?d9!tO$!tE?!z}%0!t71!#C_%!t90!#K-&zO1O2fT!tA-h!tA1N!tA8h!tA0h!tA7!#dv$N!tA$R!tA,!#D\%fP!tA5i!sh'!{^]!{Ty!#8W$!x7,4!{d0Q!{Fc!#hL'f0O2!{R$!{H;P!w3%X!{4P!wJ-!w72!#O4-f1O2O2S35!#V[5}!#O+%36!#Db$36!#O+5!x'&11Q1of@f!uC$i2B2H!xE%B!s+$0!t\7!z~&1Q!tK6K!tK,!#QP%37!tKAmfA!tK%!tE1!{b+O9!#P~%!#I~$6Q2?!#Jm'S38Q38O3g01c8S39!sw$!~T&1!#Q]4f|!#NX+|!#NX'|!#NX5{!#NX&S3:!#N[+|!#N[6!s;,S3;!s<&{!sQ/2S3<O!#Yb+!#VH0f0O2S3=Q3=!}G'!#e<%fYO6!u86{!u8,{!u8+{!u86z!#Pj4{!u57{!#Pj4!s9/!u//!#6K/!uj+>Q3>!wH%TQ3;Q1Vf|!#D>%d6S3?!xq$!s=,!yD$!s2$Q3;!#vZ$4S3@!sI/O3Q3@!tA&}!v{-AQ1V!#Y^%2zQ!t$%!sL%~!sL-BQ1V!#Yf&4!s2&Q3BO2Q13g00J6S3Cg00KUS3DQ2zQ10f1g00M4S3E!#Wy2A!#Wy/AO!#Wy,A!w95p+01@!#Wy7A!w?6!s>1S3FO!#Wy,A!yT0GQ3FO2S3HQ3Gn010!s#$20000S3Ig00NUS3Jg00P8S3KQ1NQ3IO1S3LO1Q1Q!s3$Q3LQ1@!s>&MO4O2Q3JQ3KQ3MO1Q1K!sK&MQ!sC%O1f1!v|+!uM%!tw,NQ1V!s:&!xT%ZS3OQ3CQ3DQ3H!s~&1NQ3HO1S3P!tS&HO1Q3P!tS$!s>$Q!tS/Q!tS&!sK$QQ!sC%S3R!#9PF!#49%!#9P3!#Nb$bQ11f2O2f1!#N:+!#9i+!#9;=g00nCS3SQ11Q!s+%2uQ34O3Q2wO3Q2vQ!sB22wO3S3T!sJ$!#K,'!#9MC7!u5&!#?j%6Q33f!y9'6!#83$S3U!#@Q0!#G[+!#31%!wk&H!}M$!#9^KS3V!tE,!zQ/!~B4!tf$F!tS/S3WQ!#6l%6Q23!y2+X!#6u%!x|&EQ2:Q29!xW+!#c^$C!#wi$!#cM&!s<,!#_~,4S3Y!s],@!s]-K!sS4!s]1ZO2S3[f0!#@p+g01f7S3\Q11p-!#KA%!s21A!u,$!#eV2D!ub$2g01fQS3]!vK'j!xe$!uF-E!uF-E!uF+E!tg+E!tg%^!#;\$_Q1R!#rn%!#?1-Q3_!#4`$3_!wV0E!#6r7`O2O2f!ti$kS3a!s[$L!t:'2!u-%!uS%i2C1h!yD$C!#NP$0O!ua%AQ31Q1Tf!tt/2O2Q!u_9@!u_-K!uU4!u_1b!u_%c!u_;c!u_&cQ!u>'Q3aQ3c!u95!u;,D1q!u;$DO2i2E2WS!xI$EO2f0i2F2HC!s6$FS3dQ!xWQ!zi&!#8G1D!#8G/DO!#8G,D!#8G8C!#8G7D!#8G9D!#<c3!s<3S3e!#6I,eO1S3f!y|$!s3$Q3fQ1@!s>&g!#6+$h!#6L&g!wk$Q3hO1Q3gQ!sF%!xL91Q!uv9E!uv0E!uv/E!uv9D!uv8E!uv:!s>,S3i!uy/E!uy0j!uy-jO1S3k!uy&jO1Q3k!uy$!s>$l!uy%m!uy'l!uy&mO1Q3lQ!sF'n!#Eq&o!zZ;o!zZ&o!zZ1oQ1LQ3nO1S3p!|n1!|iC!s\$!wA8KQ!t^,q!t^;q!t^&q!t^1qQ!tV,!tX0D!#Gm%EO2S3r!{rY3EQ3jQ!w^$3^O2Q3b!yUD!#Aq4F!yX0F!yX/F!yX9E!yX8F!yX:!s>,S3s!yX/F!yX0tQ!sD$!#7U-F!#7U,F!#7U'F!#4t'F!#4t$u!#9u1F!#5S,!sS0!s]1vO2S3w!xF'x!xF;x!xF&x!#8;/!st$!#8;3y!xg-x!zG$wO1S3z!zGSw!zG=!u#+{!u#;{!u#&{Q!t^0{Q!tV,!zG;!s6$Fe!#>V+!yA2B!yA0B!yA/B!yA9A!yA8B!yA:!s>,S3|!yA/B!yA0}!#3s,}O1S3~!#3s%}O1Q3~!va$}O1S40O4O2S4!#;b&4!w4$KQ41O1Q40Q!sF%Q3XQ3XO3S42!uo$[Q16Q2<!tW'43Q4!#d<$12Fef5O!#D'$|!#W\,44f0O6i2G1HpB212G!sn$R!uN%Q3R!yB/S45Q45O3ef<!x#'RQ1[!sL$S4!#U\%4!#U\&e!#ZPI!#fq3!#H8$UQ2VQ2WQ2X!s5$!#pb$Z!s%-[!#m&$S47!wO$!sN/47O2Q2\O3O3Q2]O2!#I-&O3!#I02!s+5!#ps%6!#IL%6!#pnB!s\03!sl:5O2O4O4!#J4-d!#\`T3Tg01gI!#n0,9!#p-/2S48!#J3'!#o`A!t6?48Q2nQ!#o-,!#pTX!#fy88O6Q2q!s|]!#hOE!v=%;O2!u7+!tY99O6!tV/!wAA!v10O8!s$%!#N:F!s+$8!s+$9i2H4__x!sF%Hi2I4__x!sN%I!s+$:i2J4__p!#5,$J!|,<1TQ3Uf4O2Q14f5!#os$Af8Q14f7!#p936O2f:!#6X$16f4f5O2f6!#|Y0!s+2!#p?<H!s+$I!s+$:!s+$Jf0Q3!#kO%!#pH%HO!#pT+HO1!#Ty%H!#5_$k!#:i%H!#6t'!#Pf&f7fBfP!#k`%<!#PrL!tJ$V!#4[%@!s-$O2ef:!s>$\!s>&J!s>+9!#4k,fQ1`!s?%1S49!#4p%9!$@,%eO6i2K1!#Il$K!#;6$4!#W>+Q3NO2Q!#W<+G!#8%,GO1S4:!#8%%GO1Q4:!ti$!s>$;!#W<,4;!#7~$!sK%;Q!sC%S4<Q3VQ!#R^'!#RQ12:Q!#Qo$ZO2S4=!#Q=-Q3dQ!#Bq[j!#BiLtQ!#@J$vO2S4>!#=o%4?!#=o94?!z=%4?!#=o/4?Q1LQ4>O1S4@!#?OQ4>!#?O;!t^,A!t^;A!t^&A!t^1AQ!tV,!#?OB!#<a$4=Q!#<T5!#<D$!#<?+4<!#<?%4<!#<?0BQ4B!#<?44<O1S4C!zM&C!#<?&f;!{P&!sl%@!s-$!{P/!s>%J!s>+!{P4!s?$1S4D!t%&D!{P,!{K,i2L1bn200212L000010211000!s'$i2M2b0!uQ$M!s+$LQ13!zV'zQ10Q3@Q1=!#B]+!#iQ,Q3:!#At/S4E!v6'!#NQ/4F!#Au$Q4!#H6/4!|L$H!ux$GO1O2Q3EQ4GQ4HO2Q4!#c;-101S4I!}F,4IO1S4J!}F%4IO1Q4J!v_$!s>$K!}%%L!}I'K!#BI%LO1Q4!s6$4O2O1eQ13Q22!s[$O1S4MeQ4Me!$N,%|!tu$f{O3O1e!v6$F!s+'012FQ!$CJ'2B!$CF3Q!#l$'@!s1&!#^B+!sK'!#w@%!#kl/}!#kl+}O!#kl&}!#FK4f|!#FH3!#ii,!vg%A!#F1&!s@/2S4N!#7q$@Q!s0$!$Da2!t]0~!t],~!t]+~!t]6}!t]5~!t]2B!t]+~!t]0O!t]%NQ!s0$!$Ez+!#Id2@!#Id/@O!#Id,@!t`6~!#Ia7@!tc2NO!#IM,!sC-!#J$%!#6S/3~O!$G<7Q2!$Lq&4P!};&P!$G:F!s^$S4Q!s|8KQ3e!s|'R!s|&R!$G9:;!#JB$Q4QO2S4SQ4SO!$MK[!{a$z!vb%yO3O1!#5[&0O1!{e%i2N2s!#35$Ni2O2X!$?J$Oi2P2Xh!s2$Pi2Q2Xn!s2$Qi2R2X!#xj$Ri2S2Xc!s2$Sf4f3f2f1f0O5i2T8fx_chaini2U7fx_inshi2V6!s1%i2W5fx_hwi2X5fx_adn1!~{'15112T12U12V12W12Xi2Y5wf_ib!t8$Yi2Z5wf_h!s5%Zi2[5wf_p!s5%[i2\5wf_w!s5%\i2]6wf_ad!#8m$]i2^!s6%!$4>$^i2_7wf_wrap!s7$_i2`5wf_t!uY%`i2a8wf_inle!uw%ai2b5wf_a!sG%bi2c5wf_n!s5%ci2d!tk$w!s5$di2e!u1$!vg%ei2f5wf_ms!s5$fi2g5wf_sl!s5$gi2h7wf_look!s7$hi2i6!tK$!sV%ii2j9wf_hshift!s9$ji2k8wf_hmas!s[%ki2l!tP$!s{%li2m6!sZ$r!s6$mi2n!sE$!sy%ni2o8wf_w!sf+oi2p!vn$!sf%pi2q6wf_ws!$Fz$qi2r!v~$!sE%ri2s!sE%!t,%si2t!sE$!t,%tfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5!yZ-Ln300!y%+L112t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z!y_$u3HW'!{b$ui2v3H!wP&vi2w1X!s1$wi2x2HW!s2$xi2y4more!s4$yi2z1!u]%zo").
Qed.

  Lemma FWX_read_buf : forall s off n, fw_wf ws hs s -> FWX s -> 0 <= n -> FWX (fst (read_buf s (RB_window off) n)).
  Proof.
    intros s off n HW X Hn0. pose proof (wf_ib _ _ _ HW) as Hib. pose proof (wf_ai _ _ _ HW) as Hai. pose proof (wf_ni _ _ _ HW) as Hni.
    pose proof (wf_inlen _ _ _ HW) as Hil.
    unfold read_buf. cbv beta iota zeta. dsred.
    set (len := if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)).
    destruct (Z.eqb_spec len 0) as [L0|L0]; [exact X|].
    assert (Hlen : 0 <= len <= cs_avail_in (ds_strm s)) by (subst len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia).
    assert (Hbytes : forall b, In b (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len) -> 0 <= b < 256).
    { intros b Hb. eapply arr_slice_In; [|exact Hb]. intros i Hi. apply Hib. lia. }
    destruct X as [Xc Xi Xn Xh Xa].
    destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; constructor; dsred; cbn [cs_adler]; try assumption.
    all: try (revert Xc; unfold CHAIN, CHAINW; dsred; intros Xc; exact Xc).
    - apply adler32_upd_range. exact Hbytes.
    - pose proof (crc32_upd_range (cs_adler (ds_strm s)) _ Hbytes). lia.
  Qed.

  Lemma insert_string_fst : forall s str,
    fst (insert_string s str) =
    (let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
     set_head (set_prev (set_ins_h s h) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)))
              (arr_set (ds_head s) h (wrap16 str))).
  Proof. intros s str. reflexivity. Qed.

  Lemma FWX_insert : forall n s str,
    ds_insert s = Z.of_nat n -> fw_wf ws hs s -> FWX s -> 0 <= str -> ds_insert s = ds_strstart s - str ->
    FWX (fill_window_insert (Z.to_nat (ds_insert s)) s str).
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
      assert (E3 : s3 = fst (insert_string s str)) by (subst s3; rewrite insert_string_fst; reflexivity).
      assert (HC3 : CHAIN s3 (ds_strstart s - 1) (ds_strstart s - 1)).
      { rewrite E3.
        destruct (CHAIN_insert_string s str (ds_strstart s - 1) (ds_strstart s - 1) wk (fx_chain _ X)
                    ltac:(rewrite Vws; lia) ltac:(lia) ltac:(rewrite Vwm, Vws; reflexivity) ltac:(rewrite Vpl, Vws; reflexivity)
                    ltac:(rewrite Vhl, Vhs; reflexivity) ltac:(rewrite Vhm; lia) ltac:(rewrite Vhm, Vhs; reflexivity) ltac:(lia)) as [HC _].
        replace (Z.max (ds_strstart s - 1) str) with (ds_strstart s - 1) in HC by lia.
        replace (Z.max (ds_strstart s - 1) (ds_strstart s - 1)) with (ds_strstart s - 1) in HC by lia. exact HC. }
      assert (Hh : 0 <= update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) <= ds_hash_mask s).
      { apply update_hash_range. rewrite Vhm. lia. }
      set (s4 := set_insert s3 (ds_insert s3 - 1)).
      assert (X4 : FWX s4).
      { subst s4 s3. constructor; dsred.
        - revert HC3. unfold CHAIN, CHAINW. dsred. intros HC. exact HC.
        - rewrite Vhm in Hh. lia.
        - pose proof (fx_ins _ X). lia.
        - exact (fx_hw _ X).
        - exact (fx_ad _ X). }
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

  Lemma FWX_fw_insert : forall s, fw_wf ws hs s -> FWX s -> FWX (fw_insert s).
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
    assert (X2 : FWX s2) by (apply (FWX_same' s); [exact X | ..]; subst s2; dsred; try reflexivity; try lia; exact Hh).
    assert (HW2 : fw_wf ws hs s2) by (revert Hh; subst s2; dsred; intros Hh; destruct HW; constructor; dsred; try assumption; lia).
    replace (Z.to_nat (ds_insert s)) with (Z.to_nat (ds_insert s2)) by (subst s2; reflexivity).
    remember (Z.to_nat (ds_insert s2)) as n eqn:Hn.
    rewrite Hn. apply (FWX_insert n s2 (ds_strstart s - ds_insert s)); subst s2; dsred; try assumption; try lia.
    revert Hn. dsred. intros Hn. rewrite Hn, Z2Nat.id by lia. reflexivity.
  Qed.

  Lemma FWX_high : forall s, fw_wf ws hs s -> FWX s -> FWX (fill_window_high s).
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

  Lemma FWX_body : forall s, fw_wf ws hs s -> FWX s -> ds_lookahead s < MIN_LOOKAHEAD ->
    let '(s', brk) := fill_window_body s ws in
    FWX s' /\ (ds_lookahead s' < MIN_LOOKAHEAD -> ds_strstart s' + ds_lookahead s' <= 2 * ws - 2) /\ ds_strstart s' <= 2 * ws - MIN_LOOKAHEAD - 1
    /\ (1 <= ds_strstart s -> 1 <= ds_strstart s') /\ ds_lookahead s <= ds_lookahead s'.
  Proof.
    intros s HW X Hlook. rewrite fill_window_body_eq.
    pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
    pose proof (wf_ws _ _ _ HW) as Vws. pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins.
    unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
    assert (Hmore : fw_more s = 2 * ws - ds_lookahead s - ds_strstart s).
    { unfold fw_more. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
    destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
    - destruct (fw_slide_wf ws hs s (fw_more s) HW ltac:(lia) Hmore) as (HW1 & HC1 & HL1 & HS1).
      pose proof (FWX_slide s (fw_more s) HW X ltac:(lia)) as X1.
      set (s1 := fw_slide s ws (fw_more s)) in *.
      assert (Hm1 : wrap32 (fw_more s + ws) = 3 * ws - ds_lookahead s - ds_strstart s) by (rewrite Hmore; rewrite wrap32_id by lia; lia).
      rewrite Hm1.
      destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A0|A0].
      + split; [exact X1|]. rewrite HS1, HL1. split; [intros _; lia | lia].
      + destruct (read_buf_wf ws hs s1 (ds_strstart s1 + ds_lookahead s1) (3 * ws - ds_lookahead s - ds_strstart s) HW1 eq_refl
                    ltac:(lia) ltac:(lia)) as (HW2 & HC2 & HL2 & HS2 & _ & _ & _ & _ & _ & Hn & Hpos & _).
        pose proof (FWX_read_buf s1 (ds_strstart s1 + ds_lookahead s1) (3 * ws - ds_lookahead s - ds_strstart s) HW1 X1 ltac:(lia)) as X2.
        destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) (3 * ws - ds_lookahead s - ds_strstart s)) as [s2 n].
        cbn [fst snd] in *.
        assert (HW3 : fw_wf ws hs (set_lookahead s2 (ds_lookahead s2 + n))) by (destruct HW2; constructor; dsred; try assumption; lia).
        assert (X3 : FWX (set_lookahead s2 (ds_lookahead s2 + n))) by (apply (FWX_same s2); [exact X2 | ..]; dsred; try reflexivity; lia).
        destruct (fw_insert_wf ws hs _ HW3) as (HW4 & HC4 & HL4 & HS4 & _).
        split; [exact (FWX_fw_insert _ HW3 X3)|].
        rewrite HS4, HL4. dsred. rewrite HS2, HL2, HS1, HL1. split; [intros Hl4; lia | lia].
    - destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
      + split; [exact X|]. split; [intros _; lia | lia].
      + destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) (fw_more s) HW eq_refl ltac:(lia) ltac:(lia))
          as (HW2 & HC2 & HL2 & HS2 & _ & _ & _ & _ & _ & Hn & Hpos & _).
        pose proof (FWX_read_buf s (ds_strstart s + ds_lookahead s) (fw_more s) HW X ltac:(lia)) as X2.
        destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
        cbn [fst snd] in *.
        assert (HW3 : fw_wf ws hs (set_lookahead s2 (ds_lookahead s2 + n))) by (destruct HW2; constructor; dsred; try assumption; lia).
        assert (X3 : FWX (set_lookahead s2 (ds_lookahead s2 + n))) by (apply (FWX_same s2); [exact X2 | ..]; dsred; try reflexivity; lia).
        destruct (fw_insert_wf ws hs _ HW3) as (HW4 & HC4 & HL4 & HS4 & _).
        split; [exact (FWX_fw_insert _ HW3 X3)|].
        rewrite HS4, HL4. dsred. rewrite HS2, HL2. split; [intros Hl4; lia | lia].
  Qed.

  Lemma FWX_loop : forall n s, fw_wf ws hs s -> FWX s -> ds_lookahead s < MIN_LOOKAHEAD ->
    let s' := fill_window_loop (S n) s ws in
    FWX s' /\ (ds_lookahead s' < MIN_LOOKAHEAD -> ds_strstart s' + ds_lookahead s' <= 2 * ws - 2) /\ ds_strstart s' <= 2 * ws - MIN_LOOKAHEAD - 1
    /\ (1 <= ds_strstart s -> 1 <= ds_strstart s') /\ ds_lookahead s <= ds_lookahead s'.
  Proof.
    induction n as [|n IH]; intros s HW X Hl s'; subst s'.
    - rewrite fill_window_loop_step. pose proof (FWX_body s HW X Hl) as B.
      destruct (fill_window_body s ws) as [s1 brk]. destruct brk; [exact B|].
      destruct (_ && _); cbn [fill_window_loop]; exact B.
    - rewrite fill_window_loop_step. pose proof (FWX_body s HW X Hl) as B. pose proof (fill_window_body_wf ws hs s HW Hl) as C.
      destruct (fill_window_body s ws) as [s1 brk]. destruct B as [X1 SL1]. destruct C as (HW1 & _ & _).
      destruct brk; [exact (conj X1 SL1)|].
      destruct (Z.ltb_spec (ds_lookahead s1) MIN_LOOKAHEAD) as [Lo|Hi]; cbn [andb].
      + destruct (negb (cs_avail_in (ds_strm s1) =? 0)); [| exact (conj X1 SL1)].
        pose proof (IH s1 HW1 X1 Lo) as R. cbv zeta in R. destruct R as (R1 & R2 & R3 & R4 & R5). destruct SL1 as (_ & _ & S4 & S5).
        split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [intros H1; exact (R4 (S4 H1)) | lia].
      + exact (conj X1 SL1).
  Qed.

  Lemma fill_window_FWX : forall s, fw_wf ws hs s -> FWX s -> ds_lookahead s < MIN_LOOKAHEAD ->
    let s' := fill_window s in
    FWX s' /\ fwG s' = fwG s
    /\ (ds_lookahead s' < MIN_LOOKAHEAD -> ds_strstart s' + ds_lookahead s' <= 2 * ws - 2) /\ ds_strstart s' <= 2 * ws - MIN_LOOKAHEAD - 1
    /\ (1 <= ds_strstart s -> 1 <= ds_strstart s') /\ ds_lookahead s <= ds_lookahead s'.
  Proof.
    intros s HW X Hl s'. subst s'. pose proof (wf_ws _ _ _ HW) as Vws.
    unfold fill_window. rewrite Vws.
    destruct (FWX_loop 262 s HW X Hl) as [X1 SL1].
    destruct (fill_window_loop_wf ws hs 263 s HW Hl) as (HW1 & _ & _).
    change (fill_window_loop 263 s ws) with (fill_window_loop (S 262) s ws) in HW1 |- *.
    pose proof (fill_window_high_keep (fill_window_loop (S 262) s ws)) as (_ & L2 & S2 & _).
    split; [exact (FWX_high _ HW1 X1)|].
    split; [rewrite fwG_high, <- Vws; change (fill_window_loop (S 262) s (ds_w_size s)) with (fill_window_loop 263 s (ds_w_size s)); apply fwG_loop|].
    rewrite L2, S2. exact SL1.
  Qed.
End WF.
