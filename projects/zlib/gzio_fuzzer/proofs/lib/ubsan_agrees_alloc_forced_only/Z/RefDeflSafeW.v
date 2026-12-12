(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeW.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSafeW () := KReplay.lz_vm "#$;=I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC!tox;ds_strstart!t0y?set_block_!t4~<set!u?~!u?+match!u?~e:set_window!t/l6ZIface8arr_bli!u0z9ds!u/&K!{L?1!uMs6wrap32!|K=su!|Kz>ds!y#~!y#&>ds!|M~!|M&9ds_insert!#4P+4Init9Datatypes4bool!#4p-!sF$5Logic3and!sA:2eq00!|9zds_pending!t/y8set_prev!t,~head!#3P}!xC%!t/l9!t/&Lz?slide_hash_loop!}5<6to_na!#8Ezds!tQ%size!t1y7ds!wk~9ds_w!u4~7ds!{$~>!}8,_ou!xRz;ds_bi_vali!wK~bi_buf!#::r3arr!wA~!wA&!u/o!t34lit_buf!za}C!u@1!{s~;ds_sym_nex!#CDz!t0&en!ziz8ds_level!v@~trategy!t0y?!#Aj'length!|+~rev!t3~teB!uA+available!vR}dyn_ltree_fc!t4~yn_d!t4~!#6j$status!#E@<list!#Dc{cs_out_!#;Z{7!|Q%m!t+y<cs!z+%!#<^|<cs_tota!t1%!#Ml;ad!#59y<ds_looka!#BT|;!vd+inK!#L?;1K!#L?:!#Qzl<RefDeflSafeW7fw_keep!t+mFillWinModel8fw_slid!#4Sy=ds_high_wate!#A'}!#Va$!#>d}>set!u@w!#Y|-fil!#=Xy8WIN_INIT!t,l!#OZ+@fill!wG'highI!zgx5fw_wf!#8On!t+/6wf_wsr!#5/;2le!#]V?2!sD=8positive!sKI3!uWy5wf_sl!#7_<mul!tGy7wf_look!w~~sz!t'}ins!wW}hw!z/>!#<T=powC!#9|68eq_ind_r!z#G1!t-<8ltb_spec!#Bk;8BoolSpec!}Fn!#5`%7arr_len!#5_x!#YP$mask!t-y!#\i'!t1}=!#]t'hif!#Cty8!#fx$_!#M:y:cs_next_i!xUz8cs_inp!#\k{!#G3'!u7{7ds_wrap!v=}adl!#@Ut!}s$getK!#61x!#>A$!#s2s<!#3y%!#B_$!#5l:>pow_pos_nonneg!#o>74True!#}I=:pow!sf&K!#RG@2I4!sj&9micromega:ZM!s1';!t#%!us$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K5!sOK7!v+N1!wLB!tl76VarMap1t03!sD@2!sD@1I!sD?!x@75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#Yk<uni!t\?4ki!#Rq$!t|D4K!t|L!su77EnvRing5PExpr!yLF3Op2!yJ8!sp24!sIE!slF2!sIE3K!w'A!zI=6option!}qF!uk$3!wTF5!sJF3!uJE7!#M&=N02!z4<8B!t3&!sH6!}a-CZ!sT$Checker_sound!vd=bool01!sxA=!sx0!sR6!}9&4findK!sq@!#3N/3C!te<andb!$7%=e!sC>max!#=7winb!#<1wget_fill".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition fw_keep (a b : deflate_state) : Prop :=
  ds_pending b = ds_pending a /\ ds_pending_out b = ds_pending_out a /\ ds_bi_valid b = ds_bi_valid a /\ ds_bi_buf b = ds_bi_buf a
  /\ ds_pending_buf b = ds_pending_buf a /\ ds_lit_bufsize b = ds_lit_bufsize a /\ ds_pending_buf_size b = ds_pending_buf_size a
  /\ ds_sym_next b = ds_sym_next a /\ ds_sym_end b = ds_sym_end a /\ ds_level b = ds_level a /\ ds_strategy b = ds_strategy a
  /\ ds_match_length b = ds_match_length a /\ ds_prev_length b = ds_prev_length a /\ ds_match_available b = ds_match_available a
  /\ ds_dyn_ltree_fc b = ds_dyn_ltree_fc a /\ ds_dyn_dtree_fc b = ds_dyn_dtree_fc a /\ ds_status b = ds_status a
  /\ cs_out_rev (ds_strm b) = cs_out_rev (ds_strm a) /\ cs_avail_out (ds_strm b) = cs_avail_out (ds_strm a)
  /\ cs_total_out (ds_strm b) = cs_total_out (ds_strm a)
  /\ ds_lookahead b + cs_avail_in (ds_strm b) = ds_lookahead a + cs_avail_in (ds_strm a).

Lemma fw_keep_refl : forall a, fw_keep a a.
Proof. intros a. repeat split; reflexivity. Qed.

Lemma fw_keep_trans : forall a b c, fw_keep a b -> fw_keep b c -> fw_keep a c.
Proof.
  intros a b c HA HB. unfold fw_keep in *.
  destruct HA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20 & A21).
  destruct HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21).
  rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20, B21.
  repeat split; assumption.
Qed.

Lemma fw_slide_keep : forall s ws more, fw_keep s (fw_slide s ws more).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeW ()) [] "##V0p%1p%2p'2g0000S10g001VS11Q11g0024g002QS12g0043S13g005YS14g007<S15g008bS16f2g00:CS17!s`%;\S18f2O1g00=<S19Q!s5%f!s7$ZS1:g00?1S1;f1f0O2O1O6O2S1<Q1:Q1;g00?NS1=Q1<O1f1!sF$2S1>Q1;Q12Q1>!s<&2S1?!sU%A3S1@Q1?!s?,A!tK$BXQ1AO1O2g00D8S1BQ1Bg00DXS1Cg00E3S1D!u%%EMS1Eg00FnS1Fg00HMS1GQ1BQ10f0g00IlS1HQ13Q14Q15Q16f4Q!ue$Q18f4O1Q!u[%4O1f3!u<%f3f2!uQ,I!s;%Q1=Q1IO1f3!uL'J!uL'J!s<&2S1K!s:$@Q1K!s:,L!sK$LO1O2Q1Ln010!s#$20101S1Mg00KMS1Ng00M0S1Og00MPS1PQ1MO1S1Q!v,$O3S1R!s8$Q1Qg00PQS1S!sH&TO4O2S1UQ1NQ1OQ1T!sX$R1S1VQ1UO1Q1TQ!sK'WO1Q1Ef4O1O3Q1CQ!vc'SOS1XQ!sE%X!sE5U4S1Y!sE&Y!sE5VVS1Z!sE&Z!sE/g00X6S1[g00YJS1\!sJ&\!si5ZoS1]!sE&]!sE5\TS1^!sE&^!sE5^>S1_!sE&_!sE5_`S1`!sE&`!sE5aAS1a!sE&a!sE5b`S1b!sE&b!sE5dBS1c!sE&c!sE5ehS1d!sE&d!sE5gMS1e!sE&e!sE1[g00i6S1f!sE&f!sE5j\S1g!sE&g!t'5lBS1h!sE&h!w^2mbS1iQ11!yC$nBS1jg00ocS1k!sW$S1lO1Q1jQ1k!s_$!t$111AS1mQ!sJ%m!sJ:2dS1n!sJ&n!sJ0!sG&4GS1og014dS1p!tD$g016GS1q!s\$O2Q1oQ1pf!}[$q!sh,2O!|h$!s$Gf0g017iS1r!tD%Q1Ef3O!s,'!t~-Q1X!s?%!s,$O3S1s!sB-Y!sB%Y!sB't!sB-Z!sB%Z!sB'u!wg+Q1\!sB%\!sB'v!s^-]!sB%]!sB'w!sB-^!sB%^!sB'x!sB-_!sB%_!sB'y!sB-`!sB%`!sB'z!sB-a!sB%a!sB'{!sB-b!sB%b!sB'|!sB-c!sB%c!sB'}!sB-d!sB%d!sB'~!sB-e!sB%e!sB&20!v6-f!sB%f!sB'1!sB-g!sB%g!sB'2!sz-h!sB%h!sB'!x-+!{0%!zn&3O1O1S24Q24O3S25!sg-m!sF-6Q26O3S27!sF-n!sF-8Q28O3S29!sC'!zK$!tO$q!sM+O2S2:Q2:O3S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2g018DS2N!tX$!z|%2Q1rQ1sQ2MQ!s>&X!s>-tQ2L!s>'Y!s>-uQ2K!s>'Z!s>-vQ2J!s>$!zv'!s>&wQ2I!sV']!s>-xQ2H!s>'^!s>-yQ2G!s>'_!s>-zQ2F!s>'`!s>-{Q2E!s>'a!s>-|Q2D!s>'b!s>-}Q2C!s>'c!s>-~Q2B!s>'d!s>,20Q2A!s>'e!s>-1Q2@!uf'f!s>-2Q2?!s>'g!s>-3Q2>!sn'h!s>-5Q2=!s>$!zB&24!s?&7Q2<!sW&26!s:&9Q2;!s:'8O2!s1':O2O4!s$IS2O!zn-EQ1FQ1GQ!#@p13!#@p+!zn$9!s0&f2!#@p%2!#B{%6O2S2P!#@p+2PO1!#A3%2S2Q!#@p%2Q!s<&2S2R!#@p%2R!s:,S!sK$S!s[%T!#?n&PQ2TO1S2UO1Q1R!s3$Q2UQ1S!s>&VO4O2S2W!sV&2VO1Q1VQ2WO1Q2VQ!sF'XO!#7U8Q!s@%X!s@4Y!s@&Y!s@4Z!s@&Z!s@1[Q1\!s@&\!sZ4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@4d!s@&d!s@4e!s@&e!uz4f!s@&f!s@4g!s@&g!st4h!s@&h!s@1!#75-!sH$S2Y!|%%!sc/mQ!s<%6!s<0n!s<&8O!#>h%!#6w$!t7&q!sD$O2Q2:!#>DLeQ!|C82S!zi-SO1S2ZO!zi%SO1Q2Z!zi$!s>$[!zI%\!zi'[O!zi%\O1Q2[Q!sF']O!zi;!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi@]O1S2^!zi8^!zi8^!zi8!t7$q!sD$!ziSi201bn0112001!#P3$pB2120g018^f2g01:<f2f1f0O3!sV$14morepB0121i222ws!s2$2i231!s1%3o").
Qed.

Lemma read_buf_keep : forall s off more,
  let r := read_buf s (RB_window off) more in fw_keep s (set_lookahead (fst r) (ds_lookahead (fst r) + snd r)).
Proof.
  intros s off more r. subst r. unfold read_buf. cbv zeta.
  destruct (_ =? 0); cbv iota beta; unfold fw_keep; dsred; [repeat split; reflexivity || lia|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_insert_keep : forall n s str, fw_keep s (fill_window_insert n s str).
Proof.
  induction n as [|n IH]; intros s str; [apply fw_keep_refl|].
  cbn [fill_window_insert]. destruct (negb (ds_insert s =? 0)); [| apply fw_keep_refl]. cbv zeta.
  match goal with |- fw_keep s (if ?c then ?a else ?b) =>
    assert (K : fw_keep s a) by (unfold fw_keep; dsred; repeat split; reflexivity);
    destruct c; [exact K | exact (fw_keep_trans _ _ _ K (IH _ _))] end.
Qed.

Lemma fw_insert_keep : forall s, fw_keep s (fw_insert s).
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [| apply fw_keep_refl]. cbv zeta.
  eapply fw_keep_trans; [| apply fill_window_insert_keep]. unfold fw_keep. dsred. repeat split; reflexivity.
Qed.

Lemma fill_window_body_keep : forall s ws, fw_keep s (fst (fill_window_body s ws)).
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- fw_keep s (fst (let '(s1, more1) := ?p in _)) => destruct p as [s1 more1] eqn:Ep end.
  assert (K1 : fw_keep s s1).
  { destruct (_ <=? _); injection Ep as <- <-; [apply fw_slide_keep | apply fw_keep_refl]. }
  destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst]; [exact K1|].
  pose proof (read_buf_keep s1 (ds_strstart s1 + ds_lookahead s1) more1) as K2. cbv zeta in K2.
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [fst snd] in *.
  exact (fw_keep_trans _ _ _ K1 (fw_keep_trans _ _ _ K2 (fw_insert_keep _))).
Qed.

Lemma fill_window_loop_keep : forall n s ws, fw_keep s (fill_window_loop n s ws).
Proof.
  induction n as [|n IH]; intros s ws; [apply fw_keep_refl|].
  rewrite fill_window_loop_step. pose proof (fill_window_body_keep s ws) as K.
  destruct (fill_window_body s ws) as [s' brk]. cbn [fst] in K.
  destruct brk; [exact K|]. destruct (_ && _); [exact (fw_keep_trans _ _ _ K (IH _ _)) | exact K].
Qed.

Lemma fill_window_high_keep : forall s, fw_keep s (fill_window_high s)
  /\ ds_lookahead (fill_window_high s) = ds_lookahead s /\ ds_strstart (fill_window_high s) = ds_strstart s
  /\ cs_avail_in (ds_strm (fill_window_high s)) = cs_avail_in (ds_strm s) /\ ds_block_start (fill_window_high s) = ds_block_start s.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeW ()) [] "#$Dqp%1p%2p%3p%4p'2g0000S10g0024S11g01;[S12f0O1g01=?S13f0O1O2g00D8S14Q14g00DXS15Q15g00E3S16g001VS17g00EMS18Q14Q10f0!s-%Q11Q12f2!sz$4GS19g002QS1:!s:'dS1;f2O1O2S1<O2g01>dS1=g008bS1>f2g01@IS1?Q!t2$;\S1@f2O1Q1<g00=ZS1A!t9$7Q!u:$AbS1Bg00?1S1CQ13!sQ&O2S1DO2Q1BQ1Dn010!s#$2!uz%EO1g00=<S1FO5O2Q19Q1<Q1EO2O2S1G!u@3!sF'BO2S1HO2S1IQ1=Q1>f2Q!tu$Q!tp'!sU&!to,Q!tb-2!ul'J!s<$H!s8-KO2Q1JQ1K!tx3LO1Q!ts%S1M!tV$2Q1MO1Q1LO2O2f2!sW-100!s401!sD3S1NO1Q18!tD$3Q15Q16!w'%SOS1OQ!sE%O!sE5U4S1P!sE&P!sE5VVS1Q!sE&Q!sE/g00X6S1Rg00YJS1S!sJ&S!si5ZoS1T!sE&T!sE5\TS1U!sE&U!sE5^>S1V!sE&V!sE5_`S1W!sE&W!sE5aAS1X!sE&X!sE5b`S1Y!sE&Y!sE5dBS1Z!sE&Z!sE5ehS1[!sE&[!sE5gMS1\!sE&\!sE1Rg00i6S1]!sE&]!sE5j\S1^!sE&^!t'5lBS1_!sE&_!w^2mbS1`Q17!{p$nBS1ag00ocS1b!sW$S1cO1Q1aQ1b!s_$1S1d!t'011AS1eQ!sM%e!sM-f!sM12dS1g!sM&g!sM-hO3!sJ%!{;$;!tC&ig016GS1j!sX$S1k!}S&;f!|P$j!sg-lO2S1mO3O2!s$I!tc+Q1i!sw&!tx-Q1:!vG&:!s@4kQ1l!t|'g00A3S1n!sS&n!sS%!t2'f!#3;&1O!#3;$:!s0%;f1!~F%oO2S1p!~|$4!t0$!t3+!#6E,=Q1>f3!#3`+3!ss+!s0$;f3!ss%q!#3o0B!#3r%!sK$qO2S1r!#5V%r!#3\2sO!#3\&!t#$qQ1s!vA%!#5N,!tD'q!#5N%tO2!ti:!sR&!#5K3!sC,O2S1u!s<$t!s8-vO2Q1uQ1v!tm3w!tm+S1x!#5K&xO1Q1wO2O2S1yf3!#5N>S1zO1Q18!t7$!x8/OQ!s@%O!s@4P!s@&P!s@4Q!s@&Q!s@1RQ1S!s@&S!sZ4T!s@&T!s@4U!s@&U!s@4V!s@&V!s@4W!s@&W!s@4X!s@&X!s@4Y!s@&Y!s@4Z!s@&Z!s@4[!s@&[!s@4\!s@&\!uz4]!s@&]!s@4^!s@&^!st4_!s@&_!s@1!#4<$!#3z$!sH$S1{!s6'!sP$1S1|!so0eQ!sH%e!sH-}!sH0g!sH&g!sH-~O!#4$1zO1S20Q1j!sS$S21!#3{'!{$$j!sb,22O2S23!#3{V20!}p'!tn/:!v%&:!s@321Q22!tw,n!sN&n!sN%!t,'f0g017iS24!sz-8!#6&$!#=|%S2!#3l-O!sB%!#=y%S26!sB-P!sB%!#=v%S27!sB-Q!sB%!#=s%S28!xW-S!sB%!#=k%S29!s^-T!sB%!#=h%S2:!sB-U!sB%!#=e%S2;!sB-V!sB%!#=b%S2<!sB-W!sB%!#=_%S2=!sB-X!sB%!#=\%S2>!sB-Y!sB%!#=Y%S2?!sB-Z!sB%!#=V%S2@!sB-[!sB%!#=S%S2A!sB-\!sB%!#=P%S2B!v6-]!sB%!#=M%S2C!sB-^!sB%!#=J%S2D!sz-_!sB%!#=G%S2E!sB'!|/'dQ1dO3S2F!s[-fQ1fO3S2G!s:-hQ1hO3S2H!s7'mQ1mO3S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\!#<[/!#=Q%!#<_%S2]!sB-:!sB%!#<a%S2^!sB-lQ1lO3S2_!s7'n!sS%!#<a%S2`O2S2aO2S2bO2Q24Q25Q2\g018DS2c!sY$!{j%!sC%6Q2[Q!s>&O!s>-7Q2Z!s>'P!s>-8Q2Y!s>'Q!s>-9Q2X!s>$!{a'!s>&:Q2W!sV'T!s>-;Q2V!s>'U!s>-<Q2U!s>'V!s>-=Q2T!s>'W!s>->Q2S!s>'X!s>-?Q2R!s>'Y!s>-@Q2Q!s>'Z!s>-AQ2P!s>'[!s>-BQ2O!s>'\!s>-CQ2N!uf']!s>-DQ2M!s>'^!s>-EQ2L!sn'_!s>-FQ2K!s>$!{,+!s?&GQ2J!sW'f!s:&HQ2I!s:'hO2!s1'mO2O4!s$I!sm$]Q2b!sb';!tZ-^Q2a!s>':!s>-_Q2`!s>'l!tE,!z1%!tI+!zc$!zf+8Q1GO!#Ml5Q1O!s@&!#Mg2Q1P!s@&!#Mb2Q1Q!s@&!#M]/!#?T&!s@$!#MS2Q1T!s@&!#MN2Q1U!s@&!#MI2Q1V!s@&!#MD2Q1W!s@&!#M?2Q1X!s@&!#M:2Q1Y!s@&!#M52Q1Z!s@&!#M02Q1[!s@&!#M'2Q1\!s@&!#L~2Q1]!s@&!#Ly2Q1^!s@&!#Lt2Q1_!s@&!#Lo/!#?T2GO1S2dO!zT$!sc/eQ!s<%!#LC-Q1g!s<&!#L23!sm$eQ1j!sG$S2fO2Q!#KjX2e!#Kj9!uB$!#Kj32f!#Kj,Q1n!sN&!#Ke1eQ1I!#KBF4!#IW+4O1Q12!s,%!#IW3!sC,O2S2g!s<$9!#Kq%!sB$;!sB%Q1BO2!sP-!~0$gQ2h!#Io12iO!#Io'2j!#Io%2jO1Q2iO2O2f4!#Wv12kO!}0$4!vF2OQ!s@%O!s@4P!s@&P!s@4Q!s@&Q!s@1!}0$!s@%S!sZ4T!s@&T!s@4U!s@&U!s@4V!s@&V!s@4W!s@&W!s@4X!s@&X!s@4Y!s@&Y!s@4Z!s@&Z!s@4[!s@&[!s@4\!s@&\!uz4]!s@&]!s@4^!s@&^!st4_!s@&_!s@1!}002kO1S2l!s6'!sP$!sl1eQ!sE%e!sE9g!sE&g!sE0!sB%!}K$!t0%m!}K$lO1S2n!#IU'!zb$j!s_+S2oO2!}cXm!{Q'!th/:!uu&:!s@32nQ2o!tt,n!sN&n!sN%!t,'f0Q!#IM13O!#R3+S2p!sB-O!sB%!#R5%S2q!sB-P!sB%!#R7%S2r!sB-Q!sB%!#R9%S2s!xF-S!sB%!#R;%S2t!s^-T!sB%!#R=%S2u!sB-U!sB%!#R?%S2v!sB-V!sB%!#RA%S2w!sB-W!sB%!#RC%S2x!sB-X!sB%!#RE%S2y!sB-Y!sB%!#RG%S2z!sB-Z!sB%!#RI%S2{!sB-[!sB%!#RK%S2|!sB-\!sB%!#RM%S2}!v6-]!sB%!#RO%S2~!sB-^!sB%!#RQ%S30!sz-_!sB%!#RS%S31!sB'!{v'|Q1|O3S3!#Gc-}Q1}O3S3!yn/~Q1~O3S34!s7&23Q23O3S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3I!tW-!#R~%!#R4%S3J!sB-!#]B%!#R6%S3K!sB,22Q22O3S3L!sS'n!sS%!#R;%S3MO2S3NO2S3OO2S3PQ24Q2pQ3H!#Bo&!{k%!#C:$qQ3G!s>'O!s>-rQ3F!s>'P!s>-sQ3E!s>'Q!s>-tQ3D!#FN&S!s>-uQ3C!sV'T!s>-vQ3B!s>'U!s>-wQ3A!s>'V!s>-xQ3@!s>'W!s>-yQ3?!s>'X!s>-zQ3>!s>'Y!s>-{Q3=!s>'Z!s>-|Q3<!s>'[!s>-}Q3;!s>'\!s>-~Q3:!uf']!s>,30Q39!s>'^!s>-1Q38!sn'_!s>-2Q37!s>$!{-+!s?&3Q36!sW'}!s:&4Q35!s:'~O!#H/&23!#INP3JQ3!#Kr';!tZ-KQ3N!s>':!s>-LQ3M!t:'2O!#IN,!sI$!t%'S3Q!zd$!{'+8Q1yO!#b#:!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#7!s@$!#b#?yO1S3RO!zW$!sc/eQ!s<%!#ag2!s<%!#a[3!sm$SQ1j!sG$S3TO2Q!#a@X3S!#a@9!uB$!#a@33T!#a@2!sN$!#a@1eQ!z{%3IQ3PO2ei201bn0112001!#j4$pB2120!s:7!t;$!tX+!#J+%Q1p!#J,%1!#J,+1O1Q1o!#n68!sB%O2S3U!#n6$3U!#IV13VO!#n6/oQ3VO!#n62!#pI&o!#n6$3W!#n6'!tV3!sR&!#K]3!sC,O2S3XQ1CQ3W!s8-YO2Q3XQ3Y!tm3Z!tm+S3[!#KE%3[O1Q3ZO2O2f1!#n3?3\O1Q18f!#Ex2OQ!s@%O!s@4P!s@&P!s@4Q!s@&Q!s@1RQ1S!s@&S!sZ4T!s@&T!s@4U!s@&U!s@4V!s@&V!s@4W!s@&W!s@4X!s@&X!s@4Y!s@&Y!s@4Z!s@&Z!s@4[!s@&[!s@4\!s@&\!uz4]!s@&]!s@4^!s@&^!st4_!s@&_!s@1!#32/3\O1S3]!s6'!sP$1S3^!so0eQ!sH%e!sH-_!sH0g!sH&g!sH-`O!#3V0!t9%aQ1j!sS$S3b!#K\'!z}$j!sb-cO2S3d!#3qWa!#yr&!tn/:!v%&:!s@33bQ3c!tw,n!sN&n!sN%!t,'eQ!#K^1!u#$!{^&S3e!sB-!{Y$!{`+S3f!sB-!{[$!{b+S3g!sB-!{]$!{d+S3h!xQ-!{_$!{f+S3i!s^-!{a$!{h+S3j!sB-!{c$!{j+S3k!sB-!{e$!{l+S3l!sB-!{g$!{n+S3m!sB-!{i$!{p+S3n!sB-!{k$!{r+S3o!sB-!{m$!{t+S3!#O2-!{o$!{v+S3!#O2-!{q$!{x+S3r!v6-!{s$!{z+S3!#O2-!{u$!{|+S3!#O2-!{w$!{~+S3!#O2'!|%&3^Q3^O3S3!#O/,3_Q3_O3S3!#O#,3`Q3`O3S3x!s7'dQ3dO3S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=!#n,1!uE$!{\&S4!#r`-!$&l%!{^&S4!#r`,3c!{a$S4@!sS'!{\$!{c+S4AO2S4BO2S4C!#E+%eQ4!#HX'!{e%!s>%fQ4!#HX'O!s>-gQ4!#HX'P!s>-hQ4:!s>'Q!s>-iQ4!#HX'S!s>-jQ4!#HX'T!s>-kQ47!s>'U!s>-lQ4!#HW'V!s>-mQ4!#H['W!s>-nQ44!s>'X!s>-oQ43!s>'Y!s>-pQ4!#Gy'Z!s>-qQ41!s>'[!s>-rQ40!s>'\!s>-sQ3~!uf']!s>-tQ3}!s>'^!s>-uQ3|!sn'_!s>-vQ3{!s>$!{$+!s?&wQ3z!sW&3_!s:&xQ3y!s:'`O!u>'3d!#KXP4>Q4!#P4';!tZ,4?Q4!#P4':!s>-@Q4!#P4&3cO!#KX,!sI$!t%'!#C39g018^f0g01CAS4D!$BS$!{j/Q!s;&!{o$0O!#8M2!sD,:!sD4jQ1b!sG+O!#:$&0!#_?0n!si-n!si%!#8l'i211spB0121o").
Qed.

Lemma fill_window_keep : forall s, fw_keep s (fill_window s).
Proof.
  intros s. unfold fill_window. eapply fw_keep_trans; [apply fill_window_loop_keep | apply (proj1 (fill_window_high_keep _))].
Qed.

Lemma fill_window_body_break : forall s ws,
  snd (fill_window_body s ws) = true -> ds_lookahead (fst (fill_window_body s ws)) = ds_lookahead s.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- snd (let '(s1, more1) := ?p in _) = true -> _ => destruct p as [s1 more1] eqn:Ep end.
  assert (L1 : ds_lookahead s1 = ds_lookahead s).
  { destruct (_ <=? _); injection Ep as <- <-; [| reflexivity]. unfold fw_slide, slide_hash. destruct (_ <? _); dsred; reflexivity. }
  destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst snd]; [intros _; exact L1|].
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [snd]. intros H; discriminate H.
Qed.

Lemma fill_window_body_break_avail : forall s ws,
  snd (fill_window_body s ws) = true -> cs_avail_in (ds_strm (fst (fill_window_body s ws))) = 0.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- snd (let '(s1, more1) := ?p in _) = true -> _ => destruct p as [s1 more1] eqn:Ep end.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A|A]; cbn [fst snd]; [intros _; exact A|].
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [snd]. intros H; discriminate H.
Qed.

Section WF.
  Variables ws hs : Z.

  Lemma fill_window_loop_wf : forall n s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
    fw_wf ws hs (fill_window_loop n s ws) /\ fw_const s (fill_window_loop n s ws)
    /\ ds_lookahead s <= ds_lookahead (fill_window_loop n s ws) <= 2 * ws.
  Proof.
    induction n as [|n IH]; intros s HW Hl.
    { cbn [fill_window_loop]. split; [exact HW|]. split; [repeat split; reflexivity|].
      pose proof (wf_sl _ _ _ HW). pose proof (wf_look _ _ _ HW). pose proof (wf_ins _ _ _ HW). lia. }
    rewrite fill_window_loop_step. pose proof (fill_window_body_wf ws hs s HW Hl) as B.
    pose proof (fill_window_body_break s ws) as Bk.
    destruct (fill_window_body s ws) as [s' brk]. destruct B as (HW' & HC' & HL'). cbn [fst snd] in Bk.
    pose proof (wf_sl _ _ _ HW') as Vsl'. pose proof (wf_look _ _ _ HW') as Vl'. pose proof (wf_ins _ _ _ HW') as Vins'.
    pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vl. pose proof (wf_ins _ _ _ HW) as Vins.
    destruct brk.
    { split; [exact HW'|]. split; [exact HC'|]. rewrite (Bk eq_refl). lia. }
    destruct (HL' eq_refl) as [Hlt Hle].
    destruct (Z.ltb_spec (ds_lookahead s') MIN_LOOKAHEAD) as [Hlo|Hhi]; cbn [andb].
    - destruct (negb (cs_avail_in (ds_strm s') =? 0)).
      + destruct (IH s' HW' Hlo) as (HW2 & HC2 & HL2). split; [exact HW2|].
        split; [| lia]. revert HC' HC2. unfold fw_const. intuition congruence.
      + split; [exact HW'|]. split; [exact HC' | lia].
    - split; [exact HW'|]. split; [exact HC' | lia].
  Qed.

  Lemma fill_window_high_wf' : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefDeflSafeW ()) [] "#%vGp%1p%2p%3p%4p%5p%6p'2g0000S10g01DeS11p,2wsp,2hsf0O3g01FC!s9-1f0O4g00DXS12g01G`S13g01H<S14g01HZS15Q!s%:g01I?S16O1O1S17O1S18!s2%9O1S1:!s2%;O1S1<O1S1=!tG$O2S1>Q13!s3$Q14!t%7<O1!s$,S1?O1S1@O2O2S1Ag01Id!u9-2f1O4Q!u+$4GS1Bg002QS1Cf2O1g014dS1Df2O1O2g01K@S1E!tC'!u/&F!te+G!sJ%]!t+-3f2!t+&0=<S1HQ1Df3!ss&M;!sO-4f3!vh$E3S1Ig001VS1Jg01=?S1Kf4O1Q1G!wF$NX!s\-5f4O4Q12Q13Q1Hg00BXS1Lf5O1O!s:%!s2$Q1C!s9%!tE$P5!sg-6f5!sg01;[S1Mf6!tq&QQS1NQ!s7%g01QmS1OQ1F!ux$:O1S1PO2S1Q!t$&RJS1RQ1JQ1G!s+$!yS-g00D8S1SQ10g0024S1TQ1Mf8O1f0O2Q!s?$Q!s:+Q1BQ1C!s0%Df8O1O2S1U!t2$>dS1Vg008bS1Wf8g01@IS1XQ1Jg00;\S1Y!s]%Ug00=ZS1Z!t&$J!t&$4!z3%RhS1[!u6$!x/%\g00?1S1]f0Q1UO2S1^O2Q1\Q1^n010!s#$2!{}%_O1Q1HO5O2!tq$UQ1_O2!u6:UQ1\O2S1`O2Q1VQ1Wf8Q!tw$Q!tr'!sR&!tq/!tR$M!ui'aQ1]Q1`!s8-bO2Q1aQ1b!th3c!th+S1d!tN$MQ1dO1Q1cO2O2f8!sW-100!s401!sD3O3i201zpB0120f6!x80f7!zE$SMS1e!u9+!{`%SoS1fQ!yG%!s='!yo$G!u8+!vB/GO2O3!s7&9!sU+SQ!sj+:!sj4:!sj%!t]-!wA%f1!wI0<!yY+!s0$Df<!v\%gO2S1h!wT&<!wT,!sL$g!wP1\!wB$GQ!s[%i!y$&i!w>3j!y$1gQ1j!y$4!t]'g!y$&k!y$+!tR3!sR&!y$0!uq&!u9&l!s8$k!s8-mO2Q1lQ1m!ti3n!y%-o!y%'oO1Q1n!y%$<!y%?S1p!sG3O3f1!w`&;!w`+e!u'+gO2!x%,!s8,3!un$!t|&Q1h!xa+=!wk+!s0$Df=!#4Q$!xq0>!sK+!s0$Df>!uk%q!t%&q!sK&!y+<!w,$@!w,,@!sw+!s0$Df@!sw%r!xl:rO2S1s!xl&s!w%3t!xl1rQ1t!xl4!t@'r!xl&uO2S1v!th:!sU&!xo7!tw&w!s8$u!s8-xO2Q1wQ1x!tl3y!xo-z!xo'zO1Q1y!xo$@!xo?!x\-?!vR+!s0$Df?!tG%{!w<2f@!wK2!uY$A!uY,A!so+!s0$DfA!so%|!wC:|O2S1}!wC&}!uU3~!wC1|Q1~O2O2O3f?Q1I!#8`$PQS20f\O!te%O3Q1A!sB'1TSS21!th&^!yY%GO3!sE%Q1Kf_O1!s8/!sR$g00R1S22f`O1O2!s{+!sx&UkS23faO1Q1]!#@-+6!u[$24!sO,0MPS25fb!te$h!sh$!{5%!sT%!s;%2!#@s$h!#@s'?O1O1S26O2O2S27!te2O3S28fd!te&h!te/WKS29fe!te'h!te0:!tL,Hg01XnS2;ff!v,%NQ!s2%!sV$9O1S2<!{E%!sV&Q1LfgO!#?R+gO1Q1C!s9%O!sJ+Dfh!sJ+!xk$i!xk%i!w:'2!#@P-?NS2=fj!tO+!s2$Q!#?]$2<O2S2>!tR0g01ZRS2?fk!sY+!s2$Q!sN2Q1Mfl!sI'!s2%Q!#@H$!sn+\1S2@g00ocS2AfmO1!sU%!sG,6GS2BQ2Afn!wQ%C!t?&C!t;+!uY$2@Q2AfoO1O1Q!sV%o!sr&!ws&1]RS2D!s?-!t51_1S2EQ2Afp!t5%F!t5&F!u#+!sR,`SS2Gfq!w#'!s2%Q1F!sN%!y8%Gfr!x2&6O1!x]1b1S2HQ2Afs!t9%I!t9&I!t9&pB1000!so,s!t'%!sj,Q!se%t!se%J!se&J!se2J!sV+f0O2S2KQ1Nf0!#>A$2S2L!ta/cPS2M!}M&vO1f1O3S2N!t#&N!u=$;O1S2O!t/,i211ipB11!~-&2Q!t0&!#Hi%O2S2P!u%-!t,$22fw!t,'Q!t,&QQ!|m%!s}%!sx:h!sx&R!sx48fx!sx'S!sx&S!sxD!y'%Q!x~%x!x~'!zx/!t+&!sG$yO1!t1'T!t1&TQ!v&/!t1%g01dhS2U!#743x!#74+x!#74'!s0$D!tK$2S2V!#7482VO2S2WO2S2XQ1\Q2W!#7712YO1S2ZQ1HO5S2[O2!{r$VQ2Y!vN%\fK!y_'0Q2!#7:+efvQ1AeQ!#JZ$!#79'!t\$!s2$IQ1J!yD%3!#Ei$S2]fI!vV'[O2g01fFS2^!uO-2VQ!tY&O6!#6$-Q1Y!tJ$O!#8<$efs!#8?'!s>$!s<&G!sZ022!sZ&!u$+F!sF'3!s\%24O3efE!s<'5!uV'h!sT$DQ27eS2_fC!s}18!s},!sO%B!sF'9!s}&:O3efA!xy-;!s?$S2`!xk&`Q!#7:$efr!#5A,L!sL&a!~t&aQ1C!s9&b!sT%t!sQ'D!s>&cO2efu!#4p&bQ2c!vA%2ef=!tN-=!sU&d!tN&d!#5Q%ef<!sL-?!sL&e!sL&e!sL'Q1e!yR%O!#D['!s4'3Q2WQ1\O2Q2X!#DS%!#>G'!zd$y!zd%y!zd%fO2S2gO2S2h!#D`,!sX1z!sX%z!sX%iO2S2j!t9&j!t9%!vQ,B!sZ&|!sZ%|!sZ%k!{o%f1!{n-kO2!{`1O2S2l!u`&l!#5P%!#As%!t^1{!t&%{!~A%S2m!zy$gcS2n!#:}+o!s_$HQ1FO2S2p!vq'<!t/%1H!vi$!~J+!}/$q!u;'!sY$rg01hKS2sg01hgS2t!t&%f1!|M$000i222Ha!|Y$2S2uQ2rQ2s!t6'!t'/!sF$vQ!tl%1PO2S2wQ!ta+1P!ta+1Q!ta3x!s|&!tL%1P!tL,!tF'y!tF0!sh0!sF$z!wc-Mp+01!#D[$2{!tB$!s8'!s_$S2|!x85p+01B!w7$!s0&O2S2}!#HS$2~!wu&~!wu'y!t90C!sT$30!t9,D!t9'31!{N-EQ2Ap+01EO1O1S32O2S33Q1NQ32!sT&4!tg9F!tg+F!t9%5!tg%36!tg%36!tg'C!t:3G!#8q$S37!u8$!s='H!tQ%8!tF&9!tt-B!sI&I!sI%:O2S3;!t4$:!x^$S3<!tt9J!tt+J!tA%=!tt&>!tt&>!tt'I!t:3K!tt'?!tt$!s='L!tQ%@!tF&A!xR3M!s[%B!w?,M!w?+C!ts9N!ts+N!sc%D!ts&E!ts&E!ts'O!t90O!sT%F!t9,P!t9+G!#4z-p+01Q!sS%H!uC$!s8'!u;&I!tf9R!tf+R!sc%J!tf&K!tf&K!tf'T!t90S!sT%L!t9,T!t9+M!#70-p+01U!sS%N!sS$!s8'!sS&O!tf9V!tf+V!sc%P!tf&!#A;%3Q!tf'Y!t90W!sT%R!t9,X!t9+S!tf-;p+01Y!sS%T!sS$!s8'!#57$3U!tf9Z!tf+Z!sc%V!tf&W!tf&W!tf'a!t90[!sT%X!t9,\!t9+Yp-0p-!#EW$!s%,g01iKS3Zg01ikS3[g01jWS3\g01kCS3]!sI%klS3^!s1%lUS3_Q!s%-g01m4S3`!{4%aO1S3bO1S3cO1S3dO2S3eQ!sn'mS!s-%n<!tL$FO2Q!s~$Q3aO2O3!s3'`O2S3fO3S3gO3g01neS3hO2Q3ZQ3[Q3\!sv%!sT'cO2S3i!s:1bO2Q3fO3O3S3jQ3hO2g01oQS3kQ3[O1O3O3g00mbS3l!s7$g0201S3m!sc$m!ts$20OS3nQ1Jf3O2S3of2!s@,mS3pQ1JO1f5!s;%Q!sP%5O2S3qf5Q!sE&O4O4O4f1Q!t$-!sW04O2S3r!sW/!s2;O4g021KS3s!s7$g021iS3tg022MS3u!s;'38S3vg023WS3wQ3wg0247S3xg024WS3yQ!sQ&Q3vQ!sG$Q!sB$5;S3z!uS%5fS3{!we$!z0$|g026IS3}g0270S3~!sL%7SS4!yb$!sR&FO2S41g0286S4!#F%$7O2S4!w/$28YS44Q1JQ!sA&6O2S45!s4'!#mV%2S46O3S47O3!uc$9<S48O7g029\S49Q3wO1Q3t!u87Q!uO9Q!uJ$!t5'[Q1!#g`$4:Q3}Q47O4Q48O7Q!t&_!uu&HO2S4;g02:>S4<Q4:!t&Ig02:eS4=!sB:;IS4>!sB7f7O6!ujB3Q4<!tl'@O2S4?!ta&!ugE!t^9Q!tY:8O6S4@!wHH5!wK$[!#s8,4A!#Ud%4<Q41!tp&S4B!ts-!t\:!t>A;!sw$!z1%7Q3|O3S4C!wZ'!saACQ!{R$;!}\$!{9$<P!#p0$3S4D!vc+O8!s$'g02<n!sx,xO2S4Eg02=Pf0f2g018DQ1Sg02>BS4FO!#W1$!s6$bf0f2O2Q4FO3dg02?N!yc%f1O3O4S4Gi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x!#PD$8i294__x4!s4$9i2:4__x5!s4$:i2;4__p!sl%;i2<4__p!sl%<!#9:7Q!#IT+EQ1F!uI$1Bf0f!#Tl'Nf4Q1Bf1f2O2S4H!#K>$1Hf5O2S4IQ12f8Q13f5!zi$O2Q12f:Q13f8!#Z\'!#;l/f5f6O2!#4O$4!#Y^%4!#Y^0!s+>126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0!#<I&Gp+01^!#3A$KQ1>!s8,!#Ac%^!#Tn%!#=J%!s?$C!s0&fQp+01NfJp+01\f[O<i2=7__arith!w}$=i2>3H1!wD%>i2?3H1!w_%?f1f0O2n20!#Mz$1012!#N'%i2@3H1!x<%@i2A3H1!wi%A!sZ?B3H1!xF%Bi2C3H1!#KH$C!sZ?D2H9!sL$Di2E2H8!s2$E!sX?F2H7!sL$Fi2G2H6!s2$G!sX?H2H!uu%Hi2I2H!ut%I!sX?J2H!us%Ji2K2H!ur%K!sX?L6__sat3!w:$Li2M!s6%4!s6$Mi2N!s6%5!s6$Ni2O!s6%6!s6$Oi2P2H!vY%Pf0O1Q13Q2m!#TR%oQ2qQ2uQ2vQ2wQ2xQ2yQ!#Nr$2{Q!#NN12}!#SB&}O!{t$L!z~&L!#N=+30Q!#Mq$33Q!#ML135!se&35!se%M!se&M!#M;+37Q!#Lb$3;Q!#L=13=!se'=!se%!#b'%4N!#L++3?Q!#KS$3BQ!#K/13D!se'D!se%O!se&O!#Jv+3FQ!#JR$3HQ!#J-13J!se'J!se%!#S<%4P!#Iu+3LQ!#IQ$3NQ!#I,13P!se'P!se%!#Ht%4!#Ht,3RQ!#HP$3TQ!#H+13V!se'V!se%R!se&R!#Gs+3XQ3Y!#5823ZQ3[g02?mQ3f!#EU,fQ3iO3Q3hO2!#Es/g!s9$Q!#EB,S4SQ!#E@%!#D30!#Dt%2!s624!s6'rf4!#Dz4oO4Q!#D5%!#=YQ!#@YF=O2S4TQ4<!#An,!#B}%U!#<0HU!sc$!#?Vz6O6Q!#>_s~!s/$!xe$41Q4UO3Q47!x$%V!ukIVQ3}Q!#>^1Q4EQ4G!#=S$!#=G$!#=>$pB012!#5m$!#6#$!#6S$!#6e$;!#<O3!{&%=!#<F$3f2!#;l,5Q13f4!#;l92f3O2S4W!#=0+4O2Q4W!{d%X!{d&X!#;~8!#;l<;f0Q4K!#;K+!#;A;!#;8&7!#;,$!uT$>!s+$!#:w=!sF$@!s+$A!sLBB!s+$C!sLBD!s+$E!sLBF!s+$G!sLBH!s+$I!sLBJ!s+$!#:'=!#9y$!#9o$!#9e$!#9[$!s^$Pf0O1i2Q1bn200212Q!sd%211000!s'$i2R2b!sl%R!s+$Q!xi-M!#h>$4Y!xN&Y!xN&ef:!#@_&@Q2A!sL&ZO1S4[O2ef!#^d0!s?%\!sj&\!#iP'8!sI$BQ4[Q!sD$!#qg'4ZO1!sI%7!so-E!so&]!so&]!t[+6!sL-G!t[&^!{G$Q4^!{7&ef5!#ls%4^!#wZ5!#vn$!#r'%y!#r'+yO1Q2f!#qp+2hQ1\Q2g!#qZ14!$9x02fQ4_O2O2O1S4`O1S4a!u'&a!u'&S4b!|,%ef4!tf-FO3Q!s@+!t>$L!#qv%!tM$g02@YS4cQ4cg02A7S4dQ2if1O2Q1Tf1!tI$ig02ATS4e!x0$!#sx0!#km$\Q2j!u63fO1S4g!u%$2O2g02B1S4h!u{&z!#uq$O2S4i!vJ$M!s?1S4!sv2!#3q%!#w0'!#vF%0120S4kQ4i!td$!#]t,!#l|$0!t'0|O1f3O3!tx3!#m$%4l!s}&f0!#Ak>!t,$f6O2S4mQ1Nf6Q1GO2S4n!tJ-H!sx%1H!sx&S4of5!s`&8O2S4pQ1Nf9!s`&q!|-/p!#i9$O2Q31Q4of|!s@0FO!$%N'p!#h0$!xl$!sg,38O2Q39Q4ofF!{M,!#fQ$J!#R+%!#h[-K!#RG$r!sm3@O2Q3AQ4ofL!},,!sY%N!sm-!s:'O!sm%s!}@$!uE3P!uE%GQ4ofR!s@0R!uE1S!uE4!#e,'O2Q3MQ4ofW!s@0V!tX+!s5$W!#cn%!sg-!#d-&O2Q3SQ4of\!s@0Z!sg+!s5$[!sg5!#c/&O2Q3YQ4ofd!s@0^!sg+!s5$_!#cX%!#B>&!#B7+!#A^$!#AQ'!#>V];!#>2H;Q3}!#Am%!zD$!#A#+!#>68Q4of!#7]$=S4ti2S3H1!#>E$S!s+$>!#9%10!#9O1?!s+$@!sLBA!s+$B!sLBC!s+$D!sLBE!s+$F!sLBG!s+$H!sLBI!s+$J!sLBK!s+$P!sL?!#<'8f6f2f1O2S4un01!#;}$201!sW&Q!#4R&X!#5]+Q2iQ4g!$'&$4vf1O3g02CIS4w!sJ6f1O6O6i2T2Hi!tq$T!s+$1!#8?&!{4+!#5a%!#:5%zQ4vO!#9V$iQ4f!#4Y$!$/@&4y!#5n%y!$-55ef2!t&$!$0{5Q!sh,z!sh&z!$0&5ef!tl%!$0k5!sh-{!sh&{!sh8!#8e3!#>-'`O!$0k>!t/$!t1'|!t1&|!u]7OOi2U5wf_ib!vp$Ui2V5wf_h!s5%Vi2W5wf_p!s5%Wi2X5wf_w!s5%Xi2Y6wf_ad!#:I$Yi2Z!s6%!#TZ$Zi2[7wf_wrap!s7$[i2\5wf_t!x3%\i2]8wf_inlen!s8$]i2^5wf_a!sG%^i2_5wf_n!s5%_i2`!tk$w!s5$`i2a!u1$h!s5$ai2b5wf_ms!s5$bi2c5wf_sl!s5$ci2d7wf_look!s7$di2e6!tK$!sV%ei2f9wf_hshift!s9$fi2g8wf_hmas!s[%gi2h!tP$!s{%hi2i6!sZ$r!s6$ii2j!sE$!sy%ji2k8wf_w!sf+ki2l!vn$!sf%li2m6wf_ws!$QY$mi2n!v~$!sE%ni2o!sE%!t,%oi2p!sE$!t,%pfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2!~9$Ln30!#G?+L112p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V!y_$q2H!#3\$q!#ZR&1{!$HT%O!$N/&@O1Q1uO!$N/,!s8,3!$J<-Q1v!$N/'!$HL&|Q1\!{j%!$N#,B!sC&BQ1C!s3%DfB!sh%\O2S4}!t%%4}!sS&O!$N/?D!#4b+DO1Q1M!s,%!$LE6DO1O2S4~!s8$!tO'!sT$D!sB%!$1_%!sP'50O2Q4~Q50!#C7151!#GA'S5!$J1$MQ52O1Q5!~S$fD!$R,;C!us/!s3$DfC!us,53!ud2fD!$LW6E!uk,E!uk%E!uk;E!uA%4!uk0!sT$D!sB%!uk+!sP&5O2Q54Q55!uk36!uk-7!uk'7O1Q56O!$L{$!$9j'0f`!$Lv4!$<^+b!tF%!$Lq/cO!$Lq4Q22!$K,'!$Ll+Q23fe!$;O%!$;L'ff!$LP+!$Kw0Q28!$J4$!$Kr/Q29fi!$;=%!#BJ-!$J,,!s2$Q!$KN5!$Iu%3!s2&Q1C!s9%O!sJ+D!$Iv&!$KN&m!w7%m!uo'!#DO/fn!tB+!s2$!$Jn32?fo!sI+!s2$!sI41Mfp!sI'!s2%!#NT%!si'@Q2AfqO!$K/0!$JR%rO1O1S58!se%58!t++!$K&,sO!$K&+sO!$K&,!$D\%!s:&!t'0E!$H~+59!t'&9!tf+!sM+Gfu!vL'!s2%!$Js3vO1!#R?;fw!t/%:!t/&:!#ZO/!sj,wO!$Jn8x!se%;!se&;!se2!#@M04j!sM%4j!#=B5!sS$!$Is6{!#>$%5!$<H%5<!$Hy9!$I_7|!sd'=!sd&=!$I_P|O!$I_A}!#?q'5!$6l%5>!uU7!$IZ5|!#47+|!#47$|!#47:!$@u$5?!#47%2k!#4#'!s@&@O2S5AQ5?Q5@!#4&2BO1S5C!#Eb$5DO2S5E!#40&EO1Q5BO2O2S5F!$In-5F!$In,z!$In6!tG$Q!$IX,5DO2Q!$IS'!uH-!tJ&!$IW45!#Ro%GO3efw!#4}'!s>$!$IW:!sZ%!$IW6!s\$!$IW3!u?&hsO3eQ!$IQ6!sw+!$IQ3!sw%!$IQ55FO1S5G!x]&G!$IQ'v!#5@-!sL&!#z/%5HQ1C!s9&I!sT%x!sQ'D!s>&JO2e!$@o%BQ5IQ5JO!$IQ8!sU%!$:>%5K!#_#'!$IQ0!sL%!#ra%5L!sL'Q1e!y=%O!#?}&!s4+3Q5@Q5?O2Q5A!#?u%!z?'}!y}%M!#;P/}!#7?$!sB$!zO+!sP&NO2S5O!#@J,!sp'~!sF%P!sp0~!sp%~!sp0!sP&Q!ti&QQ5PO!#hW1!$E5+!$Iu&!t5&!s>&O2!t5/!sS+D!sE-!t;%!s7+!$JQ35!#r%%5!#r%'1!uF/p+01!$f_$5S!t:3@!t:+@!t:3!sY&T!#x1@!u_&!sX$!#?H%UQ!#Yg'E!#:F%S5V!v46!|R$!ts-!{M$O2S5!$=>%5!$=>'}!t60G!t6%X!t6,H!t6+Y!#:>1p!$F+'5ZO2S5[!t#$Z!sT&\!td6J!td2J!td'!#fD%5!#fD&!$Gw'4rO2S5^Q!#^6-!$Eu$5_!t7&`!te-!#]j&M!sI%aO2S5b!t$$a!$A;$5c!te6N!te2N!te'!$SF%5d!te'!$Gh&4sO2S5eQ!#_--P!tB%f!t7&g!x13!$Et$5h!vy,Q!vy+i!td6R!td2R!td'!#<7%5j!td'!$GY0!$Eq$5k!t6,T!t6+l!#3&-p!$Eq'5mQ!#_n'!$Eq'5n!tc6V!tc2V!tc'o!tc&o!tc'!$GV0!$En$5p!t6,!$En'5!#dr,!#`X$!$En$5rQ!#`j'Y!sS+s!tc6Z!tc2!#mG%S5t!tc&t!tc'!$GS0!$Ek$5u!t6,\!t6+!#7t,!#aT$]!sS%wQ!#af']!#Fb%S5x!tc6^!tc2^!tc'!#Z9%5y!tc'!$GP0_!t6%z!t6,`!t6+{!#wh/!#~9Q3!s6'of3!#~94!s6'!#~>v!#~3%6!#d&H6!#}{~f5!#}{s5!#}{36O3Q45O3O3S5|!ukH5|!#}{d!#}u1!zO%=!#rm$3f1!#}r,4Q13f3!#}r5f!#;w$EQ1Ff3O2S5}f2!zs%!$Z%%5~!#IZ/!#}j?;!$:F1b!{?$60!s5,!#}v%M!s5'+01`f[O!$5/$!#}l$!#i581!#i5G1!#i5G1!#i5G1!#i5G1!#i5G1!#i5G!#}lJK!#\o&5TQ5S!#?8@5UQ!#>l>36!s6,!xe$6!#Ru%61!#>l+5XQ!#>H$5[Q!#={>3>!s6,!ss%2!ss&2!#={+5^Q!#=V$5bQ!#=1>3E!s6,!ss%3!ss&3!#=1+5eQ!#<d$5hQ!#<@>3K!s6,!ss%4!ss&4!#<@+5kQ!#;t$5mQ!#;P>3Q!#;P165!ss&5!#;P+5pQ!#;+$5rQ!#:`>3W!#:`16!$bH%6!$bH'YQ5uQ!#:<$5wQ!#9p?!#Eb,!s9$!$/n&O!#Eb/!#:6&67!t9&7!#:6+5zQ5{!$H$9J!$XC9_Q3d!t2$3g!$9y%!sO4eQ3j!sB+!$:&+!#:lO6!$WT/6O2f6!$X&:r!#;A+!sc,q!sL%!#;5B!$:6@!#8F$4!s+-6!$7I$3|!#8Q%S68Q4<!#8p32!s/$AO2S69!#8{&!$UJH!#:M]!$;{'[!$<%'!$f}$6:!#:CG6:!#=]/!$WFa!tc&U!una!$U6B69!#?4~f9!#?4u68O3S6!#~gH6;!#>v5!s$%!$=yW:i2r4__x!sF%!#qP$;!s+$!$Sg:JQ13!#3t%4HQ1\O2f0O2Q1]Q5}f0O!#?G%4IQ13f5!#?4$!#4^$f4!#?s$9Q13f6!#@+,;Q13f9!#@+65!#5,'f6f7!#4u%f!$K5$6!#aW%6<!#@08!s+5!$StBr!#@T$!s+$<f0Q60!$Sh+bO1Q1Lp!#@U/D!s?+C!s0+!#@i&!$Sr$\p+01^p!#@u%=!#@u~!#@u~!#@u~!#@u@n!$?^:!sO$!$?X65FO1S6!#f}%6=!y2&!$?X2!sL%>O1S6?!$?X4!s?%@!sj&@!$?X36?Q!sD$!#g`'6>!#<B$!$?X2!so%A!so&A!t[+!$?X0!t[%B!|6%6B!$?X36B!$?XB}!#h%+}!zD$!s,%!#h%&5OQ5MQ5N!#gP16CO!#tT'6D!#?5$Q6DO1Q6CO!$?d$6EO1S6!%:H%6!%:H&S6G!|c%!$?d+!u,%3Q!s@+!v8$!$?d/Q4c!s%$d!#`{%!$?^/!s9%Q!$?]45PQ5QO2!s-%!u73HO1S6IO!$?]%Q!$?X'~!$?X'6J!vJ$M!s?1!$?U14kQ6J!$?:Ep!#al$!$?=56!#et%6K!$?=G4mQ4nQ4of5Q4pQ!$>R4HO1O2Q5YQ4o!tB$!sC0J!#CW$!#[2&KO!$<625_O2Q5`!$>U7!$=f-E!$=f-!sj3fO2Q5g!$>R7RO!$>R4S!sj$!$>O6!$=f$5l!$>O4V!u?1WO!$>O8!$=f$5q!$>O4!$=f+!s5$!$=f5!#[&&O2Q5v!$>O4!$=f+!s5$_O!$>O8`!sg%{!$>O4b!sg+!s5$c!#ZW%Q4ti2s3H1!#<_$!$-`$S!$9?>!$QF;!sL3!$QF8!sL3!$QF8!sL3!$QF8!sL3!$QF8!sL3!$QF8!sL3!$QF8!$<AEQ!$<9H~!#5T$~O1Q6I!#uY$6Lf1O3Q!$<8'!sI3!$<<$!tf$!$<6H~Q6LO2S6M!#60&MO1Q6H!#5o$N!#xl%6!$bm%6O!$<>Q!sh,!$bp%6P!$<>Q!sh,!$bs%6Q!$<>P6EO!#{J>!t/$!t1'!#p<%6R!$<>8!vo$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!%:z$!$<\$c!s+$d!s+$e!s+$f!s+$g!s+$!$;J$!$;n$j!s+$!$9h$!$9@$m!s+$!$<R$o!s+$!$93~!$93d!tq$!$lY'53Q!$52$O2fC!sA,!#A`70!#A`1!sU$q!#B7M!$5e/pO3ei2t1!~I%t!$:f'GQ!%ar$O2f;!sA,!t_Hi2u3HW'!s3$uQ1Kf7O1f2O!%hj0g01CAf7O1!tN$v3Vhw!sW$vi2w4Vins!s4$wi2x4Vwsz!s4$xi2y5V!$@n$212yi2z3Vsl!s3$zi2{3Lw!s]%{i2|2H!zU%|i2}1!#7S$}o").
Qed.

  Lemma fill_window_loop_exhausts : forall n s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat n ->
    ds_lookahead (fill_window_loop n s ws) < MIN_LOOKAHEAD -> cs_avail_in (ds_strm (fill_window_loop n s ws)) = 0.
  Proof.
    induction n as [|n IH]; intros s HW Hl Hn; [lia|].
    rewrite fill_window_loop_step. pose proof (fill_window_body_wf ws hs s HW Hl) as B.
    pose proof (fill_window_body_break_avail s ws) as Bk.
    destruct (fill_window_body s ws) as [s' brk]. destruct B as (HW' & HC' & HL'). cbn [fst snd] in Bk.
    destruct brk; [intros _; exact (Bk eq_refl)|].
    destruct (HL' eq_refl) as [Hlt Hle].
    destruct (Z.ltb_spec (ds_lookahead s') MIN_LOOKAHEAD) as [Hlo|Hhi]; cbn [andb].
    - destruct (Z.eqb_spec (cs_avail_in (ds_strm s')) 0) as [A|A]; cbn [negb]; [intros _; exact A|].
      apply (IH s' HW' Hlo). lia.
    - intros H. lia.
  Qed.

  Lemma fill_window_facts : forall s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
    let s' := fill_window s in
    fw_wf ws hs s' /\ fw_const s s' /\ fw_keep s s'
    /\ ds_lookahead s <= ds_lookahead s' <= 2 * ws
    /\ cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s) - (ds_lookahead s' - ds_lookahead s)
    /\ (ds_lookahead s' < MIN_LOOKAHEAD -> cs_avail_in (ds_strm s') = 0).
  Proof.
    intros s HW Hl s'. subst s'.
    pose proof (fill_window_loop_exhausts 263%nat s HW Hl ltac:(pose proof (wf_look _ _ _ HW); unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as EX.
    pose proof (fill_window_keep s) as K. pose proof (wf_ws _ _ _ HW) as Ews.
    unfold fill_window in K |- *. rewrite Ews in K |- *.
    destruct (fill_window_loop_wf 263%nat s HW Hl) as (HW1 & HC1 & HL1).
    pose proof (fill_window_high_keep (fill_window_loop 263 s ws)) as (K2 & L2 & S2 & A2 & B2).
    split; [apply fill_window_high_wf'; exact HW1|].
    split. { revert HC1 K2. unfold fw_const, fw_keep. generalize (fill_window_loop 263%nat s ws). intros s1 HC1 K2.
             pose proof (wf_ws _ _ _ HW1) as E1. unfold fill_window_high. destruct (_ <? _); [| exact HC1]. cbv zeta.
             destruct (_ <? _); [| destruct (_ <? _)]; dsred; exact HC1. }
    split; [exact K|].
    rewrite L2, A2. split; [exact HL1|].
    split; [destruct K as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M); rewrite L2, A2 in M; lia|].
    exact EX.
  Qed.
End WF.
