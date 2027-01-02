(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_rod.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 32 of its 126 lines of code are new or changed and 17 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 8 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ImageA Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZA_trrod () := KReplay.lz_vm "##P0I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI3C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8ZA_trrod:zforall_ltC!vO19Datatypes4andb!up<3leb!tafZ6ZIface7arr_get!syg<DeflateState=length_code_a!uE>tb!wMG1K!yv72eq01I!vg<bool00K!sFA1I!t$;0C4!u+&5Lists4List7!x/%!wJgP7Z_dview4zseq!t;+4Bool!s'$=andb_true_iff!vb<6leb_le!sF>tb_!|?/!u~3list01I!tO'9micromega:ZM!s1';!s{%!u`$!~L4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!x3,!su35eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA!sF=6option!tZK3!vCF5!wn<8B!sJ&C!z_@CZ!sT$Checker_sound!sXA=!sX0C!zS<4find!#5ws;dist!#5u&!#6|sbase_!#7%%a!}D@3!sD@!#<q<8ltb_spec!|P<8BoolSpec!#>A=3add!#4g<shiftr!wAu!v<$!wF$a!zYF3C!#8p68eq_ind_r!uR=div!sC=pow!#:r73and!w=>7div_pos!sG<Bdiv_lt_upper_bound!~iE5!tv=mul!sC<:mul_!t>$e!|M69SatDivModCZ!sL$nonneg!s,&!#:,A!#3a6!#:,:!#45D5Psatz06!sOK2!tl<3nat!sEC1!u2N!xX=?!{d%!vX$pow2!{mt6d_code!#B88or02!#;b<prod!#B8>!sF$1!#Gao=Z_EXTRA_DBITS!#By62In!uB<!tZiRT_iface8ACC_LITS!uXp>!uX'BLB!t&s:Z_BL_ORDER!s~p;Z_BASE_DIST".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_EXTRA_BLBITS : Z := 0x250a0.
Definition Z_DIST_CODE : Z := 0x24560.
Definition Z_LENGTH_CODE : Z := 0x247e0.
Definition Z_STATIC_LTREE : Z := 0x24920.
Definition Z_STATIC_DTREE : Z := 0x24ec0.
Definition Z_EXTRA_LBITS : Z := 0x24f60.
Definition Z_EXTRA_DBITS : Z := 0x25000.
Definition Z_BL_ORDER : Z := 0x25120.
Definition Z_BASE_LENGTH : Z := 0x25160.
Definition Z_BASE_DIST : Z := 0x25200.

Lemma u16ro_read : forall m A ws (i : Z) w a,
  bytes_at bsegs m A (u16s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> a = wa (A + 2 * i) ->
  ov_read_bytes bsegs m a 2 = Some (le2 w).
Proof.
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u16s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (2 * i) with (Z.of_nat (2 * Z.to_nat i)) by lia.
  rewrite (bytes_at_ov_read bsegs m A (u16s ws) (2 * Z.to_nat i) 2 Hb).
  2:{ rewrite Eu, !length_app, length_le2, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le2; lia).
  rewrite length_le2, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Lemma u32ro_read : forall m A ws (i : Z) w a,
  bytes_at bsegs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> a = wa (A + 4 * i) ->
  ov_read_bytes bsegs m a 4 = Some (le4 w).
Proof.
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u32s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (4 * i) with (Z.of_nat (4 * Z.to_nat i)) by lia.
  rewrite (bytes_at_ov_read bsegs m A (u32s ws) (4 * Z.to_nat i) 4 Hb).
  2:{ rewrite Eu, !length_app, length_le4, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le4; lia).
  rewrite length_le4, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Ltac rod_tac := intros m MI; apply ro_bytes_at; [exact MI| unfold Z_DIST_CODE, Z_LENGTH_CODE, Z_STATIC_LTREE, Z_STATIC_DTREE, Z_EXTRA_LBITS, Z_EXTRA_DBITS, Z_EXTRA_BLBITS, Z_BL_ORDER, Z_BASE_LENGTH, Z_BASE_DIST; lia
  | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].

Lemma rod_dist_code : forall m, mem_inv bsegs m -> bytes_at bsegs m Z_DIST_CODE (av8 dist_code_a 512).
Proof. rod_tac. Qed.
Lemma rod_length_code : forall m, mem_inv bsegs m -> bytes_at bsegs m Z_LENGTH_CODE (av8 length_code_a 256).
Proof. rod_tac. Qed.
Lemma rod_bl_order : forall m, mem_inv bsegs m -> bytes_at bsegs m Z_BL_ORDER (av8 bl_order_a 19).
Proof. rod_tac. Qed.
Lemma rod_static_ltree : forall m, mem_inv bsegs m -> bytes_at bsegs m Z_STATIC_LTREE (u16s (avct static_ltree_fc static_ltree_dl 288)).
Proof. rod_tac. Qed.
Lemma rod_static_dtree : forall m, mem_inv bsegs m -> bytes_at bsegs m Z_STATIC_DTREE (u16s (avct static_dtree_fc static_dtree_dl 30)).
Proof. rod_tac. Qed.
Lemma rod_extra_lbits : forall m, mem_inv bsegs m -> bytes_at bsegs m Z_EXTRA_LBITS (u32s (av32 extra_lbits_a 29)).
Proof. rod_tac. Qed.
Lemma rod_extra_dbits : forall m, mem_inv bsegs m -> bytes_at bsegs m Z_EXTRA_DBITS (u32s (av32 extra_dbits_a 30)).
Proof. rod_tac. Qed.
Lemma rod_base_length : forall m, mem_inv bsegs m -> bytes_at bsegs m Z_BASE_LENGTH (u32s (av32 base_length_a 29)).
Proof. rod_tac. Qed.
Lemma rod_base_dist : forall m, mem_inv bsegs m -> bytes_at bsegs m Z_BASE_DIST (u32s (av32 base_dist_a 30)).
Proof. rod_tac. Qed.
Lemma rod_extra_blbits : forall m, mem_inv bsegs m -> bytes_at bsegs m Z_EXTRA_BLBITS (u32s (av32 extra_blbits_a 19)).
Proof. rod_tac. Qed.

Lemma zforall_lt : forall (P : Z -> bool) n, forallb P (zseq n) = true -> forall i, 0 <= i < n -> P i = true.
Proof.
  intros P n H i Hi. rewrite forallb_forall in H. apply H. eapply nth_error_In. apply (zseq_nth n i Hi).
Qed.

Ltac ztab_tac n P H :=
  let X := fresh "X" in
  pose proof (zforall_lt P n ltac:(vm_compute; reflexivity) _ H) as X; cbv beta in X;
  repeat (apply andb_true_iff in X; let Y := fresh "Y" in destruct X as [X Y]);
  repeat match goal with
  | Y : (_ <=? _) = true |- _ => apply Z.leb_le in Y
  | Y : (_ <? _) = true |- _ => apply Z.ltb_lt in Y
  | Y : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in Y
  end.

Lemma length_code_range : forall lc, 0 <= lc < 256 -> 0 <= arr_get length_code_a lc < 29.
Proof. ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##<lp%1p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002]S16Q!s%7g003BS17O1!s$3S18O2!sv$3gQ!tB$5?S19g005]S1:Q13g006:S1;!sD%7MS1<f0O3S1=!s]$8lS1>Q1=Q!tQ$9IS1?!tB$?!s%$!t@-S1@O2O2i201ipB0120S1AQ18g009ng00:HS1Bg00:hS1CO2S1Dg00;HS1EQ!s>$;bQ10Q1Ag00<>Q18O1O3Q1CO3df1f0O5Q!sO$Q1Af1O1!s?$!s5$BQ11!sA'9!sP$2!sC&!s=&f!s6%S1F!s6&!sc%S1GO2pB1!wR$H!sT$G!sG&0!sG$O2!s},2f1!s}&S1I!s[%Q1I!t1,!tw%Q1F!sy'g00=O!t\%f1n20010!s#$12!s-%0i212b2!vF$1i222b1!s2$2!uJ'HpB1121!s+$2f0Q!wq$Q!wl$Q1<f3O3S1JO2S1KQ1>Q1JQ1@O2S1Lf1!uq-Q1K!tg&!s4%L!uO+!sG+!s}14O3S1M!v`+!sI%>Q1M!t,$!vv,2!s\05O3S1NO2Q14Q1N!sQ$O!u&$!t176!tO%!t-1!sC'7O3!t8/0!s%$!tz,!xM02!w\%!x1'OQ12!sF'!sU'!w}/P!w}'PQ12f3f2!wq->0!wqA31m!wd$3i241n!s1$4!tl'O!wi$3!s+$4f0!ub09O3S1Qf2!t}$!s@$QO2!uM4>!uM04!uM1RQ14!uM1>!uM0S!uM'SQ14!uM3P!uM?!uH%!uC1R!uC3!u@';O3S1TQ1@f3!ts$Q!s3$!uC$g00?!s'$PS1UO1g00@<Q!s0'\Q10f1O2g00A:Q10!s<$AXS1Vg00B<S1W!s;'BgS1Xg00CFS1YQ1Yg00CfS1Zg00DFS1[Q!sQ&Q1XQ!sG$Q!sB%jS1\!tT%EU!t{$7O2S1]g00F8g00F_S1^!s>$@O2O4g00GBS1_O7S1`g00GbS1aQ1YO1Q1V!t17Q!tH9Q!tC$Q!t%&3!uW$HDQ1]O4Q!t+%bQ!t#&g00Hk!sj9bQ1`O7O8O8g00IO!sK,Z!sw$J1f0f2Q1D!xi%g00Jcf0f2!xk&dg00KO!tO%f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#4$$8!so$!xc$!xF$2!s|%2!~N+!tF%4f2!~?&!y}%!s++128!yG/=O3f1f3O3i297__arith!tD$9i2:1Y!s1$:i2;2H0!s2$;i2<1X!s1$<!s7%!td$:!s+$<!{-%!{+0!s/&!sX1212<i2=1H!s]$=i2>2lc!s2$>o").
Qed.

Lemma dist_code_range : forall i, 0 <= i < 512 -> 0 <= arr_get dist_code_a i < 30.
Proof. ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##<kp%1p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002]S16Q!s%:g003BS17O1!s$5S18O2!s{$3gQ!tG$5?S19g005]S1:Q13g006:S1;!sD%KnS1<f0O3S1=!s]$8lS1>Q1=Q15!t9%9IS1?Q!s%&!tB-S1@O2O2i201ipB0120S1AQ18g009ng00:HS1Bg00:hS1CO2S1Dg00;HS1EQ!s>$;bQ10Q1Ag00<>Q18O1O3Q1CO3df1f0O5Q!sO$Q1Af1O1!s?$!s5$BQ11!sA'9!sP$2!sC&!s=&f!s6%S1F!s6&!sc%S1GO2pB1!wW$H!sT$G!sG&0!sG$O2!s},2f1!s}&S1I!s[%Q1I!t1,!tw%Q1F!sy'g00=O!t\%f1n20010!s#$12!s-%0i212b2!vF$1i222b1!s2$2!uJ'HpB1121!s+$2f0Q!wq$Q!wl$Q1<f3O3S1JO2S1KQ1>Q1JQ1@O2S1Lf1!uq-Q1K!tg&!s4%L!uO+!sG+!s}14O3S1M!v`+!sI%>Q1M!t,$!vv,2!s\05O3S1NO2Q14Q1N!sQ$O!u&$!t176!tO%!t-1!sC'7O3!t8/0!s%$!tz,!xM02!w\%!x1'OQ12!sF'!sU'!w}/P!w}'PQ12f3f2!wq->0!wqA31m!wd$3i241n!s1$4!tl'O!wi$3!s+$4f0!ub09O3S1Qf2!t}$!s@$QO2!uM4>!uM04!uM1RQ14!uM1>!uM0S!uM'SQ14!uM3P!uM?!uH%!uC1R!uC3!u@';O3S1TQ1@f3!ts$Q!s3$!uC$g00?!s'$PS1UO1g00@<Q!s0'\Q10f1O2g00A:Q10!s<$AXS1Vg00B<S1W!s;'BgS1Xg00CFS1YQ1Yg00CfS1Zg00DFS1[Q!sQ&Q1XQ!sG$Q!sB%jS1\!tT%EU!t{$7O2S1]g00F8g00F_S1^!s>$@O2O4g00GBS1_O7S1`g00GbS1aQ1YO1Q1V!t17Q!tH9Q!tC$Q!t%&3!uW$HDQ1]O4Q!t+%bQ!t#&g00Hk!sj9bQ1`O7O8O8g00IO!sK,Z!sw$J1f0f2Q1D!xi%g00Jcf0f2!xk&dg00KO!tO%f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#4$$8!so$!xc$!xF$2!s|%2!~N+!tF%4f2!~?&!y}%!s++128!yG/=O3f1f3O3i297__arith!tD$9i2:1Y!s1$:i2;2H0!s2$;i2<1X!s1$<!s7%!td$:!s+$<!{-%!{+0!s/&!sX1212<i2=1H!s]$=!#9}$o").
Qed.

Lemma extra_lbits_facts : forall c, 0 <= c < 29 ->
  0 <= arr_get extra_lbits_a c <= 5 /\ 0 <= arr_get base_length_a c <= 255
  /\ (negb (arr_get extra_lbits_a c =? 0) = ((8 <=? c) && (c <=? 27))).
Proof.
  intros c H.
  ztab_tac 29 (fun c => (0 <=? arr_get extra_lbits_a c) && (arr_get extra_lbits_a c <=? 5) && (0 <=? arr_get base_length_a c) && (arr_get base_length_a c <=? 255)
                        && Bool.eqb (negb (arr_get extra_lbits_a c =? 0)) ((8 <=? c) && (c <=? 27))) H.
  split; [lia|]. split; [lia|]. assumption.
Qed.

Lemma extra_dbits_facts : forall c, 0 <= c < 30 ->
  0 <= arr_get extra_dbits_a c <= 13 /\ 0 <= arr_get base_dist_a c <= 24576
  /\ (negb (arr_get extra_dbits_a c =? 0) = (4 <=? c)).
Proof.
  intros c H.
  ztab_tac 30 (fun c => (0 <=? arr_get extra_dbits_a c) && (arr_get extra_dbits_a c <=? 13) && (0 <=? arr_get base_dist_a c) && (arr_get base_dist_a c <=? 24576)
                        && Bool.eqb (negb (arr_get extra_dbits_a c =? 0)) (4 <=? c)) H.
  split; [lia|]. split; [lia|]. assumption.
Qed.

Lemma length_base_le : forall lc, 0 <= lc < 256 -> arr_get base_length_a (arr_get length_code_a lc) <= lc.
Proof. ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##2Sp%1p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cf0g002?g002]S14Q!s%7g003BS15O1!s$3S16O2!sp$3gQ!t<$5]S17g006:S18!s9%MKS19Q!s4'7MS1:f0O3O!tS$i201ipB0120S1;Q16g009ng00:HS1<g00:hS1=O2S1>g00;HS1?Q!s>$;bQ10Q1;g00<>Q16O1O3Q1=O3df1f0O5Q!sO$Q1;f1O1!s?$!sV$0Q11!sA'7!sP$2!sC&2f2f1O2pB1!vY$@Q12!sF'!sU'!sG$!sU$S1A!sO%Q1AQ12f3f2!sa'g00>0!s`%f1n20010!s#$12!s-%0i211m!ui$1i221n!s1$2!tl'@pB1121!s+$2f0!vV%Q!v_'Q1:f3O3O3S1Bf3f!uj$2Q1Bf3O!sh&g00?!s'$PS1CO1g00@<Q!s0&Nj!sG%@\Q10f2O2f1g00OHQ10O1O4g00A:!s2$g00AXg00B<S1D!s8'BgS1Eg00CFS1FQ1Fg00CfS1Gg00DFQ!sN&Q1EQ!sD$Q!s?%!t@&EUS1H!to$5!yE$HDQ!s6&4Q!yo$2!tM$GBO7S1Ig00GbQ1FO1Q1IO8g00IO!t/,G!sh$J1f0f2Q1>Q!y$'Jcf!uK$!xt%g00KO!t0$!vE$O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!wd$6i274__x2!s4$7!wr'2f0!y$%2f1!xo,!x%$6!s+$7f0f5!x165!{e$1O3i287__arith!tE$8i291X!s1$9i2:2H0!s2$:!s8';1H!tQ$;i2<2lc!s2$<o").
Qed.

Lemma dist_base_le : forall d, 0 <= d < 32768 -> 0 <= d_code d < 30 /\ arr_get base_dist_a (d_code d) <= d.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##wQp%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002]S17Q!s%Lg003BS18O1O1S19O1!s$'S1:O1S1;!s8,!s>'<O2S1=O2g00Off1Q16Q1;O1S1>!s:$PHS1?Q15f1Q1>O2Q12Q1>f1!sB$8lS1@!s?&O3Q1@f2Q!s]&:HS1AQ!s`%3!s`/3O2Q11!s%$2Q13Q1AQ10f1g006:S1BQ!vE$KnS1Cf5O3Q!s8$Q1Cg00PlS1DQ1>g00QIf5Q!v>$9IS1EQ1EQ!uj'FO1S1GO2S1HO2O3n010!s#$2!wK%IO2Q15Q1I!u^$7!s`$F!v%'JO2!tv&!tV&QiS1KQ1IO3f5O2O2f1Q15f4!uF$p-0!sK%?0S1Lg00?PS1MO1g00@<S1NQ!s3'\S1O!uZ$O2S1Pg00A:S1QQ10!sE$AXS1Rg00B<S1S!s;'BgS1Tg00CFS1UQ1Ug00CfS1Vg00DFS1WQ!sQ&Q1TQ!sG$Q!sB%jS1X!tc%EUS1Y!vY$8O2S1Zg00F8S1[g00F_S1\!sA$>O2S1]O4g00GBS1^O7S1_g00GbS1`Q1UO1Q1R!t::HkS1a!sB7Q!tm9Q!th$Q!tH&3O2S1bg00HDS1cQ1ZO4Q!tN%dg00SFS1e!sk7f3O6S1fO7S1gQ!tq+!tU:dQ1_O7O8O8g00IO!sK,VO2S1hg00J1f0f2g009nQ1Ag00:hS1iO2S1jg00;HS1k!s>%Jcf0f!y2$iO3dg00KO!u=%f1O3O4S1li204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4!yo%Q15f!wi%!|:+!yX%m!tW%!s:'2O2S1nQ15!}2&O2pB1000!s++123!s+$4f!sz$6Q!~P%of6f1f5O4i257__arith!tj$5!t&,5O2S1pQ15f5!t&&g003gS1q!y{%5?S1rQ1rg005]S1s!~-$!}g&f0O3S1tO2Q1@Q1tQ!|k's!sH'KQ1tO3f0O2O2i261i!ut$6S1uQ1>Q1jQ!wC';bS1v!sY$ug00<>Q1>O1S1wO3!wU%f6f0O5!sU%Q1uf6O1!s?$!s5$A!uD$!sA%rf1f0!x3&!s=+f!s6%S1x!s6&!sc%S1y!vh'S1z!sT$y!sG&0!sG$O2!s},2f1!s}&S1{!s[%Q1{!t1,!tw%Q1x!sy'g00=O!t\%f1n20!#4S&12!s-%0i272b2!v0$7i282b!y2%8S1|!uM'z!xD$7!s+$8S1}f0Q1rQ!wK28O3S1~!wK&~!wK&S20!wN1~O3f8O2S21f1!v9-Q2!ua%!s4'1!uo+!vq,!t?39O3S2!xW$@Q22!xd+!sl,!tG/22O3f9!wX/!#8d'!sv':O3S2!tB$5Q23Q!#7I1!sk$3O3f:O2O2f0!te<;O3S24!te&4!teB!s\+<O3O3f<!sP+|Q!w,%!t&1>O3S25O2S26!t,$5!t,$S27f2!vk06!vk07!vk5!s}1?O3S28!tt2@Q28!t,$!vQ>@O3S29!vQ&9!vQ89O3f@!vQ1!tK1A!ti%!tH0!sC+BO3!tR/!#4\$!u<,!|t02!|'%!|X&2:Q12!sF'!sU'!|L-2;!|L&2;Q12f3f2!|@->0!|@A91m!|3$9i2:1n!s1$:S2<!to&2:!|8$9!s+$:S2=f0!x`6DO3O3S2>fDf7!u5$Q2>fDO2Q2<Q!sY%!vC-FO3S2?f4!sO%13Q2?O2!v-4@!v-05!v-1@Q15!v-1@!v-0A!v-'AQ15!v-3P!v-?!v%%!u|'B!u|'@!u|1C!u|,CfHO3S2DQ1J!#BX$5Q!s3$!uI,0Q1LQ1MO1Q!#@l+NjS2E!sA$OQ10f!#AZ%!s2$3O2S2FO4Q!#@{%!#?29!#>nA!#@S$7!#Cf$2S2GQ1c!s<'E!s<+H!#>~&2IQ!#@I@!t=BZQ1[!#@3&JO2!s}+J!s}Dd!#?wC!#@6;2JO7Q2IO7S2KO8O8O8Q1hQ1l!#?3$!#?#$!#>v$!#>n&;4__x!s4%;i2<4__x3!s4$<!ws-2f1!#>j$5f1!#4B%LQ1n!#3<-!#H]$5f!#6X,f4!#Fj$!#?,1!#?30;!s+$<f0fJ!|T6JO3S2MO3Q2Mf5f1f3O6!#?A$i2=2Y!uG%=i2>2H!s2%>i2?1X!s1$?!s7'@1Y!s1$@!s7%!uS$=!s+$?!{]%!{[0!s/&!si/!sR$@!sXQ212?i2A2H!w5%Ai2B1C!si$Bf!w~$2Q1>f4O2g00Sj!#A;$THS2Nf5g00Te!#Js&8O1O1Q1G!vq%0!#7N7Q1DQ1>f0O2O3S2O!#7V%O!#7V7OO3S2Pf6!#Ab$C1z!tb$Cg00UB!#4&&Nf5!tM$:O1S2QO2S2RO2S2S!s}$R!#Ic$2Tg00U]f5Q2Q!#E=&!~11Q1P!}fD!#HI,d!ziC!s+$!#FQ'1Q14!#54$m!#Ev8of6f5O3!yD%!#3u5OHS2U!ta&!tt'!~-@b!~-,!v3%V!~1&!u,;Q15!vm$QO2f!s?%5S2WO4g00V>!vW$Q1>Q2W!v]]!~e:f!#4HM<!#4H'O7!wS,!seDg00VjS2!s7$2VQ1]O3!sm'!x5Qf1Q1=!#3`%g00WMS2Y!v8%!#3@/!xI02Q13f6O2S2Z!xS/O5O4Q11Q2SQ2T!|g$Wjf6Q2Qg00XNS2[!s3$O2Q2Z!{P'!x6$\!{^,8!s9$!#4`0Q2Wi2D6__sat2!t8$D!#=f%!tw$2N!s}&O2f6O2Q1q!uO$r!#Di+!}H%@!}H/sQ2P!sf%!#K|$O!v;%6S2]!#Ky-Q!#Kt$2]Q!#Kj+Q2Nf7!u0&^f1!#Ku'2]Q2^O1!#E61!#F=2!#31$Q2Nf9!sj&_!#3<$`!tr&`!#IP'a!#H/0`O3!uh'_!sG%b!#IY1a!#El/b!#El4!t[=:!t[&c!t[%d!t[&d!#IlBd!tc,c!sO-!#5z;Q2Nf;!wt&O3S2e!#6&%e!#6&7eO3f;O!#J,?!s},<!s}-f!u6&f!#J=I!sl,=!v#&gO2O3!uS,g!sl-!#JY7!sh,?!tV-hO2S2i!tY$h!#=M%j!#Ji1i!w{0j!w{5!t5:@!t5-kO!#Jy3k!#JyA!so,A!so-l!wU&l!wU8lO3fAO!#K1<!sz,B!sz+O!#KA:!sS,C!sS+!u&-!#Hs'!wq=E!wq&m!wq%S2n!wt'mO2S2o!#Im'nQ2o!#In8!ss,G!u|-p!#I~-pO2Q2BQ!#H,/!s],I!s]-q!#H=-q!uB%2[fJ!sI$!#63%!s:$!#5F,L!u:&r!#C'1-!#D$'0!#@%$Y?Q1Mg00Y_g00ZKS2s!s>%[4S2t!s1&]S2uQ!s%-g00\<S2vO1O1S2w!#gN%2Q!sb$Q!s]$Q2wO2!s1'v!vg%g00\[O2!#;V&O3!#;X'!#J=$!#JC-4O2f2Q!#=^%O4f1Q!#JEc!#J5$!#:x+!#J>$9!w&%x!#>1'!#I9@!#I[P!ttWx!tt$H!t^J!#e6Wb!t12!#dv86O6!tN-!#K<&!#K@D!#K8$!#K0$i2E4__x4!s4$E!#>`0!#KJ-!#;y%3!~z$!#KH%!#<v%f6O2f5!#4h$2Zf8O!#m2'!#bT&!#K\'6f7O!#K\:!#Kh=!s+$E!#?l+5fLQ1<O2Q2rfL!#3/<r!yP%yO3Q2yf6f2f4fEfKO:!#@C$!#?7$!s+$=!s+$!#JZ%!s2-!#K~D1!#K~L11!sXA!#K~$F2LE!s2$F!s+$AQ1Hg00]Gf5Q1G!#F$3!#GnSc!#ET&G!#ET'!#Gk<!#9-$G!#Gk+O3O6!#M`+i2G1bn200212G!uQ%2!uZ$!s'$i2H2b!s^%H!s+$G!#:,-g00^0S2zf!#4G$15Q!s2%!#9u7!sL%3f1O2O2ei2I1H!tT$Ii2J1d!s1$Jo").
Qed.

Tactic Notation "acc_lits_at" integer(n) := unfold ACC_LITS; repeat (first [ left; reflexivity | right ]).
Lemma acc_lits_dist_code : In (Z_DIST_CODE, 512) ACC_LITS. Proof. acc_lits_at 21. Qed.
Lemma acc_lits_length_code : In (Z_LENGTH_CODE, 256) ACC_LITS. Proof. acc_lits_at 22. Qed.
Lemma acc_lits_static_ltree : In (Z_STATIC_LTREE, 1152) ACC_LITS. Proof. acc_lits_at 23. Qed.
Lemma acc_lits_static_dtree : In (Z_STATIC_DTREE, 120) ACC_LITS. Proof. acc_lits_at 24. Qed.
Lemma acc_lits_extra_lbits : In (Z_EXTRA_LBITS, 116) ACC_LITS. Proof. acc_lits_at 25. Qed.
Lemma acc_lits_extra_dbits : In (Z_EXTRA_DBITS, 120) ACC_LITS. Proof. ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##rgp%1p%2p%3g00_HS10g00;HS11g00_bg0000S12Q12O2S13g00`BS14Q!s9$g002?S15g002]S16Q!s%-g009IS17Q17!s7$!s/+!s%+7!sO+3BS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1!s$3S1AQ15!t61!sw&BO1S1C!s2%DO4Q!u2-`b!s['6!sa-7!sa+EO1S1FO1S1G!t5'HO4S1IO3g00b=S1JQ13Q1Ig00Y?S1K!s4$!t-&!t%1!t22!u98L!sY$!u3%!u+$M!s>%NO4S1OQ!t,E7!s+-!s/%!vX$PO1S1Q!t4'R!tE3S!sq$!w/$TO4S1U!t84S!tg'!t%%!wi$VO1S1WO1S1XO1O4S1Y!toI7!tu76Q!sv%ZO1S1[O1S1\O1S1]!to%^O1S1_O!vN4`!vN-!s++!x%&aO1S1bO1S1c!sU$4S1dQ!wgH!v>2!sL$!uh$eO4S1fQ!xTK!s22XO1S1gO1S1hO1S1iO1S1j!tz%k!t@6!v$$lO4S1m!vvI!sk7CO1S1nO4S1o!u,I!sq%jO1S1pO1S1q!s{68!vl%r!teI!sh4!t]$s!vdL!tU$t!tU6!xJ$uO4S1v!tXIt!tX8w!v7L!sl%iO!wy$x!ss1!tb&6Q!}i'yO4S1z!u\LxO1S1{!sx3!uT$|!uTI!sc4NO4S1}!sc4`!tS:Z!u-%~O1S20O1S21O1S22O1S23!x_$24!~>O!s%+\!tf1!tp/!se'23O1S25!s=$4S26!t6L!s/%Q!t+;22!sw%7!u/UP!sz7!s|&1!s|%8!s|I!s/5<O1S29!t/9!v5/16Q1>O1S2:!sB&4S2;!yhL!v=+7Q!t;%S2<!t>9HO4S2=!w;Q!sr;5!sR-6Q1EO1S2!u:$?!sH%S2@O4S2A!}'O!tQ2;O1S2B!ss%CO1S2DO1S2EO!uP;F!wnL7Q!sm9!uK/:O1S2GO1S2H!sE$4!xtQ2DO!u/$I!t47!s~%J!szK7Q!sm62@!seH!sq12C!sn3!st&1H!stV!y>,WO1S2KO!uh$LO1S2MO1S2N!t77eO!#3eN!sj95Q!w[$4!|2L!us%!tc$O!sw917Q!#Di%2P!v%N7Q2OO1S2Q!sz;b!s5$!txL!so7y!waT!s%%gO1S2RO1S2SO1S2TO1S2U!tv;6Q1aO1S2VO!uz$W!u%NU!u%a7Q!ti%X!sm4!|0J!sj%!se515Q2?!wCM!sp+!vL$YO1S2Z!sz5T!}kN!se5!vvJ!zp+!tT$[!tT55Q1c!#4BL7Q!sj92B!|SS!td%!yj$\O1S2]!s}3!#6D'2>O!y_$^!xxQ]O1S2!#Iw3Q!#O5$!xxJ!se5!tTP!sk%!uU$`O1S2a!t\a!se65Q1GO1S2b!v:Q!t\$c!su5N!t\N!se5!#5EQ!s%&hO1S2dO1S2e!sx3!yr&5!}0P!zd%:!sr5!st&0!}~S6Q!tm%fO1S2g!sz7!tE&FO1S2hO!zk$i!|`N!sz5!seJ!sh+f!sh3!tf&~O1S2j!#3/M6Q!wL8!sjM!~;+?O1S2k!sr7b!#4gPkO1S2l!sm4!|HJ!v>%!se5!}~S!s%%!#4S%S2mO1S2n!ta35Q2V!#6JK!se5y!uHNm!sc1O1Q1l!yJN6Q1^O!u@$o!sm35Q1E!u;M!se7!#YG'2p!w'N!#6j5!se7!#`A$[O1S2q!sE6L!wL$K!u78!#]$&2!#`#$!{|O!s%%!#Eg$rO1S2sO1S2t!u%415Q2hO1S2u!x:N!sm5!uQ8!~^>s!sh3O1Q!tQJ!sp-!uP%v!sr7P!t^Q!sj71DO4g00?0Q13O1O3!s$~3S2wO3S2xO3S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3S35O3S36O3S37O3S38O3S39O3S3:O3S3;O3S3<O3S3=O3O3Q10Q11!v=$OQ1IO3Q!#fc&Q3=!sE0U!sE3<!sE0Y!sE3;!sE0d!sE3:!sE0f!sE39!sE0m!sE38!sE0o!sE37!sE0r!sE36!sE0s!sE35!sE0v!sE34!sE0w!sE3!vs1z!sE32!sE0|!sE31!sE0}!sE30!sE/24!sE22~!sE06!sE3}!sE07!sE3|!sE08!sE3{!sE0;!sE3z!sE0=!sE3y!sE0A!sE3x!#mz$T!sG'F!sG3w!sG$9n!s6%O2O3!s$O!so+g00bnO3eo").
Qed.
Lemma acc_lits_extra_blbits : In (Z_EXTRA_BLBITS, 76) ACC_LITS. Proof. ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##s9p%1p%2p%3g00_HS10g00;HS11g00_bg0000S12Q12O2S13g00`BS14Q!s9$g002?S15g002]S16Q!s%-g009IS17Q17!s7$!s/+!s%+7!sO+3BS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1!s$3S1AQ15!t61!sw&BO1S1C!s2%DO4Q!u2-dD!s['!s^%!tE$EO1S1F!sV%GO4S1HO3g00b=S1IQ13Q1Hg00Y?S1J!s4$!st&!so-!uY27Q!u#9K!sY$!ty%!tr$L!s>%MO4S1NQ!t,E7!s+-!s/%!vF$OO1S1P!t4'Q!tE3R!sq$!vu$SO4S1T!t84R!tg'!t%%!wW$UO1S1VO1S1WO1O4S1X!toI7!tu76Q!sv%YO1S1ZO1S1[O1S1\!to%]O1S1^O!vN4_!vN-!s++!xR&`O1S1aO1S1b!sU$4S1cQ!wgH!v>2!sL$!uh$dO4S1eQ!xTK!s22WO1S1fO1S1gO1S1hO1S1i!tz%j!t@6!v$$kO4S1l!vvI!sk7CO1S1mO4S1n!u,I!sq%iO1S1oO1S1p!s{68!vl%q!teI!sh4!t]$r!vdL!tU$s!tU6!xJ$tO4S1u!tXIs!tX8v!v7L!sl%hO!wy$w!ss1!tb&6Q!}i'xO4S1y!u\LwO1S1z!sx3!uT${!uTI!sc4MO4S1|!sc4_!tS:Y!u-%}O1S1~O1S20O1S21O1S22!x_$23!~>O!s%+[!tf1!tp/!se'22O1S24!s=$4S25!t6L!s/%P!t+;2!sw&6!u/UO!sz7!s|&0!s|%7!s|I!s/5<O1S28!t/9!v5/16Q1>O1S29!sB&4S2:!yhL!v=+7Q!t;%S2;!t>E!uw+!sY&!tz$=O1S2>!sU%S2?O4S2@!wjQ!tID!sO$!t<%AO1S2B!t<'CO4S2D!}ZO!tQ2;O1S2E!ss%FO1S2GO1S2H!t\6!uP%I!xEL7Q!sm81GO4S2J!y4Q2GO!tp$K!su55Q1EO1S2LO4!w;K!sm62C!seH!sq12F!sn3!st'?!stV!y#,VO1S2MO!uh$NO1S2OO1S2!}~6Q1d!ulM17Q!sj95Q1FO1!u$K!xK+!tc$Q!sw:7Q!#Do%2R!v%N7Q2QO1S2S!sz;a!s5$!txL!so7x!waT!s%%fO1S2TO1S2UO1S2!wj$W!tv;6Q1`O1S2XO!uz$Y!u%NW!u%a7Q!ti%Z!sm4!|0J!sj%!se515Q2B!wCM!sp+!vL$[O1S2\!sz5S!}kN!se5!vvJ!zp+!tT$]!tT55Q1b!uPJ!tY%!sj82E!|SS!td%!yj$^O1S2_!s}3!#8R'2AO!y_$`!xxQ_O1S2a!sz5D!xxN!se5!tTP!sk%!uU$bO1S2c!t\a!se65Q2>O1S2d!v:Q!t\$e!su5M!t\N!se5!#5EQ!s%&gO1S2fO1S2g!sx3!uX&4!}0P!zd%9!sr5!yg&~!}~S6Q!tm%hO1S2i!sz8!v0%=O1S2jO!zk$k!|`N!sz5!seJ!sh+h!sh3!tf&}O1S2l!#3/M6Q!wL8!sjM!~;+?O1S2m!sr7d!#4gPmO1S2n!sm4!|HJ!v>%!se5!}~S!s%%!#7,%S2oO1S2!#R_52X!#6JK!se5x!uHNo!sc1O1Q1!yJO6Q1]O!u@$qO!u;5<!u;M!se61!#JA+r!w'N!#Zb3Q!se8!#`G$ZO1S2s!sE6K!u7$M!u78!#]@'E!t/$!{|O!s%%!#Eg$tO1S2uO1S2v!u%415Q2jO1S2w!x:N!sm5!uQ8!~^>u!sh3O1Q!tQJ!sp-!uP%x!sr7R!t^Q!sj71DO4g00?0Q13O1O3!s$}S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3S35O3S36O3S37O3S38O3S39O3S3:O3S3;O3S3<O3S3=O3S3>O3S3?O3S3@O3O3Q10Q11!v@$NQ1HO3Q!#f~&Q3@!sE0T!sE3?!sE0X!sE3>!sE0c!sE3=!sE0e!sE3<!sE0l!sE3;!sE0n!sE3:!sE0q!sE39!sE0r!sE38!sE0u!sE37!sE0v!sE36!sE0y!sE35!sE0{!sE34!sE0|!sE3!wx023!sE32!sE05!sE31!sE06!sE30!sE07!sE22~!sE0:!sE3}!sE0@!sE3|!sE0D!sE3{!sE0I!sE3z!#n\$T!sG'J!sG3y!sG$9n!s6%O2O3!s$Q!sq+g00bnO3eo").
Qed.
Lemma acc_lits_bl_order : In (Z_BL_ORDER, 19) ACC_LITS. Proof. ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##s]p%1p%2p%3g00_HS10g00;HS11g00_bg0000S12Q12O2S13g00`BS14Q!s9$g002?S15g002]S16Q!s%-g009IS17Q17!s7$!s/+!s%+7!sO+3BS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1!s$3S1AQ15!t61!sw&BO1S1C!s2%DO4Q!u2-e`!s[$7Q!t?%EO1S1FO4S1GO3g00b=S1HQ13Q1Gg00Y?S1I!s4$!sg&!t?'6!uL47Q!tr9J!t='6Q!te%K!s>%LO4S1MQ!t,E7!vV/!s/$!v9$NO1S1O!t4'P!tE3Q!sq$!vh$RO4S1S!t84Q!tg'!t%%!wJ$TO1S1UO1S1VO1O4S1W!toI7!tu76Q!sv%XO1S1YO1S1ZO1S1[!to%\O1S1]O!vN4^!vN-!s++!xE&_O1S1`O1S1a!sU$4S1bQ!wgH!v>2!sL$!uh$cO4S1dQ!xTK!s22VO1S1eO1S1fO1S1gO1S1h!tz%i!t@6!v$$jO4S1k!vvI!sk7CO1S1lO4S1m!u,I!sq%hO1S1nO1S1o!s{68!vl%p!teI!sh4!t]$q!vdL!tU$r!tU6!xJ$sO4S1t!tXIr!tX8u!v7L!sl%gO!wy$v!ss1!tb&6Q!}i'wO4S1x!u\LvO1S1y!sx3!uT$z!uTI!sc4LO4S1{!sc4^!tS:X!u-%|O1S1}O1S1~O1S20O1S21!x_$22!~>O!s%+Z!tf1!tp/!se'21O1S23O!t6&4!t6L!s/%O!t+;20!sw%5!u/UN!sz7!u&&~!s|%6!s|I!s/5<O1S27!t/9!v5/16Q1>O1S28!sB&4S29!yhL!v=+7Q!t;%S2:!t>E!uw+!#6D$2;O1S2!u#$=!sU%S2>O4S2?!wjQ!tID!sO$!t<%@O1S2A!t<'BO4S2C!}ZO!tQ2!sz$D!ss%EO1S2FO1S2G!t\6!uP%H!xEL7Q!sm8!sV,!t=$I!s=$4S2J!yFQ2FO!u&$K!t/5FO4S2L!wHK!sh62BO4!vqR7Q2E!sn3!st'>!stV!y4,UO1S2MO!uc$NO1S2OO1S2P!t761cO!~zM7Q!sj95Q!wY$4!|WL!us%!tc$Q!sw917Q!#Do%2R!v%N7Q2QO1S2S!sz;`!s5$!txL!so7w!waT!s%%eO1S2TO1S2!we$VO1S2W!tv;6Q1_O1S2!#99$2Y!u%NW!u%a7Q!ti%!#9[3!|3$!tTL!se65Q2A!wCM!sp+!vL$[O1S2\!sz5R!z}M!se6!vvJ!zp+!tT$!#G[3!sY$a!uPJ!tY%!sj82D!|SS!td%!yj$^O1S2_!s}3!#6:'2@O!y_$`!xxQ!zB$a!sz5D!xxN!se5!tTP!sk%!uU$bO1S2c!t\a!se65Q2=O1S2d!v:Q!t\$e!su5L!t\N!se5!#5EQ!s%&fO1S2!s'$g!sx3!uX&3!}0P!zd%8!sr5!yg&}!}~S6Q!tm%hO1S2i!sz8!v0%<O1S2jO!zk$k!|`N!sz5!seJ!sh+h!sh3!tf&|O1S2l!#3/M6Q!wL8!sjM!~;+?O1S2m!sr7d!#4gPmO1S2n!sm4!|HJ!v>%!se5!}~S!s%%[!sd%S2oO1S2p!ta35Q2X!#6JK!se5w!uHN!#SN1O1Q1j!yJN6Q1\O!u@$qO!u;5;!u;M!se61!#JN+r!w'N!#9N4!se8!#`G$YO1S2s!sE6J!u7$M!u78!#]M'!#F9$!{|O!s%%!#Eg$tO1S2uO1S2!#UL72jO1S2!x:O!sm5!uQ8!~^>u!sh3O1Q2!#CsQ7Q!uP%x!sr7R!t^Q!sj71DO4g00?0Q13O1O3!s${S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3S35O3S36O3S37O3S38O3S39O3S3:O3S3;O3S3<O3S3=O3S3>O3S3?O3S3@O3S3AO3O3Q10Q11!vC$MQ1GO3Q!#g6&Q3A!sE0S!sE3@!sE0W!sE3?!sE0b!sE3>!sE0d!sE3=!sE0k!sE3<!sE0m!sE3;!sE0p!sE3:!sE0q!sE39!sE0t!sE38!sE0u!sE37!sE0x!sE36!sE0z!sE35!sE0{!sE34!sE/22!sE3!x?024!sE32!sE05!sE31!sE06!sE30!sE09!sE22~!sE0?!sE3}!sE0C!sE3|!sE0H!sE3{!sE0J!sE3z!#o3$T!sG'L!sG3y!sG$9n!s6%O2O3!s$S!ss+g00bnO3eo").
Qed.
Lemma acc_lits_base_length : In (Z_BASE_LENGTH, 116) ACC_LITS. Proof. acc_lits_at 29. Qed.
Lemma acc_lits_base_dist : In (Z_BASE_DIST, 120) ACC_LITS. Proof. ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##tSp%1p%2p%3g00_HS10g00;HS11g00_bg0000S12Q12O2S13g00`BS14Q!s9$g002?S15g002]S16Q!s%-g009IS17Q17!s7$!s/+!s%+7!sO+3BS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1!s$3S1AQ15!t61!sw&BO1S1C!s2%DO4Q!u2-g8!s['6!sa-7!sa+EO1S1FO1S1G!t5'HO4S1IO3g00b=S1JQ13Q1Ig00Y?S1K!s4$!t-&!t%1!t22!u98L!sY$!u3%!u+$M!s>%NO4S1OQ!t,E7!s+-!s/%!vX$PO1S1Q!t4'R!tE3S!sq$!w/$TO4S1U!t84S!tg'!t%%!wi$VO1S1WO1S1XO1O4S1Y!toI7!tu76Q!sv%ZO1S1[O1S1\O1S1]!to%^O1S1_O!vN4`!vN-!s++!x%&aO1S1bO1S1c!sU$4S1dQ!wgH!v>2!sL$!uh$eO4S1fQ!xTK!s22XO1S1gO1S1hO1S1iO1S1j!tz%k!t@6!v$$lO4S1m!vvI!sk7CO1S1nO4S1o!u,I!sq%jO1S1pO1S1q!s{68!vl%r!teI!sh4!t]$s!vdL!tU$t!tU6!xJ$uO4S1v!tXIt!tX8w!v7L!sl%iO!wy$x!ss1!tb&6Q!}i'yO4S1z!u\LxO1S1{!sx3!uT$|!uTI!sc4NO4S1}!sc4`!tS:Z!u-%~O1S20O1S21O1S22O1S23!x_$24!~>O!s%+\!tf1!tp/!se'23O1S25!s=$4S26!t6L!s/%Q!t+;22!sw%7!u/UP!sz7!s|&1!s|%8!s|I!s/5<O1S29!t/9!v5/16Q1>O1S2:!sB&4S2;!yhL!v=+7Q!t;%S2<!t>9HO4S2=!w;Q!sr;5!sR-6Q1EO1S2!u:$?!sH%S2@O4S2A!}'O!tQ2;O1S2B!ss%CO1S2DO1S2EO!uP;F!wnL7Q!sm9!uK/:O1S2GO1S2H!sE$4S2I!xwQ2DO!u2$J!t77!t%%KO4S2L!wXK!sp6!w+%M!w+R7Q2C!sq3!sw&!vi%N!swT!yJ,WO1S2OO!uq$PO1S2QO1S2R!t:7eO!#3qN!sj95Q!wg$4!|>L!uv%!tc$S!sw917Q!#Du%2T!t#K!s|%SO1S2U!sz;b!s5$!txL!so7y!t^N!s%/gO1S2VO1S2!we$XO1S2Y!tv;6Q1aO1S2!#8x$2[!u%NY!u%a7Q!ti%!#9B3Q2K!tTN!se515Q2?!wCM!sp+!vL$]O1S2^!sz5T!z}M!se6!vvJ!zp+!tT$!#GB3!sY$c!uPJ!tY%!sj82B!|SS!td%!yj$`O1S2a!s}3!#6P'2>O!y_$b!xxQ!zB$c!sz5D!xxN!se5!tTP!sk%!uU$dO1S2e!t\a!se65Q1GO1S2f!v:Q!t\$g!su5N!t\N!se5!#5EQ!s%&hO1S2!s'$i!sx3!yr&5!}0P!zd%:!sr5!st&0!}~S6Q!tm%jO1S2k!sz7!tE&FO1S2lO!zk$m!|`N!sz5!seJ!sh+j!sh3!tf&~O1S2n!#3/M6Q!wL8!sjM!~;+?O1S2o!sr7f!#4gPoO1S2p!sm4!|HJ!v>%!se5!}~S!s%%]!sd%S2qO1S2r!ta35Q2Z!#6JK!se5y!uHN!#S51O1Q1l!yJN6Q1^O!u@$s!sm35Q1E!u;M!se7!#YS'2t!w'N!#9N4!se8!#`M$[O1S2u!sE6L!wL$O!u78!#]4&2!#`3$!{|O!s%%!#Eg$vO1S2wO1S2!#U372lO1S2!x:O!sm5!uQ8!~^>w!sh3O1Q2!#CsQ7Q!uP%z!sr7T!t^Q!sj71DO4g00?0Q13O1O3!s$wS2{O3S2|O3S2}O3S2~O3S30O3S31O3S32O3S33O3S34O3S35O3S36O3S37O3S38O3S39O3S3:O3S3;O3S3<O3S3=O3S3>O3S3?O3S3@O3S3AO3S3BO3S3CO3S3DO3S3EO3O3Q10Q11!vI$OQ1IO3Q!#f{&Q3E!sE0U!sE3D!sE0Y!sE3C!sE0d!sE3B!sE0f!sE3A!sE0m!sE3@!sE0o!sE3?!sE0r!sE3>!sE0s!sE3=!sE0v!sE3<!sE0w!sE3;!sE0z!sE3:!sE0|!sE39!sE0}!sE38!sE/24!sE37!sE06!sE36!sE07!sE35!sE08!sE34!sE0;!sE3!yc02=!sE32!sE0A!sE31!sE0F!sE30!sE0I!sE22~!sE0L!sE3}!sE0M!sE3|!#o^$T!sG'N!sG3{!sG$9n!s6%O2O3!s$W!sw+g00bnO3eo").
Qed.
