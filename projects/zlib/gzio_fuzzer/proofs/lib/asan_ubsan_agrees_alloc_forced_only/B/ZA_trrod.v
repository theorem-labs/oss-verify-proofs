(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_rod.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 32 of its 126 lines of code are new or changed and 17 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/ZA_trrod.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ImageA Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZA_trrod () := KReplay.lz_vm "##JGI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI3C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8ZA_trrod:zforall_ltC!vY19Datatypes4andb!uz<3leb!tkpZ6ZIface7arr_get!t'q<DeflateState=length_code_a!uY>tb!wkG1K!z<72eq01I!v{<bool00K!sFA1I!t$;0C4!u+&5Lists4List7!xC%!w^qP7Z_dview4zseq!tE+4Bool!s'$=andb_true_iff!vl<6leb_le!sF>tb_!|g/!v03list01I!tO'9micromega:ZM!s1';!s{%!uj$!~t4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!x=,!su35eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op205!spE1K!urA!sF=6option!tZK3!vCF5!wn<8B!sJ&C!z_@CZ!sT$Checker_sound!sXA=!sX0C!zS<4find!#63};dist!#61&!#7B}base_!#7G%a!}X@3!sD@!#=U<8ltb_spec!|d<8BoolSpec!#>}=3add!#4{<shiftr!wU~;!vF$!wZ$a!zwF3C!#9@68eq_ind_r!u\=div!sC=pow!#;B73and!wG>7div_pos!sG<Bdiv_lt_upper_bound!#3/D5!tv=mul!sC<:mul_!t>$e!|k69SatDivModCZ!sL$nonneg!s,&!#:KA!#4#6!#:K:!#4SD5Psatz06!sOK2!tl<3nat!sEC1!u2N!xX=?!{n%!vX$pow2!{w~6d_code".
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
Proof. ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##<lp%1p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002]S16Q!s%7g003BS17O1!s$3S18O2!sv$3gQ!tB$5IS19g005gS1:Q13g006DS1;!sD%7aS1<f0O3S1=!s]$9JS1>Q1=Q!tQ$9gS1?!tB$?!s%$!t@-S1@O2O2i201ipB0120S1AQ18g00:Lg00:fS1Bg00;FS1CO2S1Dg00;fS1EQ!s>$<@Q10Q1Ag00<\Q18O1O3Q1CO3df1f0O5Q!sO$Q1Af1O1!s?$!s5$BQ11!sA'9!sP$2!sC&!s=&f!s6%S1F!s6&!sc%S1GO2pB1!wR$H!sT$G!sG&0!sG$O2!s},2f1!s}&S1I!s[%Q1I!t1,!tw%Q1F!sy'g00>7!t\%f1n20010!s#$12!s-%0i212b2!vF$1i222b1!s2$2!uJ'HpB1121!s+$2f0Q!wq$Q!wl$Q1<f3O3S1JO2S1KQ1>Q1JQ1@O2S1Lf1!uq-Q1K!tg&!s4%L!uO+!sG+!s}14O3S1M!v`+!sI%>Q1M!t,$!vv,2!s\05O3S1NO2Q14Q1N!sQ$O!u&$!t176!tO%!t-1!sC'7O3!t8/0!s%$!tz,!xM02!w\%!x1'OQ12!sF'!sU'!w}/P!w}'PQ12f3f2!wq/X!wqA31m!wd$3i241n!s1$4!tl'O!wi$3!s+$4f0!ub09O3S1Qf2!t}$!s@$QO2!uM4>!uM04!uM1RQ14!uM1>!uM0S!uM'SQ14!uM2?8!uM?!uH%!uC1R!uC3!u@';O3S1TQ1@f3!ts$Q!s3$!uC$g00?Xg00@8S1UO1g00@dQ!s0&ADQ10f1O2g00AbQ10!s<$B@S1Vg00BdS1W!s;'COS1Xg00CnS1YQ1Yg00DNS1Zg00DnS1[Q!sQ&Q1XQ!sG$Q!sB$ERS1\!tT%F=!t{$7O2S1]g00F`g00GGS1^!s>$@O2O4g00GjS1_O7S1`g00HJS1aQ1YO1Q1V!t17Q!tH9Q!tC$Q!t%&3!uW$HlQ1]O4Q!t+%bQ!t#&g00IS!sj9bQ1`O7O8O8g00J7!sK,Z!sw$JYf0f2Q1D!xi%g00KKf0f2!xk&dg00L7!tO%f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#4$$8!so$!xc$!xF$2!s|%2!~N+!tF%4f2!~?&!y}%!s++128!yG/=O3f1f3O3i297__arith!tD$9i2:1Y!s1$:i2;2H0!s2$;i2<1X!s1$<!s7%!td$:!s+$<!{-%!{+0!s/&!sX1212<i2=1H!s]$=i2>2lc!s2$>o").
Qed.

Lemma dist_code_range : forall i, 0 <= i < 512 -> 0 <= arr_get dist_code_a i < 30.
Proof. ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##<kp%1p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002]S16Q!s%:g003BS17O1!s$5S18O2!s{$3gQ!tG$5IS19g005gS1:Q13g006DS1;!sD%LVS1<f0O3S1=!s]$9JS1>Q1=Q15!t9%9gS1?Q!s%&!tB-S1@O2O2i201ipB0120S1AQ18g00:Lg00:fS1Bg00;FS1CO2S1Dg00;fS1EQ!s>$<@Q10Q1Ag00<\Q18O1O3Q1CO3df1f0O5Q!sO$Q1Af1O1!s?$!s5$BQ11!sA'9!sP$2!sC&!s=&f!s6%S1F!s6&!sc%S1GO2pB1!wW$H!sT$G!sG&0!sG$O2!s},2f1!s}&S1I!s[%Q1I!t1,!tw%Q1F!sy'g00>7!t\%f1n20010!s#$12!s-%0i212b2!vF$1i222b1!s2$2!uJ'HpB1121!s+$2f0Q!wq$Q!wl$Q1<f3O3S1JO2S1KQ1>Q1JQ1@O2S1Lf1!uq-Q1K!tg&!s4%L!uO+!sG+!s}14O3S1M!v`+!sI%>Q1M!t,$!vv,2!s\05O3S1NO2Q14Q1N!sQ$O!u&$!t176!tO%!t-1!sC'7O3!t8/0!s%$!tz,!xM02!w\%!x1'OQ12!sF'!sU'!w}/P!w}'PQ12f3f2!wq/X!wqA31m!wd$3i241n!s1$4!tl'O!wi$3!s+$4f0!ub09O3S1Qf2!t}$!s@$QO2!uM4>!uM04!uM1RQ14!uM1>!uM0S!uM'SQ14!uM2?8!uM?!uH%!uC1R!uC3!u@';O3S1TQ1@f3!ts$Q!s3$!uC$g00?Xg00@8S1UO1g00@dQ!s0&ADQ10f1O2g00AbQ10!s<$B@S1Vg00BdS1W!s;'COS1Xg00CnS1YQ1Yg00DNS1Zg00DnS1[Q!sQ&Q1XQ!sG$Q!sB$ERS1\!tT%F=!t{$7O2S1]g00F`g00GGS1^!s>$@O2O4g00GjS1_O7S1`g00HJS1aQ1YO1Q1V!t17Q!tH9Q!tC$Q!t%&3!uW$HlQ1]O4Q!t+%bQ!t#&g00IS!sj9bQ1`O7O8O8g00J7!sK,Z!sw$JYf0f2Q1D!xi%g00KKf0f2!xk&dg00L7!tO%f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#4$$8!so$!xc$!xF$2!s|%2!~N+!tF%4f2!~?&!y}%!s++128!yG/=O3f1f3O3i297__arith!tD$9i2:1Y!s1$:i2;2H0!s2$;i2<1X!s1$<!s7%!td$:!s+$<!{-%!{+0!s/&!sX1212<i2=1H!s]$=!#9}$o").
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
Proof. ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##2Sp%1p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cf0g002?g002]S14Q!s%7g003BS15O1!s$3S16O2!sp$3gQ!t<$5gS17g006DS18!s9%N=S19Q!s4'7aS1:f0O3O!tS$i201ipB0120S1;Q16g00:Lg00:fS1<g00;FS1=O2S1>g00;fS1?Q!s>$<@Q10Q1;g00<\Q16O1O3Q1=O3df1f0O5Q!sO$Q1;f1O1!s?$!sV$0Q11!sA'7!sP$2!sC&2f2f1O2pB1!vY$@Q12!sF'!sU'!sG$!sU$S1A!sO%Q1AQ12f3f2!sa'g00>X!s`%f1n20010!s#$12!s-%0i211m!ui$1i221n!s1$2!tl'@pB1121!s+$2f0!vV%Q!v_'Q1:f3O3O3S1Bf3f!uj$2Q1Bf3O!sh&g00?Xg00@8S1CO1g00@dQ!s0&Of!sG%ADQ10f2O2f1g00PDQ10O1O4g00Ab!s2$g00B@g00BdS1D!s8'COS1Eg00CnS1FQ1Fg00DNS1Gg00DnQ!sN&Q1EQ!sD$Q!s?$ER!t@%F=S1H!to$5!yE$HlQ!s6&4Q!yo$2!tM$GjO7S1Ig00HJQ1FO1Q1IO8g00J7!t/,G!sh$JYf0f2Q1>Q!y$'KKf!uK$!xt%g00L7!t0$!vE$O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!wd$6i274__x2!s4$7!wr'2f0!y$%2f1!xo,!x%$6!s+$7f0f5!x165!{e$1O3i287__arith!tE$8i291X!s1$9i2:2H0!s2$:!s8';1H!tQ$;i2<2lc!s2$<o").
Qed.

Lemma dist_base_le : forall d, 0 <= d < 32768 -> 0 <= d_code d < 30 /\ arr_get base_dist_a (d_code d) <= d.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZA_trrod ()) [] "##wQp%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002]S17Q!s%Lg003BS18O1O1S19O1!s$'S1:O1S1;!s8,!s>'<O2S1=O2g00Pbf1Q16Q1;O1S1>!s:$QDS1?Q15f1Q1>O2Q12Q1>f1!sB$9JS1@!s?&O3Q1@f2Q!s]&:fS1AQ!s`%3!s`/3O2Q11!s%$2Q13Q1AQ10f1g006DS1BQ!vE$LVS1Cf5O3Q!s8$Q1Cg00QhS1DQ1>g00REf5Q!v>$9gS1EQ1EQ!uj'FO1S1GO2S1HO2O3n010!s#$2!wK%IO2Q15Q1I!u^$7!s`$F!v%'JO2!tv&!tV&ReS1KQ1IO3f5O2O2f1Q15f4!uF$p-0!sK%?XS1Lg00@8S1MO1g00@dS1NQ!s3&ADS1O!uZ$O2S1Pg00AbS1QQ10!sE$B@S1Rg00BdS1S!s;'COS1Tg00CnS1UQ1Ug00DNS1Vg00DnS1WQ!sQ&Q1TQ!sG$Q!sB$ERS1X!tc%F=S1Y!vY$8O2S1Zg00F`S1[g00GGS1\!sA$>O2S1]O4g00GjS1^O7S1_g00HJS1`Q1UO1Q1R!t::ISS1a!sB7Q!tm9Q!th$Q!tH&3O2S1bg00HlS1cQ1ZO4Q!tN%dg00TLS1e!sk7f3O6S1fO7S1gQ!tq+!tU:dQ1_O7O8O8g00J7!sK,VO2S1hg00JYf0f!zl$LQ1Ag00;FS1iO2S1jg00;fS1k!s>%KKf0f!y2$iO3dg00L7!u=%f1O3O4S1li204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__p!s4%4!yo%Q15f!wi%!|:+!yX%m!tW%!s:'2O2S1nQ15!}2&O2pB1000!s++123!s+$4f!sz$6Q!~P%of6f1f5O4i257__arith!tj$5!t&,5O2S1pQ15f5!t&&g003gS1q!y{%5IS1rQ1rg005gS1s!~-$!}g&f0O3S1tO2Q1@Q1tQ!|k's!sH'KQ1tO3f0O2O2i261i!ut$6S1uQ1>Q1jQ!wC'<@S1v!sY$ug00<\Q1>O1S1wO3!wU%f6f0O5!sU%Q1uf6O1!s?$!s5$A!uD$!sA%rf1f0!x3&!s=+f!s6%S1x!s6&!sc%S1y!vh'S1z!sT$y!sG&0!sG$O2!s},2f1!s}&S1{!s[%Q1{!t1,!tw%Q1x!sy'g00>7!t\%f1n20!#4S&12!s-%0i272b2!v0$7i282b!y2%8S1|!uM'z!xD$7!s+$8S1}f0Q1rQ!wK28O3S1~!wK&~!wK&S20!wN1~O3f8O2S21f1!v9-Q2!ua%!s4'1!uo+!vq,!t?39O3S2!xW$@Q22!xd+!sl,!tG/22O3f9!wX/!#8d'!sv':O3S2!tB$5Q23Q!#7I1!sk$3O3f:O2O2f0!te<;O3S24!te&4!teB!s\+<O3O3f<!sP+|Q!w,%!t&1>O3S25O2S26!t,$5!t,$S27f2!vk06!vk07!vk5!s}1?O3S28!tt2@Q28!t,$!vQ>@O3S29!vQ&9!vQ89O3f@!vQ1!tK1A!ti%!tH0!sC+BO3!tR/!#4\$!u<,!|t02!|'%!|X&2:Q12!sF'!sU'!|L-2;!|L&2;Q12f3f2!|@/X!|@A91m!|3$9i2:1n!s1$:S2<!to&2:!|8$9!s+$:S2=f0!x`6DO3O3S2>fDf7!u5$Q2>fDO2Q2<Q!sY%!vC-FO3S2?f4!sO%13Q2?O2!v-4@!v-05!v-1@Q15!v-1@!v-0A!v-'AQ15!v-2?8!v-?!v%%!u|'B!u|'@!u|1C!u|,CfHO3S2DQ1J!#BX$5Q!s3$!uI,0Q1LQ1MO1Q!#@l+OfS2E!sA$OQ10f!#AZ%!s2$3O2S2FO4Q!#@{%!#?29!#>nA!#@S$7!#Cf$2S2GQ1c!s<'E!s<+H!#>~&2IQ!#@I@!t=BZQ1[!#@3&JO2!s}+J!s}Dd!#?wC!#@6;2JO7Q2IO7S2KO8O8O8Q1hQ1l!#?3$!#?#$!#>v$!#>n&;4__x!s4%;i2<4__x3!s4$<!ws-2f1!#>j$5f1!#4B%LQ1n!#3<-!#H]$5f!#6X,f4!#Fj$!#?,1!#?30;!s+$<f0fJ!|T6JO3S2MO3Q2Mf5f1f3O6!#?A$i2=2Y!uG%=i2>2H!s2%>i2?1X!s1$?!s7'@1Y!s1$@!s7%!uS$=!s+$?!{]%!{[0!s/&!si/!sR$@!sXQ212?i2A2H!w5%Ai2B1C!si$Bf!w~$2Q1>f4O2g00U!#Iu%UNS2Nf5g00Uk!#Js&8O1O1Q1G!vq%0!#7N7Q1DQ1>f0O2O3S2O!#7V%O!#7V7OO3S2Pf6!#Ab$C1z!tb$Cg00VH!#4&&Nf5!tM$:O1S2QO2S2RO2S2S!s}$R!#Ic$2Tg00Vcf5Q2Q!#E=&!~11Q1P!}fD!#HI,d!ziC!s+$!#FQ'1Q14!#54$m!#Ev8of6f5O3!yD%!#3u5PDS2U!ta&!tt'!~-@b!~-,!v3%V!~1&!u,;Q15!vm$QO2f!s?%5S2WO4g00WD!vW$Q1>Q2W!v]]!~e:f!#4HM<!#4H'O7!wS,!seDg00X0S2!s7$2VQ1]O3!sm'!x5Qf1Q1=!#3`%g00XSS2Y!v8%!#3@/!xI02Q13f6O2S2Z!xS/O5O4Q11Q2SQ2T!|g$Y0f6Q2Qg00YTS2[!s3$O2Q2Z!{P'!x6$\!{^,8!s9$!#4`0Q2Wi2D6__sat2!t8$D!#=f%!tw$2N!s}&O2f6O2Q1q!uO$r!#Di+!}H%@!}H/sQ2P!sf%!#K|$O!v;%6S2]!#Ky-Q!#Kt$2]Q!#Kj+Q2Nf7!u0&^f1!#Ku'2]Q2^O1!#E61!#F=2!#31$Q2Nf9!sj&_!#3<$`!tr&`!#IP'a!#H/0`O3!uh'_!sG%b!#IY1a!#El/b!#El4!t[=:!t[&c!t[%d!t[&d!#IlBd!tc,c!sO-!#5z;Q2Nf;!wt&O3S2e!#6&%e!#6&7eO3f;O!#J,?!s},<!s}-f!u6&f!#J=I!sl,=!v#&gO2O3!uS,g!sl-!#JY7!sh,?!tV-hO2S2i!tY$h!#=M%j!#Ji1i!w{0j!w{5!t5:@!t5-kO!#Jy3k!#JyA!so,A!so-l!wU&l!wU8lO3fAO!#K1<!sz,B!sz+O!#KA:!sS,C!sS+!u&-!#Hs'!wq=E!wq&m!wq%S2n!wt'mO2S2o!#Im'nQ2o!#In8!ss,G!u|-p!#I~-pO2Q2BQ!#H,/!s],I!s]-q!#H=-q!uB%2[fJ!sI$!#63%!s:$!#5F,L!u:&r!#C'1-!#D$'!#@%%ZEQ1Mg00Zeg00[QS2s!s>%\:S2t!s1&cS2uQ!s%-g00]BS2vO1O1S2w!#gN%2Q!sb$Q!s]$Q2wO2!s1'v!vg%g00]aO2!#;V&O3!#;X'!#J=$!#JC-4O2f2Q!#=^%O4f1Q!#JEc!#J5$!#:x+!#J>$9!w&%x!#>1'!#I9@!#I[P!ttWx!tt$H!t^J!#e6Wb!t12!#dv86O6!tN-!#K<&!#K@D!#K8$!#K0$i2E4__x4!s4$E!#>`0!#KJ-!#;y%3!~z$!#KH%!#<v%f6O2f5!#4h$2Zf8O!#m2'!#bT&!#K\'6f7O!#K\:!#Kh=!s+$E!#?l+5fLQ1<O2Q2rfL!#3/<r!yP%yO3Q2yf6f2f4fEfKO:!#@C$!#?7$!s+$=!s+$!#JZ%!s2-!#K~D1!#K~L11!sXA!#K~$F2LE!s2$F!s+$AQ1Hg00^Mf5Q1G!#F$3!#GnSc!#ET&G!#ET'!#Gk<!#9-$G!#Gk+O3O6!#M`+i2G1bn200212G!uQ%2!uZ$!s'$i2H2b!s^%H!s+$G!#:,-g00_6S2zf!#4G$15Q!s2%!#9u7!sL%3f1O2O2ei2I1H!tT$Ii2J1d!s1$Jo").
Qed.

Tactic Notation "acc_lits_at" integer(n) := unfold ACC_LITS; repeat (first [ left; reflexivity | right ]).
Lemma acc_lits_dist_code : In (Z_DIST_CODE, 512) ACC_LITS. Proof. acc_lits_at 21. Qed.
Lemma acc_lits_length_code : In (Z_LENGTH_CODE, 256) ACC_LITS. Proof. acc_lits_at 22. Qed.
Lemma acc_lits_static_ltree : In (Z_STATIC_LTREE, 1152) ACC_LITS. Proof. acc_lits_at 23. Qed.
Lemma acc_lits_static_dtree : In (Z_STATIC_DTREE, 120) ACC_LITS. Proof. acc_lits_at 24. Qed.
Lemma acc_lits_extra_lbits : In (Z_EXTRA_LBITS, 116) ACC_LITS. Proof. acc_lits_at 25. Qed.
Lemma acc_lits_extra_dbits : In (Z_EXTRA_DBITS, 120) ACC_LITS. Proof. acc_lits_at 26. Qed.
Lemma acc_lits_extra_blbits : In (Z_EXTRA_BLBITS, 76) ACC_LITS. Proof. acc_lits_at 27. Qed.
Lemma acc_lits_bl_order : In (Z_BL_ORDER, 19) ACC_LITS. Proof. acc_lits_at 28. Qed.
Lemma acc_lits_base_length : In (Z_BASE_LENGTH, 116) ACC_LITS. Proof. acc_lits_at 29. Qed.
Lemma acc_lits_base_dist : In (Z_BASE_DIST, 120) ACC_LITS. Proof. acc_lits_at 30. Qed.
