(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_emit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_tr_kit Z_tr_rod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees FillWinModel SendModel BitsModel BitsModel2 TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_tr_emit () := KReplay.lz_vm "##H?I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!t6=Z00!sD,4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC!uY@;bv_unsigned!sp<3pow!u}>Z02C!tm78eq_ind_r!tQA7bv_wrap!u?=shiftrK!uy;1!t-BZ_to_bv!sLA@!sL&!v+,99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface5wrap8!t%x6wrap16!wP86!wP%!xO=div!sC=ad!s`>mulC4!sC&9micromega9SatDivModCZ_div_nonneg!s,&!st<2le!y~@1!s`<>pow_pos!t0Et!|Y84True!|[>:pow!t&'!ueBmod!ue1!t?29Datatypes:comparison!tI>7!sL%eK!sm;4list01I!tf5:ZM!s1';!s|%!z+$!#3U3!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vt8!sI25!sIE2!sIE7!sIE!uPE3Op201K!v_A1!wF<8B!v8&!sH6!zs-CZ!sT$Checker_sou!w{?bool!#=F-!sF81!t@A=!t@0C!zk<4f!#6N>7mod_mod!{5F7!#4=75Fals!#4>>7add_0_r!sG<9div_small!sI<=mod_pos_bound!xaI5!t?Aadd_!t?=9rem_mul!u,>?!#>&$_div_pow2!tdI3!#<@w:!#<@$_mo!#>Kx9wrap8!t,s3Lib6MState<!#@Z&_li!#;=83and!#6tG8!sJF5!}1<6option02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition eA_cells (L : dlay) (s : deflate_state) (PD : Z) (h1 h2 h3 h4 h5 : list byte) : list cell :=
  [C8 (wz (dl_S L)); C4 (wz (ds_status s)); CB 4 h1; C8 (wz (dl_Ab L)); C8 (wz (ds_pending_buf_size s));
   C8 (wz (dl_Ab L + ds_pending_out s)); C8 (wz PD);
   C4 (wz (ds_wrap s)); CB 4 h2; C8 (wz (ds_gzhead s)); C8 (wz (ds_gzindex s)); C1 (Z_to_bv 8 (ds_method s)); CB 3 h3;
   C4 (wz (ds_last_flush s)); C4 (wz (ds_w_size s)); C4 (wz (ds_w_bits s)); C4 (wz (ds_w_mask s)); CB 4 h4;
   C8 (wz (dl_Aw L)); C8 (wz (ds_window_size s)); C8 (wz (dl_Ap L)); C8 (wz (dl_Ah L));
   C4 (wz (ds_ins_h s)); C4 (wz (ds_hash_size s)); C4 (wz (ds_hash_bits s)); C4 (wz (ds_hash_mask s)); C4 (wz (ds_hash_shift s)); CB 4 h5;
   C8 (wz (ds_block_start s)); C4 (wz (ds_match_length s)); C4 (wz (ds_prev_match s)); C4 (wz (ds_match_available s));
   C4 (wz (ds_strstart s)); C4 (wz (ds_match_start s)); C4 (wz (ds_lookahead s)); C4 (wz (ds_prev_length s));
   C4 (wz (ds_max_chain_length s)); C4 (wz (ds_max_lazy_match s)); C4 (wz (ds_level s)); C4 (wz (ds_strategy s));
   C4 (wz (ds_good_match s)); C4 (wz (ds_nice_match s))].

Definition eD_cells (L : dlay) (s : deflate_state) (wbb wbv : word) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize s)); C4 (wz (ds_lit_bufsize s)); C4 (wz (ds_sym_next s)); C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz (ds_opt_len s)); C8 (wz (ds_static_len s)); C4 (wz (ds_matches s)); C4 (wz (ds_insert s));
   C2 wbb; CB 2 h2; C4 wbv; CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water s)); CB 4 h4; C4 (wz 0)].

Definition EM (m : mem) (L : dlay) (s : deflate_state) (PB : arr) (PD : Z) (wbb wbv : word) : Prop :=
  (exists h1 h2 h3 h4 h5, rw_cells psegs m (dl_As L) (eA_cells L s PD h1 h2 h3 h4 h5))
  /\ (exists h0 h1 h2 h3 h4, rw_cells psegs m (dl_As L + 5881) (eD_cells L s wbb wbv h0 h1 h2 h3 h4))
  /\ u8arr psegs m (dl_Ab L) (av8 PB 65536) /\ arr_len PB = 65536.

Lemma EM_of_groups : forall m L s, dsA m L s -> dsD m L s -> dpend m L s -> arr_len (ds_pending_buf s) = 65536 ->
  EM m L s (ds_pending_buf s) (ds_pending s) (wz (ds_bi_buf s)) (wz (ds_bi_valid s)).
Proof.
  intros m L s (h1 & h2 & h3 & h4 & h5 & HA) (h0 & g1 & g2 & g3 & g4 & HD) HP LN. unfold EM.
  split; [exists h1, h2, h3, h4, h5; exact HA|]. split; [exists h0, g1, g2, g3, g4; exact HD|]. split; [exact HP| exact LN].
Qed.

Lemma EM_to_groups : forall m L s PB PD (wbb wbv : word) BB BV,
  EM m L s PB PD wbb wbv -> le2 wbb = le2 (wz BB) -> le4 wbv = le4 (wz BV) ->
  dsA m L (upd4 s PB PD BB BV) /\ dsD m L (upd4 s PB PD BB BV) /\ dpend m L (upd4 s PB PD BB BV).
Proof.
  intros m L s PB PD wbb wbv BB BV ((h1 & h2 & h3 & h4 & h5 & HA) & (h0 & g1 & g2 & g3 & g4 & HD) & HP & LN) E2 E4.
  split; [|split].
  - exists h1, h2, h3, h4, h5. exact HA.
  - exists h0, g1, g2, g3, g4. unfold dsD_cells, upd4. dsred. eapply rw_cells_sim; [exact HD|].
    unfold eD_cells. cbn [cells_sim cell_sim]. repeat split; try reflexivity; assumption.
  - exact HP.
Qed.

Ltac open_EM H :=
  let hA1 := fresh "hA1" in let hA2 := fresh "hA2" in let hA3 := fresh "hA3" in let hA4 := fresh "hA4" in let hA5 := fresh "hA5" in
  let hD0 := fresh "hD0" in let hD1 := fresh "hD1" in let hD2 := fresh "hD2" in let hD3 := fresh "hD3" in let hD4 := fresh "hD4" in
  let GA := fresh "GA" in let GD := fresh "GD" in let Gp := fresh "Gpend" in let LN := fresh "LNP" in
  destruct H as ((hA1 & hA2 & hA3 & hA4 & hA5 & GA) & (hD0 & hD1 & hD2 & hD3 & hD4 & GD) & Gp & LN);
  unfold eA_cells in GA; unfold eD_cells in GD;
  lazymatch type of Gp with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LPB" in pose proof (av8_zlength a n ltac:(lia)) as LW end.

Ltac close_EM GA GD Gp :=
  unfold EM; split; [eexists _, _, _, _, _; unfold eA_cells; close_cells GA|];
  split; [eexists _, _, _, _, _; unfold eD_cells; close_cells GD|];
  split; [exact Gp| rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; first [assumption | lia]].

Lemma swrap_mod : forall (n : N) x k, 0 <= k <= Z.of_N n -> (bv_swrap n x) mod 2^k = x mod 2^k.
Proof.
  intros n x k Hk. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  set (M := 2 ^ Z.of_N n). set (h := M / 2).
  assert (HM : M = 2^(Z.of_N n - k) * 2^k) by (unfold M; rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Hk2 : 0 < 2^k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hr : 0 < 2^(Z.of_N n - k)) by (apply Z.pow_pos_nonneg; lia).
  assert (HMp : 0 < M) by (rewrite HM; apply Z.mul_pos_pos; assumption).
  pose proof (Z.div_mod (x + h) M ltac:(lia)) as D.
  replace ((x + h) mod M - h) with (x + (- ((x + h) / M) * 2^(Z.of_N n - k)) * 2^k).
  - apply Z.mod_add. lia.
  - rewrite HM in D at 1. set (q := (x + h) / M) in *. set (r := 2^(Z.of_N n - k)) in *. set (t := 2^k) in *. clearbody q r t. lia.
Qed.

Lemma lo16_unsigned_wz : forall E, bv_unsigned (wz E) mod 2^16 = E mod 2^16.
Proof. intros. rewrite unsigned_lit_wrap. apply mod_pow2_mod_pow2. lia. Qed.
Lemma lo16_sx16 : forall w : word, bv_unsigned (sx16 w) mod 2^16 = bv_unsigned w mod 2^16.
Proof. intros. unfold sx16. rewrite lo16_unsigned_wz. apply (swrap_mod 16). cbn. lia. Qed.
Lemma lo16_zx16 : forall w : word, bv_unsigned (zx16 w) mod 2^16 = bv_unsigned w mod 2^16.
Proof. intros. unfold zx16. rewrite lo16_unsigned_wz. apply Z.mod_mod. lia. Qed.
Lemma lo16_swrap32 : forall x, (bv_swrap 32 x) mod 2^16 = x mod 2^16.
Proof. intros. apply (swrap_mod 32). cbn. lia. Qed.
Lemma lo16_mod64 : forall x, (x mod 18446744073709551616) mod 2^16 = x mod 2^16.
Proof. intros. change 18446744073709551616 with (2^64). apply mod_pow2_mod_pow2. lia. Qed.
Lemma lo16_lor : forall a b, (Z.lor a b) mod 2^16 = Z.lor (a mod 2^16) (b mod 2^16).
Proof. intros. apply lor_mod_pow2. lia. Qed.
Lemma lo16_shl : forall x k, 0 <= k -> (Z.shiftl x k) mod 2^16 = (Z.shiftl (x mod 2^16) k) mod 2^16.
Proof.
  intros x k Hk. rewrite !Z.shiftl_mul_pow2 by lia. rewrite Z.mul_mod_idemp_l by lia. reflexivity.
Qed.
Lemma lo16_idem : forall x, (x mod 2^16) mod 2^16 = x mod 2^16.
Proof. intros. apply Z.mod_mod. lia. Qed.

Lemma sb_nb_canon : forall s v, 0 <= ds_bi_valid s ->
  BitsModel2.sb_nb s v mod 2^16 = Z.lor (ds_bi_buf s mod 2^16) ((Z.shiftl (v mod 2^16) (ds_bi_valid s)) mod 2^16).
Proof.
  intros s v H. unfold BitsModel2.sb_nb. rewrite !wrap16_mod, lo16_idem, lo16_lor. reflexivity.
Qed.

Lemma lo8_of_lo16 : forall x y, x mod 2^16 = y mod 2^16 -> x mod 2^8 = y mod 2^8.
Proof.
  intros x y H. rewrite <- (mod_pow2_mod_pow2 x 16 8), <- (mod_pow2_mod_pow2 y 16 8) by lia. rewrite H. reflexivity.
Qed.

Lemma or_lh_sllw : forall BB V k, 0 <= k < 32 ->
  bv_unsigned (wz (Z.lor (bv_unsigned (sx16 (wz BB))) (bv_swrap 32 (Z.shiftl V (k mod 32)) mod 18446744073709551616))) mod 2^16
  = Z.lor (BB mod 2^16) ((Z.shiftl (V mod 2^16) k) mod 2^16).
Proof.
  intros BB V k Hk. rewrite lo16_unsigned_wz, lo16_lor, lo16_sx16, lo16_unsigned_wz, lo16_mod64, lo16_swrap32.
  rewrite (Z.mod_small k 32) by lia. rewrite lo16_shl by lia. reflexivity.
Qed.

Lemma lo8_wrap8 : forall x y, x mod 2^16 = y mod 2^16 -> x mod 2^8 = wrap8 y mod 2^8.
Proof. intros x y H. rewrite wrap8_mod, Z.mod_mod by lia. apply lo8_of_lo16. exact H. Qed.
Lemma lo8_wrap8_land : forall x y, x mod 2^16 = y mod 2^16 -> x mod 2^8 = wrap8 (Z.land y 255) mod 2^8.
Proof.
  intros x y H. rewrite wrap8_mod. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite !Z.mod_mod by lia.
  apply lo8_of_lo16. exact H.
Qed.
Lemma hi8_lo16 : forall (w : word) y, bv_unsigned w mod 2^16 = y mod 2^16 ->
  bv_unsigned (wz (bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8)))) mod 2^8 = wrap8 (Z.shiftr (wrap16 y) 8) mod 2^8.
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_tr_emit ()) [] "##gup%1p%2p'2g0000g000SS10g0011S11Q!s%1g001VS12O1O1O1S13O1S14!s2%5O1S16O1g002;S17g002YS18Q!s1$33S19g003SS1:Q16f1O2g004=S1;g004ZS1<!t2$!t&$S1=Q1<Q14O1S1>O2S1?O2Q19f0Q1?O2O3g0058S1@!t'%5VQ10Q!t\%Ag006<S1BQ!t6%2O2!sq$!sC$CO2S1DO2Q17Q!th$f0Q19Q!sS+3O2S1EQ!sN%FQ1;Q1=!s4&GO2S1HO3i201zpB0120g006\S1I!st$9Q1DQ!sL%JO2!sv$Ag0076S1KQ1AQ1DO2O2S1Lg007\!s8+6!tV%Q1LQ1JO3Q!uI$Q1H!tp+!t$$:Q16Q1KQ16f0O!uH$G!v-$g008KS1MQ1Bg009fS1Nf3O1!u%$O1!t]&OO3!t~%!t'8f0!sM&PQ!sP?f0!sE6!vX%Nf2!tA&S1Q!th&!u3/!v{'4O2S1R!sO$!tA&SQ1P!sz4f2!xR$S1T!sm-S!sp$9Q1Bf0!sh/U!s-$!tf9T!tb&V!sR&W!sv/f0!s['g00;BS1X!s`'E!tM&Y!tM1U!t31g00;^S1Z!sV$!ui1P!tO'9Q1R!ss$!u$,!tx3ZQ1Y!vQ6Z!s`$G!xW+!vD-E!sJ$!tQ&<;S1[Q1Pg00<XS1\Q1G!sf%!xD&!up&]!z9%^!t32f!y8'_!s-&`Q1]!t8,!{>%RO2!xp,RO3S1aeS1bQ1ag00=5!sj&g00=fS1cg00>BS1df1O2S1eQ1cQ1d!t+&f!s4'Zf3!v'%2pB1000!s+%g00>`S1g!}%,hg00?HS1i!s\$=O2S1j!sj'!sG$kQ!sB&!t-$l!sn%S1m!s/'n!sT'!sb$og00?dS1pg00@@S1q!t8%f1!ui$000i212Ha!uu$1S1rQ1oQ1pQ1f!tt+!s>$sg00@dS1t!{=&8O2S1u!yK&v!t@'uO2!s1'!s?$w!s4'!~+&f:O!{N%!u{1S1xQ!uy&>O2S1yQ!ui,>O2!uf'?!s\'S1z!s/'{!t~'!uN%>!uN,!uH'|!sH'w!uH1}Q1tf:!tw&~!t=%!tn%!u+,f<!t|720Q1t!~@,<!{Q&S2!yp&2!u{'21O2Q!xp,!~t->!|,0!t,23Q1tf9!{1&!te$9O2S24!sq/f;!sa6!te$Zf:!tU&5!si-Q25!tZ3Zf<!|=,!so1f5Q1Ig00AUg00B;!yd'O2Q1jeS26O1Q1zf9Q!s0%m!|A$7g00B\S27g00C<S28O1g00ChS29Q!s3&DH!sM%DfS2:Q17f2O2f1g00EDS2;Q17O1O4g00EbS2<!s5$g00F@S2=g00FdS2>!s;'GOS2?g00GnS2@Q2@g00HNS2Ag00HnS2B!t6%IYS2C!s1%J<S2D!s1&_S2!#3V$2O2S2Fg00KBS2G!sD%KeS2!#8O$=O2S2IQ1AO3S2JO3Q!s\&!#=E%2S2KO3g00LHS2LQ!t7$Q2KQ!t5$Q2JQ2FO3O3!uG$LoS2MO7g00MOQ!u<&Q2AO2S2Ng00N1f0f2!w9%NcS2Og00OCS2P!#44$!s6%cf0f2O2Q2PO3dg00PO!t\$df1O3O4S2Qi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|6$5i264__x2!s4$6!x?%!#64&[Q1\!#6Y%f!{8$[f1Q1\Q1G!#=-$O3!|b$5!s+$6f0Q19f>!yq&!y~$>!y~/i277__arith!tW$7i286__sat8!s6$8i29!s6%5!s6$9i2:!s6%0!s6$:i2;!s6%1!s6$;i2<!s6%2!s6$<i2=!s6%3!s6$=i2>!s6%4!s6$>!s|'?!s<%6!s6$?i2@!s6%7!s6$@!tZ'A!s<%9!s6$Ai2B5heq_X!s5$B!v@/Q1]!u]&!w}$^O3Q!#<M%!sD%`!v0'!#9w&2RO2S2S!#:=22!vK,S2T!#::/@!su'`Q1ZQ2!#;s$S2UO!#<7,2T!#<#,S2V!s\'d!sI19Q1[Q2Tf0O!#=98`Q!sa,`!sa/!#?%+!#;r&`!xV&!uW%g00PnS2WQ1_Q1G!sJ':Q16f5O2S2XO!#<H&1Q2XO3S2YeS2ZQ2YQ1hQ1nQ1rQ1sQ1vQ1xQ1yQ1{Q1|Q1}Q1~Q20Q22Q23f3Q26O1S2[Q1zf7!s3&\Q1mQ27Q28O1Q!#3{%Q!#3]%Q!#3V+Q!}8-?Q2@!s%$AQ2=!s=9BQ!~+&LQ!~v&dO2S2]O4Q2MO7O6Q2NQ2Q!x~$!z?%!z5%4!xC'GQ1dO3g00R3!#6[%!{-%!y~%?!zb%S2^!s/$:!s+$;!s+$<!sA%!s+$!zs&!sY-BS2_O3O6!x~'d!wA$RPQ1`O1O6Q2Ug00S1!y<%g00STS2`!z9$Q!w4RQ!w,$Q!v~H!veB]g00T;S2aQ2J!v_&!v]=l!vG9b!vGSO3!vF%ZQ2S!za'Tb!zn%Q2RQ2_O4!vf%2R!#5,$!{:$O2f0O6i2C2H!tV%C!#JV%!sH%GO2!sp$UEf0!s7%Q1bQ1a!vv1!#Ae&7O2S2c!#?S$2d!#=%&cO!#?T/!sR&9O2S2e!#?_7f!wj1tf9!sy&gQ24!#@G/;!sf8h!#@G/;O!#@G&i!#3P%!#BT&2iO!#@G9=O!#@G=kQ!{,U!vT62dQ!u`22gQ2hQ2jQ2kQ!xoV5O6i2D1!#7[$D!uC$Y!u<$g00UhS2l!s6%!x%32X!v|&m!v5'X!ww2!xA&!u~3n!wm37!so&o!#CV%7!sn1!x5&!sm3p!wt&2e!wm&q!wm&r!t^'q!wm2!x7&!so3s!}yrVQS2t!#5e&CO2!~%Dk!~%7!x5MS2u!}y%FQ2lQ1EQ1CQ!s9'Tf1O6!za$W!#<#$2WQ1V!}E$!yi/mQ!w\22oQ2pQ2rQ2s!ztPS2v!tG%Nf2O1g00W8f2O!tR$MQ1Q!s9$XX!s0$!tf&H!tf,FQ1GQ!sg'!#X,+Q1H!#3T%Z7Q1HQ2`!sQ&!u9N!{|NO3g00[[S2!z@+HO!#M{$!ty%O2!#4s86O2S2x!#U2%!z?%x!#4p2u!{06!#OB&<Q15O1S2yO2!#OG+!s4%!#OG$;Q1=!s7$S2z!#OR'2{!sl'!#OO,2y!#OO2!sE'!s{%z!tP-!sC$!#:y>f6!#L7$2{f:!#LA-!|74:Q17f1O2!#?4,\6!|;7g00\ZS2|!#?PU]Q2tQ2F!|a&S2}!sVBFQ!#<<-O7g00]>Q2@O1Q!tN;!syIG!s2$IQ16O3!t++O8!~C;!#Je$!sZ$!x~&!#E2$i!#JX%O2!s?$eQ1if1!wg$!wi05!#br1A!#9^-f=O!t:%!#3F$A!{,%!{?-!#8UF!#IH%!sh-C!#bh$:Q1AQ!#c5%F!#>6+E1E!sL$Ei2F1H!uU$Fi2G1y!s1$Gi2H1w!s1$Ho").
Qed.

Lemma srlw_val : forall V k, 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land V 65535)) (k mod 32)) = Z.shiftr (wrap16 V) k.
Proof.
  intros V k Hk. rewrite (Z.mod_small k 32) by lia. unfold wrap16.
  assert (R : 0 <= Z.land V 65535 < 2^16) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
  assert (E : bv_wrap 32 (Z.land V 65535) = Z.land V 65535) by (apply bv_wrap_small; unfold bv_modulus; cbn; lia).
  rewrite E. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)) as P.
  split; [pose proof (Z.div_pos (Z.land V 65535) (2^k) ltac:(lia) P); lia|].
  apply Z.div_lt_upper_bound; [exact P|]. nia.
Qed.

Lemma lo8_wz_wrap8 : forall X, 0 <= X < 2^64 -> bv_unsigned (wz X) mod 2^8 = wrap8 X mod 2^8.
Proof. intros X HX. rewrite unsigned_lit by lia. rewrite wrap8_mod, Z.mod_mod by lia. reflexivity. Qed.

Ltac bits8 :=
  unfold wrap8, wrap16; change 255 with (Z.ones 8); change 65535 with (Z.ones 16);
  rewrite <- ?Z.land_ones by lia;
  apply Z.bits_inj'; intros n Hn;
  repeat first [ rewrite Z.land_spec | rewrite Z.lxor_spec | rewrite Z.shiftr_spec by lia | rewrite Z.lnot_spec by lia
               | rewrite Z.testbit_ones_nonneg by lia ];
  destruct (Z.ltb_spec n 8); cbn [andb]; rewrite ?andb_false_r; try reflexivity;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b); try lia end;
  cbn [andb xorb negb]; rewrite ?andb_true_r, ?xorb_true_r, ?xorb_false_r; try reflexivity.

Lemma lo8_unsigned_wz : forall E, bv_unsigned (wz E) mod 2^8 = E mod 2^8.
Proof. intros. rewrite unsigned_lit_wrap. apply mod_pow2_mod_pow2. lia. Qed.

Lemma lenb0 : forall len, bv_unsigned (wz len) mod 2^8 = wrap8 (Z.land (wrap16 len) 255) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma lenb1 : forall len, bv_unsigned (wz (Z.shiftr len 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma lenb2 : forall len, bv_unsigned (wz (Z.lxor len 65535)) mod 2^8 = wrap8 (Z.land (wrap16 (Z.lnot len)) 255) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma lenb3 : forall len, bv_unsigned (wz (Z.shiftr (Z.lxor len 65535) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.

Definition nbv (BB BV V : Z) : Z := wrap16 (Z.lor BB (Z.shiftl (wrap16 V) BV)).

Definition sbF_PB (PB : arr) (PD BB BV V l : Z) : arr :=
  if 16 - l <? BV then arr_set (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) else PB.
Definition sbF_PD (PD BV l : Z) : Z := if 16 - l <? BV then PD + 1 + 1 else PD.
Definition sbF_BB (BB BV V l : Z) : Z := if 16 - l <? BV then Z.shiftr (wrap16 V) (16 - BV) else nbv BB BV V.
Definition sbF_BV (BV l : Z) : Z := if 16 - l <? BV then BV + l - 16 else BV + l.

Lemma send_bits_sbF : forall s PB PD BB BV V l,
  send_bits (upd4 s PB PD BB BV) V l = upd4 s (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l).
Proof.
  intros. unfold sbF_PB, sbF_PD, sbF_BB, sbF_BV, nbv.
  destruct (Z.ltb_spec (16 - l) BV) as [C|C].
  - rewrite send_bits_flush_eq by (unfold Buf_size; rewrite TrSmallModel.upd4_bi_valid; exact C).
    unfold sb_nb, Buf_size. rewrite !TrSmallModel.upd4_pending_buf, !TrSmallModel.upd4_pending, !TrSmallModel.upd4_bi_buf, !TrSmallModel.upd4_bi_valid.
    apply TrSmallModel.upd4_upd4.
  - rewrite send_bits_keep_eq by (unfold Buf_size; rewrite TrSmallModel.upd4_bi_valid; lia).
    unfold sb_nb. rewrite !TrSmallModel.upd4_pending_buf, !TrSmallModel.upd4_pending, !TrSmallModel.upd4_bi_buf, !TrSmallModel.upd4_bi_valid.
    apply TrSmallModel.upd4_upd4.
Qed.

Lemma nbv_canon : forall BB BV V, 0 <= BV -> nbv BB BV V mod 2^16 = Z.lor (BB mod 2^16) ((Z.shiftl (V mod 2^16) BV) mod 2^16).
Proof. intros. unfold nbv. rewrite !wrap16_mod, lo16_idem, lo16_lor. reflexivity. Qed.

Lemma or_sllw_lo16 : forall A V k BB, A mod 2^16 = BB mod 2^16 -> 0 <= k < 32 ->
  bv_unsigned (wz (Z.lor A (bv_swrap 32 (Z.shiftl V (k mod 32)) mod 18446744073709551616))) mod 2^16 = nbv BB k V mod 2^16.
Proof.
  intros A V k BB HA Hk. rewrite nbv_canon by lia. rewrite lo16_unsigned_wz, lo16_lor, HA, lo16_mod64, lo16_swrap32.
  rewrite (Z.mod_small k 32) by lia. rewrite lo16_shl by lia. reflexivity.
Qed.

Notation Wem L := [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] (only parsing).

Definition ct_readable (W : list ivl) (m0 : mem) (T : Z) (fc dl : arr) (n : Z) : Prop :=
  forall m', munch W m0 m' -> wmono psegs m0 m' -> mem_inv psegs m' -> forall i, 0 <= i < n ->
     ov_read_bytes psegs m' (wa (T + 4 * i)) 2 = Some (le2 (wz (arr_get fc i)))
  /\ ov_read_bytes psegs m' (wa (T + 4 * i + 2)) 2 = Some (le2 (wz (arr_get dl i))).

Lemma ct_readable_rebase : forall W W' m0 m T fc dl n,
  ct_readable W m0 T fc dl n -> munch W m0 m -> wmono psegs m0 m -> sub_fp W' W -> ct_readable W' m T fc dl n.
Proof.
  intros W W' m0 m T fc dl n H MU WM SUB m' MU' WM' MI i Hi. apply H; [|eapply wmono_trans; eassumption| exact MI| exact Hi].
  eapply munch_trans; [exact MU|]. eapply munch_weaken; [exact SUB| exact MU'].
Qed.

Lemma ct_readable_ro : forall W m0 T fc dl N n, (forall m, mem_inv psegs m -> bytes_at psegs m T (u16s (avct fc dl N))) -> n <= N ->
  ct_readable W m0 T fc dl n.
Proof.
  intros W m0 T fc dl N n HB HN m' _ _ MI i Hi. specialize (HB m' MI). split.
  - apply (Z_tr_rod.u16ro_read m' T (avct fc dl N) (2 * i)); [exact HB| apply avct_nth_fc; lia| lia| f_equal; lia].
  - apply (Z_tr_rod.u16ro_read m' T (avct fc dl N) (2 * i + 1)); [exact HB| apply avct_nth_dl; lia| lia| f_equal; lia].
Qed.

Lemma ct_readable_rw : forall W m0 T fc dl N n, u16arr psegs m0 T (avct fc dl N) -> 0 <= N -> n <= N ->
  disjoint_from W T (4 * N) -> ct_readable W m0 T fc dl n.
Proof.
  intros W m0 T fc dl N n ARR H0 HN D m' MU WM _ i Hi.
  assert (ARR' : u16arr psegs m' T (avct fc dl N)).
  { eapply u16arr_transport; [exact ARR| exact MU| exact WM|]. rewrite avct_length. replace (2 * Z.of_nat (Z.to_nat (2 * N))) with (4 * N) by lia. exact D. }
  split.
  - apply (u16arr_read psegs m' T (avct fc dl N) (2 * i)); [exact ARR'| apply avct_nth_fc; lia| lia| f_equal; lia].
  - apply (u16arr_read psegs m' T (avct fc dl N) (2 * i + 1)); [exact ARR'| apply avct_nth_dl; lia| lia| f_equal; lia].
Qed.

Tactic Notation "sb_or" ident(w) ident(LO) constr(BB) tactic3(HA) :=
  match goal with
  | |- context [wz (Z.lor ?a (bv_swrap 32 (Z.shiftl ?V (?k mod 32)) mod 18446744073709551616))] =>
      let Ew := fresh "Ew" in
      remember (wz (Z.lor a (bv_swrap 32 (Z.shiftl V (k mod 32)) mod 18446744073709551616))) as w eqn:Ew;
      assert (LO : bv_unsigned w mod 2^16 = nbv BB k V mod 2^16) by (rewrite Ew; apply or_sllw_lo16; [HA | lia]);
      clear Ew
  end.

Ltac sbf_b0 L Gp PB PD nb LO :=
  repeat zs;
  pb_store Gp PB 65536 (dl_Ab L) PD (wrap8 (Z.land nb 255)) ltac:(apply lo8_wrap8_land; exact LO).
Ltac sbf_b1 L Gp GD PB PD nb LO :=
  repeat zs; rd_c2 GD 55%nat 1; zs; repeat zs;
  pb_store Gp (arr_set PB PD (wrap8 (Z.land nb 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)) ltac:(apply hi8_lo16; exact LO).

Lemma srlw_val16 : forall V k, 0 <= V < 2^16 -> 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 V) (k mod 32)) = Z.shiftr (wrap16 V) k.
Proof.
  intros V k HV Hk. rewrite <- (srlw_val V k Hk). unfold wrap16.
  replace (Z.land V 65535) with V; [reflexivity|].
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. symmetry. apply Z.mod_small. exact HV.
Qed.

Lemma srliw7 : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 7) = Z.shiftr x 7.
Proof.
  intros x Hx. assert (E : bv_wrap 32 x = x) by (apply bv_wrap_small; unfold bv_modulus; cbn; lia). rewrite E.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128.
  pose proof (Z.div_pos x 128 ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound x 128 x ltac:(lia) ltac:(lia)). lia.
Qed.

Ltac state_eq tac := f_equal; unfold mkR; repeat f_equal; tac.
