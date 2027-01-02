(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/BoundFw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz FillWinModel RefDeflSafeLW.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BoundFw () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_block_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_match_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_windowC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface8arr_blitC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_windowK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_match_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_block_startC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_insertI47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z7BoundFw3fwTC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_prevC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_insertC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz?slide_hash_loopC56Stdlib6ZArith6BinInt1Z6to_natC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<ds_hash_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_headC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_sizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_prevK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap64C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;cs_total_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cs_next_inC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<FillWinModel8fw_slideC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z7BoundFw3INSC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4bool01C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6ltb_ltK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega=RingMicromega3Op201C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init9Datatypes4bool02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition fwT (s : deflate_state) : Z := wrap64 (cs_total_in (ds_strm s) - cs_next_in (ds_strm s)).

Lemma wrap64_sub_wrap64_l : forall a b, wrap64 (wrap64 a - b) = wrap64 (a - b).
Proof. intros a b. rewrite !wrap64_mod. apply Zminus_mod_idemp_l. Qed.

Lemma fwT_read_buf : forall s dst n, fwT (fst (read_buf s dst n)) = fwT s.
Proof.
  intros s dst n. unfold read_buf. cbv beta iota zeta. dsred.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [reflexivity|].
  destruct dst; dsred; (destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]); unfold fwT, cs_emit; dsred;
    rewrite wrap64_sub_wrap64_l; f_equal; lia.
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
Proof. ltac2:(KReplay.run1 (kr_t_BoundFw ()) [] "p%1p'2g0000S10g001US11Q11g0023g002PS12g0041S13g005VS14g0078S15g008]S16f2g00:=S17Q11g00;US18f2O1g00=4S19Q18f2O1f1g00=RS1:g00>hS1;f1f0O2O1O6O2S1<Q1:Q1;g00?ES1=Q1<O1f1O2O1O2S1>Q1;Q12Q1>O1f1O2O2S1?Q1;g00@iS1@Q1?O1f1O2O2S1AO1g00BMQ1AO1O2g00ClS1BQ1Bg00DLS1CQ11g00DfS1Dg00F:S1Eg00GXS1FQ1BQ10f0g00I6S1GQ13Q14Q15Q16f4Q17Q11Q18f4O1Q19Q18f4O1f3Q1:Q1;f3f2O2O1O6O2S1HQ1:Q1;Q1=Q1HO1f3O2O1O2S1IQ1;Q12Q1IO1f3O2O2S1JQ1;Q1@Q1JO1f3O2O2S1KQ12Q1KO1O2Q1Kn0100000020101S1Lg00JVS1Mg00L8S1Ng00LXS1OQ1LO1S1PO1g00N:S1QQ1LO1Q1Pg00OWS1RQ1LO1S1SO4O2S1TQ1MQ1NQ1SO1g00Q6S1UQ1TO1Q1SQ1SO4O2O1Q1Df4O1O3f0g00RSQ11g00RmS1VQ1;g00TCS1Wg00UdS1Xf3O1O1g00WAS1YQ1Xf3O1O1O2O1S1ZO2S1[Q1CQ11Q1VQ1;Q1WQ1XQ1EQ1FQ1GQ13Q14Q15Q16f3Q17Q11Q18f3O1Q19Q18f3O1f2Q1:Q1;f2f1O2O1O6O2S1\Q1:Q1;Q1=Q1\O1f2O2O1O2S1]Q1;Q12Q1]O1f2O2O2S1^Q1;Q1@Q1^O1f2O2O2S1_Q12Q1_O1O2S1`Q1MQ1NQ1OQ1`O1S1aO1Q1QQ1`O1Q1aQ1RQ1`O1S1bO4O2S1cQ1MQ1NQ1bO1Q1UQ1cO1Q1bQ1bO4O2S1dO1S1eO1Q1YQ1eO1O2O1Q1ZO3eQ1CQ11Q1DQ1dO1Q1Df3O1O3eQ1[Q1CQ11Q1VQ1;Q1WQ1XQ1EQ1FQ1_Q1MQ1NQ1OQ1_O1S1fO1Q1QQ1_O1Q1fQ1RQ1_O1S1gO4O2S1hQ1MQ1NQ1gO1Q1UQ1hO1Q1gQ1gO4O2S1iO1S1jO1Q1YQ1jO1O2O1Q1ZO3eQ1CQ11Q1DQ1iO1Q1Df3O1O3ei201bn0112001020101pB2120Q1CQ11Q1Dg00Xaf2f1f0O3O1Q1Df2O1O3ei214morepB0121i222wspB0122i231spB0123o").
Qed.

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
  ltac2:(KReplay.run1 (kr_t_BoundFw ()) [] "p%1p%2p'2g0000S10g001US11Q11g00DLS12Q11g00Z?S13f2O1g00=4S14O3g00[SS15f2g002PS16f3O1O2g0023S17Q16g0041S18g005VS19g0078S1:g008]S1;f4g00:=S1<Q11g00;US1=f4O1Q14Q1=f4O1f3g00=RS1>g00>hS1?f3f2O2O1O6O2S1@Q1>Q1?g00?ES1AQ1@O1f3O2O1O2S1BQ1?Q16Q1BO1f3O2O2S1CQ1?g00@iS1DQ1CO1f3O2O2S1EO1g00BMS1FQ1EO1O2g00ClS1Gg00RSS1HQ1Gf0O2Q12Q1GQ17Q16Q18Q19Q1:Q1;f5Q1<Q11Q1=f5O1Q14Q1=f5O1f4Q1>Q1?f4f3O2O1O6O2S1IQ1>Q1?Q1AQ1IO1f4O2O1O2S1JQ1?Q16Q1JO1f4O2O2S1KQ1?Q1DQ1KO1f4O2O2S1LO1Q1FQ1LO1O2f0O3Q1GQ12Q1GQ17Q16Q18Q19Q1:Q1;f7Q1<Q11Q1=f7O1Q14Q1=f7O1f6Q1>Q1?f6f5O2O1O6O2S1MQ1>Q1?Q1AQ1MO1f6O2O1O2S1NQ1?Q16Q1NO1f6O2O2S1OQ1?Q1DQ1OO1f6O2O2S1PO1S1QQ1FQ1PO1O2f0O3Q12Q11Q1Fg00F:S1Rg00GXS1SQ1GQ10f1g00I6S1TQ18Q19Q1:Q1;f8Q1<Q11Q1=f8O1Q14Q1=f8O1f7Q1>Q1?f7f6O2O1O6O2S1UQ1>Q1?Q1AQ1UO1f7O2O1O2S1VQ1?Q16Q1VO1f7O2O2S1WQ1?Q1DQ1WO1f7O2O2S1XQ16Q1XO1O2Q1Xn0100000020101S1Yg00JVS1Zg00L8S1[g00LXS1\Q1YO1S1]O1g00N:S1^Q1YO1Q1]g00OWS1_Q1YO1S1`O4O2S1aQ1ZQ1[Q1`O1g00Q6S1bQ1aO1Q1`Q1`O4O2O1Q14O3i201EpB1120f1Q12Q1GQ17Q16Q18Q19Q1:Q1;f6Q1<Q11Q1=f6O1Q14Q1=f6O1f5Q1>Q1?f5f4O2O1O6O2S1cQ1>Q1?Q1AQ1cO1f5O2O1O2S1dQ1?Q16Q1dO1f5O2O2S1eQ1?Q1DQ1eO1f5O2O2S1fO1Q1FQ1fO1O2S1gg00[oS1hO3g00\OQ11Q1Ff7O1Q11Q12Q1GQ17Q1?Q16f8O1f7O2f0O2Q1hO3i211zpB0121f0Q14f4O6Q12Q1GQ17Q1?Q16f7O1f6O2Q14O2Q1hO3Q11Q11g00\kQ12Q1GQ17f1f0O2Q1hO3g00]FS1if2f1O2pB1000S1jQ1if1f0O2Q12Q1GQ17f2f1O2Q1hO3S1kpB1000Q1kQ1if3f2O2pB1000g00]bf1f0O2f1n2001000000120000000i221mpB0122i231npB0123Q11Q11Q1jpB1122pB1123f0Q1?Q16f9O1f8O2S1lQ14f1O3Q1iQ1lQ14O2Q11Q11g00^Bg00^bS1mO1g00_NQ1mO1g00_nQ11g00`LQ11f2O2f1g00`jQ11O1O4g00aHQ11O1g00afS1ng00bJS1oQ11O1g00c5S1pg00cTS1qQ1qg00d4S1rg00dTS1sQ1oQ11O1Q1pQ1qQ1qQ1rg00e8S1tQ11g00ecQ11g00fFS1uQ11g00fiS1vO2S1wQ1uQ11g00gNQ1vO1O2S1xO3S1yg00h3g00hZQ11Q14O2S1zO4g00i=S1{O7g00i]S1|Q1qO1Q1nQ1oQ11O1Q1pQ1qQ1qQ1rQ1sQ1oQ11O1Q1pQ1qQ1qQ1rQ1tQ11Q1xg00j?Q1wO4Q1{O7Q1|Q1qO1Q1sQ1oQ11O1Q1pQ1qQ1qQ1rQ1tQ11Q1yg00jfQ1zO4Q1{O7O8O8g00kMQ1oQ11O1Q1rO2g00kof0f2Q1HQ1GQ1hO2Q12Q1Gg00laf0f2O2Q1hO3dg00mMQ11Q14f1O3O4i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127i284__x2pB0128Q11Q11Q1iQ1?f0f1O2Q14O2Q15f2f1O2Q12Q11Q1?f2f3O2Q14O3pB1000pB1000pB1127pB1128f0f:Q16f;O1f1f7O4i297__arithpB2129pB2120i2:2H0pB212:pB2120Q12Q11Q1FQ1RQ1SQ1TQ1PQ1QO2S1}Q1ZQ1[Q1\Q1}O1S1~O1Q1^Q1}O1Q1~Q1_Q1}O1S20O4O2S21Q1ZQ1[Q20O1Q1bQ21O1Q20Q20O4O2O1Q14O3epB0120Q12Q1GQ1gg00mlO3f4Q12Q11Q1FQ1RQ1SQ1PQ1ZQ1[Q1\Q1PO1S22O1Q1^Q1PO1Q22Q1_Q1PO1S23O4O2S24Q1ZQ1[Q23O1Q1bQ24O1Q23Q23O4O2O1Q14O3epB0120i2;1bn0112;01020101f0O1pB2120pB212;Q12Q11Q1Fg00Xaf4f3f2O3S25O1Q14O3eQ12Q11Q13Q25O1Q14O3ei2<2HspB012<i2=1HpB012=i2>4morepB012>i2?2wspB012?i2@1spB012@o").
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
