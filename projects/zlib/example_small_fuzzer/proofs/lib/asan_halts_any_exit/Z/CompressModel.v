(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/CompressModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 3 of its 83 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Export TreesTab.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_CompressModel () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;sym_buf_getK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z6shiftlK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees9send_bitsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC47Corelib4Init9Datatypes4negbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=extra_dbits_aC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState6d_codeC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=extra_lbits_aC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=length_code_aC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8LITERALSC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=base_length_aC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap32C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;base_dist_aC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel7sbs_runI47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes4list01C47Corelib4Init9Datatypes3appK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5TreesBcompress_block_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=CompressModel9sym_calls".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.






Definition sym_d0 (s : deflate_state) (sx : Z) : Z := Z.land (sym_buf_get s sx) 255.
Definition sym_d1 (s : deflate_state) (sx : Z) : Z := Z.land (sym_buf_get s (sx + 1)) 255.
Definition sym_lc (s : deflate_state) (sx : Z) : Z := sym_buf_get s (sx + 1 + 1).
Definition sym_dist (s : deflate_state) (sx : Z) : Z := sym_d0 s sx + Z.shiftl (sym_d1 s sx) 8.

Definition sym_calls (s : deflate_state) (lfc ldl dfc ddl : arr) (sx : Z) : list (Z * Z) :=
  let dist := sym_dist s sx in
  let lc := sym_lc s sx in
  if dist =? 0 then [(arr_get lfc lc, arr_get ldl lc)]
  else
    let code := arr_get length_code_a lc in
    let extra := arr_get extra_lbits_a code in
    let dist' := dist - 1 in
    let dcode := d_code dist' in
    let dextra := arr_get extra_dbits_a dcode in
    [(arr_get lfc (code + LITERALS + 1), arr_get ldl (code + LITERALS + 1))]
    ++ (if negb (extra =? 0) then [(lc - arr_get base_length_a code, extra)] else [])
    ++ [(arr_get dfc dcode, arr_get ddl dcode)]
    ++ (if negb (dextra =? 0) then [(wrap32 (dist' - arr_get base_dist_a dcode), dextra)] else []).

Lemma compress_block_sym_eq : forall s lfc ldl dfc ddl sx,
  compress_block_sym s lfc ldl dfc ddl sx = (sbs_run s (sym_calls s lfc ldl dfc ddl sx), sx + 1 + 1 + 1).
Proof.
  ltac2:(KReplay.run1 (kr_t_CompressModel ()) [] "p%1p%2p'2g0000S10g001TS11Q11Q11Q11g002fS12g003DS13g003aS14g004>S15g004\S16f5f0O2g006<S17g006ZS18Q18Q18Q18Q18Q18Q18g007?S19O1O1O1O1O1O1O1O1S1:O2g007dS1;Q15Q16f5Q14f0Q17Q19O1O2S1<O2Q1:O2Q17g008DS1=Q1=Q1=Q19O1O1O1O1S1>O2O2S1?g008iS1@O2S1Ag009GS1BQ1Bg009gS1Cg00:AS1DQ10Q12O2S1EQ1BQ1Ef0g00:aS1FQ10Q12g00;AS1Gf7g00<XS1HQ12f6Q16f7Q14Q14f2Q17Q19O1O2S1IQ17Q19O1O2S1JO2S1KO3S1LQ1HQ12f5Q1KO3S1MO3Q14Q1JQ17Q19O1O2S1NO4Q1FQ10Q12Q1BQ10g00=nS1OQ13Q1HQ12g00>LS1Pg00?nS1Qg00AIS1RQ14Q15Q16f7f2O2Q1:O2Q1;Q15Q16f7Q1IO2Q1:O2Q1>O2O2Q17Q19O1O2S1SO1S1TO3S1UQ1@O2O1S1VQ1GQ1GQ1BQ10Q1OQ13Q1HQ12g00AfS1WQ1HQ12g00CHS1XQ1KO3S1YO3S1ZQ1@O2O1S1[Q1GQ1Gf7Q1HQ12f6Q14Q14Q1Yg00DjS1\O2Q17Q19O1O2S1]O3S1^Q1HQ12f5Q1]O3S1_O3S1`Q1RQ1KQ1HQ12g00FGS1aQ1YO3O2S1bQ1ZO3Q1`n0100000020100Q1HQ12f4Q1TO3S1cQ1HQ12f3Q1TO3S1dO3S1eg00GiS1fQ1RQ1SQ1HQ12g00I>S1gQ1TO3O2O1S1hQ1UO3Q1en0100000020101Q1NO4n0100000020001Q1FQ10Q12g00J^S1if7Q1Bg00L7Q1DQ12Q12O2S1jO1S1kf0g00LWS1lQ1jQ1FQ12Q12Q1LQ1MO4g00M7Q1jO1S1mO3g00MWS1nQ1jQ1lQ1jQ1FQ12Q12Q1^Q1_O4Q1mO3Q1nQ1jQ1BQ1kQ1[Q1lQ1jQ1FQ12Q12Q1bQ1ZO4Q1mO3Q1mn0100000020100Q1nQ1jQ1lQ1jQ1FQ12Q12Q1cQ1dO4Q1mO3Q1BQ1kQ1VQ1lQ1jQ1FQ12Q12Q1hQ1UO4Q1mO3Q1mn0100000020100O3O3O3n0100000020001O2Q1NO4O3f0g00N4S1oQ1EQ1FQ10Q12Q1if6Q1lQ1jQ1FQ12Q12Q1HQ12f5Q16f6Q14Q14f1Q17Q19O1O2Q17Q19O1O2S1pO2S1qO3Q1HQ12f4Q1qO3O4Q1mO3O2Q14Q1pQ17Q19O1O2O4O2Q1OQ13Q1HQ12Q1WQ1HQ12Q1XQ1qO3O3Q1@O2O1Q1BQ1BQ1CQ1EQ1FQ10Q12Q1BQ10Q1OQ13Q1HQ12Q1PQ1QQ1RQ14Q15Q16f8f3O2Q1:O2Q1;Q15Q16f8Q14f3Q17Q19O1O2S1rO2Q1:O2Q1>O2O2Q17Q19O1O2S1sO1S1tO3S1uQ1@O2O1S1vQ1GQ1GQ1BQ10f0Q1GQ1Gf8Q1HQ12f7Q14Q14Q1HQ12Q1XQ16f8Q14Q1rQ17Q19O1O2S1wO2S1xO3S1yQ1\O2Q17Q19O1O2S1zO3S1{Q1HQ12f6Q1zO3S1|O3S1}Q1RQ1xQ1HQ12Q1aQ1yO3O2S1~Q1HQ12Q1WQ1yO3S20O3Q1}n0100000020100Q1HQ12f5Q1tO3S21Q1HQ12f4Q1tO3S22O3S23Q1fQ1RQ1sQ1HQ12Q1gQ1tO3O2O1S24Q1uO3Q23n0100000020101Q14Q1wQ17Q19O1O2S25O4Q1FQ10Q12Q1if8Q1nQ1jQ1lQ1jQ1FQ12Q12Q1{Q1|O4Q1mO3S26Q1nQ1jQ1BQ1kf0Q1lQ1jQ1FQ12Q12Q1~Q20O4Q1mO3S27Q1mn0100000020100Q1nQ1jQ1lQ1jQ1FQ12Q12Q21Q22O4Q1mO3S28Q1BQ1kQ1vQ1lQ1jQ1FQ12Q12Q24Q1uO4Q1mO3S29Q1mn0100000020100O3O3O3O2Q25O4O3f0Q1VQ1BQ1BQ1CQ1EQ1FQ10Q12Q1BQ10f0Q1GQ1GQ1GQ1Gf9Q1HQ12f8Q14Q14Q1HQ12Q1XQ16f9Q14Q14f4Q17Q19O1O2S2:Q17Q19O1O2S2;O2S2<O3S2=Q1\O2Q17Q19O1O2S2>O3S2?Q1HQ12f7Q2>O3S2@O3S2AQ1RQ2<Q1HQ12Q1aQ2=O3O2S2BQ1HQ12Q1WQ2=O3S2CO3Q1HQ12f6Q1QQ1RQ14Q15Q16f9f4O2Q1:O2Q1;Q15Q16f9Q2:O2Q1:O2Q1>O2O2Q17Q19O1O2S2DO1S2EO3S2FQ1HQ12f5Q2EO3S2GO3S2HQ1fQ1RQ2DQ1HQ12Q1gQ2EO3O2O1S2IQ1HQ12Q1PQ2EO3S2JO3Q2Hn0100000020101Q14Q2;Q17Q19O1O2S2KO4Q1FQ10Q12Q1if9Q1nQ1jQ1lQ1jQ1FQ12Q12Q2?Q2@O4Q1mO3S2LQ1nQ1jQ1lQ1jQ1FQ12Q12Q2BQ2CO4Q1mO3Q1nQ1jQ1lQ1jQ1FQ12Q12Q2FQ2GO4Q1mO3Q1BQ1kf0Q1lQ1jQ1FQ12Q12Q2IQ2JO4Q1mO3Q1mn0100000020100O3S2MO3O3O2Q2KO4O3f0Q1oQ1EQ1FQ10Q12Q1if8Q1nQ1jQ26Q1nQ1jQ27Q1nQ1jQ28Q29O3S2NO3O3O2Q25O4O2Q1oQ1EQ1FQ10Q12Q1if8Q1nQ1jQ26Q1nQ1jQ27Q1nQ1jQ28Q1mO3S2OO3O3O2Q25O4O2i201bn0112001020101pB2120Q1VQ1BQ1BQ1CQ1EQ1FQ10Q12Q1BQ10f0Q1GQ1GQ2AQ2FQ2GO3S2PQ2IQ2JO3Q2Pn0100000020101Q2KO4Q1FQ10Q12Q1if9Q1nQ1jQ2LQ1nQ1jQ1mQ2MO3O3O2Q2KO4O3f0Q1oQ1EQ1FQ10Q12Q1if8Q1nQ1jQ26Q1nQ1jQ1mQ2NO3O3O2Q25O4O2Q1oQ1EQ1FQ10Q12Q1if8Q1nQ1jQ26Q1nQ1jQ1mQ2OO3O3O2Q25O4O2n0112001020101pB2120n0112001020101pB2120n0112001020101pB2120Q1CQ1EQ1BQ1EQ1AQ1FQ10Q12Q1Gf5Q1HQ12f4Q16f5Q14Q1<Q17Q19O1O2S2QO2S2RO3S2SQ1HQ12f3Q2RO3S2TO3Q14Q2QQ17Q19O1O2S2UO4Q1FQ10Q12Q1BQ10Q1OQ13Q1HQ12Q1PQ1QQ1RQ1?Q17Q19O1O2S2VO1S2WO3S2XQ1@O2O1S2YQ1GQ1GQ1BQ10Q1OQ13Q1HQ12Q1WQ1HQ12Q1XQ2RO3S2ZO3S2[Q1@O2O1S2\Q1GQ1Gf5Q1HQ12f4Q14Q14Q2ZQ1\O2Q17Q19O1O2S2]O3S2^Q1HQ12f3Q2]O3S2_O3S2`Q1RQ2RQ1HQ12Q1aQ2ZO3O2S2aQ2[O3Q2`n0100000020100Q1HQ12f2Q2WO3S2bQ1HQ12f1Q2WO3S2cO3S2dQ1fQ1RQ2VQ1HQ12Q1gQ2WO3O2O1S2eQ2XO3Q2dn0100000020101Q2UO4n0100000020001Q1FQ10Q12Q1if5Q1BQ1kQ1AQ1lQ1jQ1FQ12Q12Q2SQ2TO4Q1mO3Q1nQ1jQ1lQ1jQ1FQ12Q12Q2^Q2_O4Q1mO3Q1nQ1jQ1BQ1kQ2\Q1lQ1jQ1FQ12Q12Q2aQ2[O4Q1mO3Q1mn0100000020100Q1nQ1jQ1lQ1jQ1FQ12Q12Q2bQ2cO4Q1mO3Q1BQ1kQ2YQ1lQ1jQ1FQ12Q12Q2eQ2XO4Q1mO3Q1mn0100000020100O3O3O3n0100000020001O2Q2UO4O3eQ1CQ1Eg00NNf5f4f3f2f1f0O6Q1FQ10Q12Q1if5g00Onf5f4f3f2f1f0O6O2Q2UO4O3ei212sxpB0121i223ddlpB0122i233dfcpB0123i243ldlpB0124i253lfcpB0125i261spB0126o").
Qed.

Lemma cb_loop_S : forall f s lfc ldl dfc ddl sx,
  compress_block_loop (S f) s lfc ldl dfc ddl sx =
    let s' := sbs_run s (sym_calls s lfc ldl dfc ddl sx) in
    let sx' := sx + 1 + 1 + 1 in
    if sx' <? ds_sym_next s' then compress_block_loop f s' lfc ldl dfc ddl sx' else s'.
Proof. intros. cbn [compress_block_loop]. rewrite compress_block_sym_eq. reflexivity. Qed.

Lemma cb_loop_0 : forall s lfc ldl dfc ddl sx, compress_block_loop 0 s lfc ldl dfc ddl sx = s.
Proof. reflexivity. Qed.


Lemma sbs_sym_next : forall cs s, ds_sym_next (sbs_run s cs) = ds_sym_next s.
Proof.
  induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH.
  rewrite send_bits_shape. reflexivity.
Qed.
Lemma sbs_lit_bufsize : forall cs s, ds_lit_bufsize (sbs_run s cs) = ds_lit_bufsize s.
Proof.
  induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH.
  rewrite send_bits_shape. reflexivity.
Qed.






Definition PBB (s : deflate_state) : Prop :=
  forall i, 0 <= i < arr_len (ds_pending_buf s) -> 0 <= arr_get (ds_pending_buf s) i < 256.


Definition sym_ok (PBL : Z) (s : deflate_state) (lfc ldl dfc ddl : arr) (sx : Z) : Prop :=
  0 <= sx /\ ds_lit_bufsize s + sx + 1 + 1 + 1 <= PBL
  /\ (sym_dist s sx <> 0 -> sym_dist s sx - 1 < 32768)
  /\ sbs_ok PBL s (sym_calls s lfc ldl dfc ddl sx).

Fixpoint cb_ok (PBL : Z) (fuel : nat) (s : deflate_state) (lfc ldl dfc ddl : arr) (sx : Z) : Prop :=
  match fuel with
  | O => True
  | S f =>
      sym_ok PBL s lfc ldl dfc ddl sx
      /\ (let s' := sbs_run s (sym_calls s lfc ldl dfc ddl sx) in
          let sx' := sx + 1 + 1 + 1 in
          if sx' <? ds_sym_next s' then cb_ok PBL f s' lfc ldl dfc ddl sx' else True)
  end.


Definition compress_block_ok (PBL : Z) (s : deflate_state) (lfc ldl dfc ddl : arr) : Prop :=
  BINV PBL s /\ PBB s
  /\ (ds_sym_next s <> 0 -> cb_ok PBL (Z.to_nat (ds_sym_next s)) s lfc ldl dfc ddl 0)
  /\ (let s1 := if negb (ds_sym_next s =? 0)
                then compress_block_loop (Z.to_nat (ds_sym_next s)) s lfc ldl dfc ddl 0 else s in
      sbs_ok PBL s1 [(arr_get lfc END_BLOCK, arr_get ldl END_BLOCK)]).
