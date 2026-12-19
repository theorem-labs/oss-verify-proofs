(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefCompressBlk1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 185 lines of code is new or changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)



From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Require OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefCompressBlk1 () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefCompressBlk14Walk4PUREI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z=CompressModel3PBBC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel4BINVI99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7tree_id00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7tree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState7tree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_lit_bufsizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_sym_nextC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_lenC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState>ds_pending_bufC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel7sb_roomC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5Trees9send_bitsK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState8Buf_sizeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;ds_bi_validI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:set_bi_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState;set_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState?set_pending_bufC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface6wrap16C56Stdlib6ZArith6BinInt1Z3lorC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState9ds_bi_bufC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface5wrap8C56Stdlib6ZArith6BinInt1Z4landK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_inbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface;wrap8_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface;arr_get_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface;arr_len_setC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel>send_bits_BINVC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel:sb_tree_fcC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel:sb_tree_dlC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel6sb_pblC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel4upd4C47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel?send_bits_shapeC47Corelib4Init5Logic7and_indC56Stdlib6ZArith6BinInt1Z3pow".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac mlia := Z.to_euclidean_division_equations; lia.


Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.


Ltac tab_range :=
  lazymatch goal with
  | |- 0 <= wb _ _ < _ => apply wb_range
  | |- 0 <= pb _ _ < _ => apply pb_range
  | |- 0 <= arr_get length_code_a _ < _ => apply length_code_bound
  | |- 0 <= arr_get dist_code_a _ < _ => apply dist_code_bound
  | |- 0 <= arr_get extra_lbits_a _ < _ => apply extra_lbits_bound
  | |- 0 <= arr_get base_length_a _ < _ => apply base_length_bound
  | |- 0 <= arr_get extra_dbits_a _ < _ => apply extra_dbits_bound
  | |- 0 <= arr_get base_dist_a _ < _ => apply base_dist_bound
  end.






Definition sym_lens (s : deflate_state) (ldl ddl : arr) (sx : Z) : Prop :=
  let dist := sym_dist s sx in
  let lc := sym_lc s sx in
  if dist =? 0 then 0 <= arr_get ldl lc < 16
  else 0 <= arr_get ldl (arr_get length_code_a lc + LITERALS + 1) < 16
       /\ 0 <= arr_get ddl (d_code (dist - 1)) < 16.

Fixpoint cb_lens (fuel : nat) (s : deflate_state) (lfc ldl dfc ddl : arr) (sx : Z) : Prop :=
  match fuel with
  | O => True
  | S f =>
      sym_lens s ldl ddl sx
      /\ (let s' := sbs_run s (sym_calls s lfc ldl dfc ddl sx) in
          let sx' := sx + 1 + 1 + 1 in
          if sx' <? ds_sym_next s' then cb_lens f s' lfc ldl dfc ddl sx' else True)
  end.


Definition compress_lens_ok (s : deflate_state) (lfc ldl dfc ddl : arr) : Prop :=
  (ds_sym_next s <> 0 -> cb_lens (Z.to_nat (ds_sym_next s)) s lfc ldl dfc ddl 0)
  /\ 0 <= arr_get ldl END_BLOCK < 16.


Lemma cb_lens_static : forall f s sx, cb_lens f s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl sx.
Proof.
  induction f as [|f IH]; intros s sx; [exact I|]. cbn [cb_lens]. split.
  - unfold sym_lens. destruct (sym_dist s sx =? 0).
    + pose proof (static_ltree_dl_bound (sym_lc s sx)). lia.
    + pose proof (static_ltree_dl_bound (arr_get length_code_a (sym_lc s sx) + LITERALS + 1)).
      pose proof (static_dtree_dl_bound (d_code (sym_dist s sx - 1))). lia.
  - cbv zeta. destruct (_ <? _); [apply IH | exact I].
Qed.

Lemma compress_lens_ok_static : forall s, compress_lens_ok s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl.
Proof.
  intros s. split; [intros _; apply cb_lens_static|].
  pose proof (static_ltree_dl_bound END_BLOCK). lia.
Qed.

Section Walk.
Variable F : franges.
Variable S : Z.
Variable p : ds_ptrs.
Variable PBL : Z.
Variable ds : deflate_state.
Variable sp : Z.
Variable LT : Z.
Variable DT : Z.
Variable lfc : arr.
Variable ldl : arr.
Variable dfc : arr.
Variable ddl : arr.
Local Notation PB := (p_pending_buf p).
Local Notation LB := (ds_lit_bufsize ds).
Local Notation sn := (ds_sym_next ds).
Hypothesis Hok : compress_block_ok PBL ds lfc ldl dfc ddl.
Hypothesis Hlfc : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 65536.
Hypothesis Hdfc : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 65536.

Hypothesis Hlens : compress_lens_ok ds lfc ldl dfc ddl.
Hypothesis HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63.
Hypothesis HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63.

Hypothesis Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31.
Hypothesis HLBr : 0 <= LB < 2 ^ 32.
Hypothesis HPBL : 0 < PBL.






Definition PURE (s : deflate_state) : Prop :=
  PBB s /\ BINV PBL s
  /\ (forall t, tree_fc s t = tree_fc ds t) /\ (forall t, tree_dl s t = tree_dl ds t)
  /\ ds_lit_bufsize s = LB /\ ds_sym_next s = sn /\ arr_len (ds_pending_buf s) = PBL.


Definition GI : franges := [(S, 5952); (PB, PBL)].


Lemma PURE_send : forall s v l, PURE s -> 0 <= l <= 16 -> sb_room PBL s l -> PURE (send_bits s v l).
Proof.
  ltac2:(KReplay.run1 (kr_t_RefCompressBlk1 ()) [] "p%1p%2p%3p'2g0000S10g001TS11Q11g0022S12f2O1g003SS13g003nS14f3O1Q13g005GS15p,3PBLf3O2Q13g006]S16g008;S17g008US18g009gS19f4f0O2Q19p,2dsf0O2S1:O3i201tpB1120Q13Q16Q17Q18g00;CS1;f4f0O2Q1;p,2dsf0O2S1<O3pB1120Q13Q17Q11g00<_S1=f3O1Q1=p,2dsO1O3Q13Q17Q11g00>BS1>f3O1Q1>p,2dsO1O3Q17Q11g00?bS1?Q11g00A8S1@f3O1O2p,3PBLO3O2O2O2O2O2Q13g00B[S1Ag00C7S1Bf2O2Q1Af2g00CUS1Cg00D3S1DQ1DQ1DQ1Dg00DXS1EO1O1O1S1FO1S1GO1S1HO2O2g00E=S1Ip,3PBLf5f3O3Q12g00FVS1Jf6f5f4O3O1pB1000pB1000f0Q14f5O1Q13Q15p,3PBLf6O2Q13Q16Q17Q18Q19f7f0O2Q1:O3pB1120Q13Q16Q17Q18Q1;f7f0O2Q1<O3pB1120Q13Q17Q11Q1=f6O1Q1=p,2dsO1O3Q13Q17Q11Q1>f6O1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@f6O1O2p,3PBLO3O2O2O2O2O2Q13Q15p,3PBLf7O2Q13Q16Q17Q18Q19f8f0O2Q1:O3pB1120Q13Q16Q17Q18Q1;f8f0O2Q1<O3pB1120Q13Q17Q11Q1=f7O1Q1=p,2dsO1O3Q13Q17Q11Q1>f7O1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@f7O1O2p,3PBLO3O2O2O2O2Q13Q1AQ1Bf6O2Q1Af6Q1HO2O2Q1Ip,3PBLf9f7O3Q12Q1Jf:f9f8O3O1pB1000pB1000f0Q15p,3PBLf9O2Q13Q16Q17Q18Q19f;f0O2Q1:O3pB1120Q13Q16Q17Q18Q1;f;f0O2Q1<O3pB1120Q13Q17Q11Q1=f:O1Q1=p,2dsO1O3Q13Q17Q11Q1>f:O1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@f:O1O2p,3PBLO3O2O2O2O2Q13Q16Q17Q18Q19f<f0O2Q1:O3pB1120Q13Q16Q17Q18Q1;f<f0O2Q1<O3pB1120Q13Q17Q11Q1=f;O1Q1=p,2dsO1O3Q13Q17Q11Q1>f;O1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@f;O1O2p,3PBLO3O2O2O2Q13Q1AQ1Bf:O2Q1Af:Q1HO2O2Q1Ip,3PBLf=f;O3Q12Q1Jf>f=f<O3O1pB1000pB1000f0Q16Q17Q18Q19f>f0O2Q1:O3pB1120Q13Q16Q17Q18Q1;f?f0O2Q1<O3pB1120Q13Q17Q11Q1=f>O1Q1=p,2dsO1O3Q13Q17Q11Q1>f>O1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@f>O1O2p,3PBLO3O2O2O2Q13Q16Q17Q18Q1;f@f0O2Q1<O3pB1120Q13Q17Q11Q1=f?O1Q1=p,2dsO1O3Q13Q17Q11Q1>f?O1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@f?O1O2p,3PBLO3O2O2Q13Q1AQ1Bf>O2Q1Af>Q1HO2O2Q1Ip,3PBLfAf?O3Q12Q1JfBfAf@O3O1pB1000pB1000f0Q16Q17Q18Q1;fBf0O2Q1<O3pB1120Q13Q17Q11Q1=fBO1Q1=p,2dsO1O3Q13Q17Q11Q1>fBO1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@fBO1O2p,3PBLO3O2O2Q13Q17Q11Q1=fCO1Q1=p,2dsO1O3Q13Q17Q11Q1>fCO1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@fCO1O2p,3PBLO3O2Q13Q1AQ1BfBO2Q1AfBQ1HO2O2Q1Ip,3PBLfEfCO3Q12Q1JfFfEfDO3O1pB1000pB1000f0Q17Q11Q1=fEO1Q1=p,2dsO1O3Q13Q17Q11Q1>fFO1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@fFO1O2p,3PBLO3O2Q13Q17Q11Q1>fGO1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@fGO1O2p,3PBLO3Q13Q1AQ1BfFO2Q1AfFQ1HO2O2Q1Ip,3PBLfIfGO3Q12Q1JfJfIfHO3O1pB1000pB1000f0Q17Q11Q1>fIO1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@fJO1O2p,3PBLO3Q13Q1AQ1BfIO2Q1AfIQ1HO2O2Q1Ip,3PBLfLfJO3g00GmS1KQ14Q1JfMfLfKO3S1LO1S1MQ13Q15p,3PBLQ1LO2S1NQ13Q16Q17Q18Q19Q1JfNfMfLO3S1Of0O2S1PQ1:O3pB1120S1QQ13Q16Q17Q18Q1;Q1Of0O2S1RQ1<O3pB1120S1SQ13Q17Q11Q1=Q1LO1Q1=p,2dsO1O3Q13Q17Q11Q1>Q1LO1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@Q1LO1O2S1Tp,3PBLO3O2O2S1UO2S1VO2S1WO2g00HHg00HeS1Xg00IBS1YfKO2g00J_S1ZfMO1O2g00L?S1[Q1[Q11Q13Q1AQ1Bf0O2S1\g00L_S1]f0Q1?Q11Q1@Q1[Q10f1g00M;S1^g00N\S1_g00P;S1`g00Q[S1aQ1`Q1aQ1_fPg00S?S1bg00TTS1cg00U1S1dfPO1g00VOS1eQ1bfOO1Q1ZfPO1O2O2O1S1fO2S1gg00VoS1hQ11Q1@Q1gO1g00XES1iQ1gO1g00YdS1jg00[8S1kQ1dQ1gO1S1lQ1Cg00[VS1mQ1mQ1mQ1mQ1mQ1mQ1mQ1EO1O1O1S1nO1S1oO1S1pO1O1O1S1qO2O1O4O2S1rg00\;S1sQ1iQ1rO1Q1CQ1EO1O2O2S1tQ1hQ11Q1@Q1tO1Q1iQ1tO1Q1jg00\XS1uQ1bQ1lO1Q1CQ1FO1S1vO2O1O4O2S1wQ1sQ1iQ1wO1Q1CQ1EO1O2O2S1xQ1uQ1bfOO1Q1XQ1YQ1ZQ1xO1O2O2O2S1yQ1XQ1sQ1ZQ1yO1fNO2Q1YO2O2S1zQ1^Q1gQ1sQ1ZQ1gO1fNO2O2S1{n0100000020100O1O2O2O2Q13Q1AQ1Bg00]8S1|Q11Q1@Q1[Q10f2Q1^Q1_Q1`Q1aQ1`Q1aQ1_fQQ1bQ1cQ1dfQO1Q1eQ1bfPO1Q1ZfQO1O2O2O1S1}O2S1~Q1hQ11Q1@Q1~O1Q1iQ1~O1Q1jQ1kQ1dQ1~O1S20Q1qO2O1O4O2S21Q1sQ1iQ21O1Q1CQ1EO1O2O2S22Q1hQ11Q1@Q22O1Q1iQ22O1Q1jQ1uQ1bQ20O1Q1vO2O1O4O2S23Q1sQ1iQ23O1Q1CQ1EO1O2O2S24Q1uQ1bfPO1Q1XQ1YQ1ZQ24O1O2O2O2S25Q1XQ1sQ1ZQ25O1fOO2Q1YO2O2Q1^Q1~Q1sQ1ZQ1~O1fOO2O2n0100000020100O1f1O3S26O2Q1]Q26Q1CQ1DQ1DQ1DQ1DQ1GO1S27O1O1O1O1S28O2O2pB1000i211ipB1121f0g00^NS29Q11Q1?Q11Q1hQ11Q1@fNO1Q1ifNO1Q1jQ1kQ1bQ1cQ1dfNO1Q1eQ1bfMO1Q1ZfNO1O2O2O1S2:Q1qO2O1S2;O4S2<O2S2=Q11Q11Q13Q1\Q1]f0f1O2O2Q13Q1AQ1BQ1|Q11Q1hQ11Q1hQ11Q1@fQO1Q1ifQO1Q1jQ1kQ1}Q1qO2O1O4S2>Q1sQ1ifQO1Q1CQ1EO1O2S2?Q1jQ1uQ1bQ1}O1Q1vO2S2@O1S2AO4f1O3S2BO2Q1]Q2BQ28O2O2pB1000pB1121i221zpB0122S2CQ29Q11Q1?Q11Q1@fNO1O2S2DQ2CQ11Q13Q1\Q1]f0Q1?Q11Q1@fOO1O2S2EO2O2Q29Q11Q1[Q11g00^lS2Fg00_JS2GQ1sQ1ifPO1Q1CQ1EO1O2S2Hf1O2g00_gS2IQ11Q1hQ11Q1@fPO1Q1ifPO1Q1jQ1kQ1fQ1qO2O1S2JO4S2KQ2HO3O2S2LQ1jQ1uQ1bQ1fO1Q1vO2O1S2MQ1|Q11Q2Kf1O3S2Nn0100000020000Q11Q13Q1\Q1]f0Q28O2O2pB0122Q29Q11Q1[Q11Q2FQ2GQ1ifPO1f1O2Q2IQ11Q1@fPO1Q1ifPO1O3O2Q2JQ1|Q11Q1@fPO1f1O3n0100000020000Q11Q13Q1AQ1BQ1[Q11Q2FQ2GQ2?f2O2Q2IQ11Q2>Q2?O3O2Q2Af0n0100000020000S2OO2Q1]Q2OQ28O2O2pB0122Q2LQ1[Q1[Q13Q1AQ1BQ1[Q11f0Q1jQ1uQ1bQ1bQ1cQ1dfRO1Q1eQ1bfQO1Q1ZfRO1O2O2O1S2PO1Q1vO2O1Q1[Q11Q2FQ2GQ1ifRO1f3O2Q2IQ11Q1@fRO1Q1ifRO1O3O2Q1jQ1kQ2PQ1qO2S2QO1Q1|Q11Q1@fRO1f3O3n0100000020000n0100000020000S2RO2Q1]Q2RQ28O2O2f0g00a=S2SQ2@O1Q2FQ2GQ1ifQO1f2O2Q2IQ11Q1@fQO1Q1ifQO1O3O2Q1[Q1[Q13Q1AQ1BQ1[Q11f0Q1jQ1kQ1bQ1cQ1dfSO1Q1eQ1bfRO1Q1ZfSO1O2O2O1Q1qO2O1Q1|Q11Q1@fSO1f4O3n0100000020000S2TO2Q1]Q2TQ28O2O2f0Q2SQ2QO1fLf3f2O2i231bn0112301020000pB2123n0112301020001pB2123Q2Ng00bWS2UQ11Q1@fPO1Q1ifPO1f1Q2JO5O6Q1|Q11Q1hQ11Q2KQ2HQ2MO4f1O3Q2UQ11Q2KQ2Hf1Q2MO5O6i242HipB0124pB0121Q2=g00d1S2VQ11Q1@fNO1Q1ifNO1Q2;O4O6Q1?Q11Q1hQ11Q2<Q1sQ1ifNO1Q1CQ1EO1O2S2WQ1jQ1uQ1bQ2:O1Q1vO2O1S2XO4O2Q2VQ11Q2<Q2WQ2XO4O6Q11Q13Q1\Q1]f0Q1?Q11Q1@Q1^Q1_Q1`Q1aQ1`Q1aQ1_fOQ1bQ1cQ1dfOO1Q1eQ1bfNO1Q1ZfOO1O2O2O1O2S2YQ1hQ11Q1@Q2YO1Q1iQ2YO1Q1jQ1kQ1dQ2YO1S2ZQ1qO2O1O4O2S2[Q1sQ1iQ2[O1Q1CQ1EO1O2O2S2\Q1hQ11Q1@Q2\O1Q1iQ2\O1Q1jQ1uQ1bQ2ZO1Q1vO2O1O4O2S2]Q1sQ1iQ2]O1Q1CQ1EO1O2O2S2^Q1uQ1bfNO1Q1XQ1YQ1ZQ2^O1O2O2O2S2_Q1XQ1sQ1ZQ2_O1fMO2Q1YO2O2O1O2O2O2Q13Q1AQ1BQ1|Q11Q1@Q1zO1f1O3S2`O2Q1]Q2`Q28O2O2pB1000pB1121efHQ11Q13Q1\Q1]f0Q1?Q11Q1@Q1^Q2YQ1sQ1ZQ2YO1fMO2O2O1O2O2O2Q13Q1AQ1BQ1|Q11Q1@Q1{O1f1O3S2aO2Q1]Q2aQ28O2O2pB1000pB1121en0112301020101pB2123Q11Q13Q1\Q1]f0Q1?Q11Q1@Q1OO1S2bO2O2O2Q13Q1AQ1BQ1|Q11Q1@Q1JfOfNfMO3S2cO1S2df1O3S2eO2Q1]Q2eQ28O2O2pB1000pB1121eQ1MeQ1KQ1NQ1Wg00eKp,3PBLfMfLfKfCf1f0O7Q1KQ1QQ1VQ16Q29Q18Q19fNf0O2Q18Q17Q18f0Q19p,2dsf1O2O3i251apB0125f@f0O1Q1Pg00fkfNfMfLf0O4O6pB0120Q1KQ1SQ1UQ16Q29Q18Q1;fNf0O2Q18Q17Q18f0Q1;p,2dsf1O2O3pB0125f<f0O1Q1Rg00hGfNfMfLf0O4O6pB0120g00icfMfLfKO3Q17Q11Q1TQ1?Q11Q1@fMO1O2O3Q29Q10g00k;S2ffNQ2bQ1iQ1OO1Q1dQ1OO1Q1ZQ1OO1O5S2gQ10Q13Q17Q11Q1=f0O1Q1=p,2dsO1O3Q13Q17Q11Q1>f0O1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@f0O1O2S2hp,3PBLO3O2O2i261dpB0126g00lQQ10Q1OQ10Q17Q11Q2hQ2EO3pB0126f0Q2gg00lmfNfMfLO3S2iO6Q17Q11Q1?Q11Q1@Q2gO1O2Q2DO3Q29Q11Q2EQ11Q13Q17Q11Q1=Q2ffPQ1@Q1JfPfOfNO3S2jO1Q1iQ2jO1Q1dQ2jO1Q1ZQ2jO1O5S2kO1Q1=p,2dsO1O3Q13Q17Q11Q1>Q2kO1Q1>p,2dsO1O3Q17Q11f0p,3PBLO3O2O2pB0122g00nNS2lQ1AQ1Bp,2LTO2S2mQ1AQ1sp,2LTQ1CQ1DQ1DQ1DQ1mQ1mQ1mQ1mQ1FO1O1O1O1O1O1O1O1O2g00nkS2nQ1CQ1DQ1EO1O1S2oQ1CQ1pO1O2S2pO2S2qQ13Q17Q11Q1=Q2ffOQ2dQ1iQ2cO1Q1dQ2cO1Q1ZQ2cO1O5S2rO1Q1=p,2dsO1O3S2sQ13Q17Q11Q1>Q2rO1Q1>p,2dsO1O3S2tQ17Q11Q2Ep,3PBLO3O2O2Q2mQ2qQ2lQ1AQ1Bp,2DTO2S2uQ1AQ1sp,2DTQ1CQ1DQ1DQ1DQ1nO1O1O1O1O2Q2pO2S2vQ13Q17Q11Q1=Q2ffQQ1@Q1JfQfPfOO3S2wO1Q1iQ2wO1Q1dQ2wO1Q1ZQ2wO1O5S2xO1Q1=p,2dsO1O3Q13Q17Q11Q1>Q2xO1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@fQO1O2p,3PBLO3O2O2Q2uQ2vQ2lQ1AQ1BQ1>p,2dsO1O2S2yQ1]Q1sQ1>p,2dsO1Q1CQ1mQ1EO1O1O2Q2nQ2oQ1CQ1oO1O2O2S2zQ13Q17Q11Q1=Q2ffSQ1@Q1JfSfRfQO3S2{O1Q1iQ2{O1Q1dQ2{O1Q1ZQ2{O1O5S2|O1Q1=p,2dsO1O3Q13Q17Q11Q1>Q2|O1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@fSO1O2p,3PBLO3O2O2Q2yQ2zQ2lQ1AQ1BQ1=p,2dsO1O2S2}Q1]Q1=p,2dsO1Q2nQ2oQ1CQ27O1O2O2S2~Q13Q17Q11Q1=Q2ffUQ1@Q1JfUfTfSO3S30O1Q1iQ30O1Q1dQ30O1Q1ZQ30O1O5S31O1Q1=p,2dsO1O3Q13Q17Q11Q1>Q31O1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@fUO1O2p,3PBLO3O2O2Q2}Q2~Q2lQ1AQ1BfUO2S32Q1AfUQ1HO2Q13Q17Q11Q1=Q2ffWQ1@Q1JfWfVfUO3S33O1Q1iQ33O1Q1dQ33O1Q1ZQ33O1O5S34O1Q1=p,2dsO1O3Q13Q17Q11Q1>Q34O1Q1>p,2dsO1O3Q17Q11Q1?Q11Q1@fWO1O2p,3PBLO3O2O2Q32Q1AfVQ1HO2Q1KQ17Q11Q1=Q2ffYQ1@Q1JfYfXfWO3S35O1Q1iQ35O1Q1dQ35O1Q1ZQ35O1O5S36O1Q1=p,2dsO1O3Q13Q17Q11Q1>Q36O1Q1>p,2dsO1O3S37Q17Q11Q1?Q11Q1@fYO1O2p,3PBLO3S38O2fCQ1KQ37Q38f?f>O4O4i272H8pB0127i282H7pB0128f;O5i292H6pB0129i2:2H5pB012:p,4HLBrO5i2;2H4pB012;i2<2H3pB012<p,3HsnO5i2=2H2pB012=i2>2H1pB012>p,3HDTO5i2?2H0pB012?i2@1HpB012@p,3HLTO5Q1?Q11Q1@Q2rO1O2S39f0O6Q13Q2sQ13Q2tQ17Q11Q39p,3PBLO3O2O2S3:eQ3:ei2A1EpB212AQ1OQ2iO6pB212AO4O4O4O4Q12Q1LO1ei2B2HrpB012Bi2C2HlpB012Ci2D2P7pB012Di2E2P6pB012Ef1f0O2n2001000000121000000pB012@i2F2P5pB012Ff1f0O2n2001000000121000000pB012@i2G2P4pB012Gf1f0O2n2001000000121000000pB012@i2H2P3pB012Hf1f0O2n2001000000121000000pB012@i2I2P2pB012If1f0O2n2001000000121000000pB012@i2J2P1pB012Jf1f0O2n2011000000121000000pB012@i2K1lpB012Ki2L1vpB012Li2M1spB012Mo").
Qed.










Definition cbF (A : arr) (f : nat) (x : Z) : Z :=
  match f with
  | 0%nat => wb A x
  | 1%nat => pb lfc x | 2%nat => pb ldl x | 3%nat => pb dfc x | 4%nat => pb ddl x
  | 5%nat => arr_get length_code_a x | 6%nat => arr_get dist_code_a x
  | 7%nat => arr_get extra_lbits_a x | 8%nat => arr_get base_length_a x
  | 9%nat => arr_get extra_dbits_a x | _ => arr_get base_dist_a x
  end.

Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 40); (36%nat, 17);
   (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 256); (40%nat, 65536); (41%nat, 2 ^ 31);
   (42%nat, 2 ^ 31); (43%nat, 30); (44%nat, 2 ^ 63); (45%nat, 2 ^ 64); (46%nat, 65536)].

Lemma cbF_bounds : forall A f x,
  0 <= cbF A f x < match f with 0%nat => 256 | 1%nat | 2%nat | 3%nat | 4%nat => 65536
                   | 5%nat => 29 | 6%nat => 30 | 7%nat => 6 | 8%nat => 259 | 9%nat => 14 | _ => 24577 end.
Proof.
  intros A f x. unfold cbF.
  destruct f as [|[|[|[|[|[|[|[|[|[|f]]]]]]]]]]; tab_range.
Qed.

Local Ltac nf := cbn [cbF].


Local Ltac vcongr := first [ reflexivity | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite Z.mod_mod, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vwrap := first [ reflexivity | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vrange := first [ lia | apply Z.mod_pos_bound; lia ].
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].






Lemma d_code_small : forall d, 0 <= d < 256 -> d_code d = arr_get dist_code_a d.
Proof. intros d Hd. unfold d_code. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. Qed.
Lemma d_code_big : forall d, 256 <= d -> d_code d = arr_get dist_code_a (d / 2 ^ 7 + 256).
Proof.
  intros d Hd. unfold d_code. rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite Z.shiftr_div_pow2 by lia.
  f_equal. lia.
Qed.






Lemma land_255_wb : forall (A : arr) i, Z.land (arr_get A i) 255 = wb A i.
Proof. intros A i. unfold wb. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma sym_dist_eq : forall s sx,
  sym_dist s sx = wb (ds_pending_buf s) (ds_lit_bufsize s + sx) + wb (ds_pending_buf s) (ds_lit_bufsize s + sx + 1) * 2 ^ 8.
Proof.
  intros s sx. unfold sym_dist, sym_d0, sym_d1, sym_buf_get. rewrite !land_255_wb.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite <- Z.add_assoc. reflexivity.
Qed.

Lemma sym_lc_eq : forall s sx, PBB s -> 0 <= ds_lit_bufsize s + sx + 1 + 1 < arr_len (ds_pending_buf s) ->
  sym_lc s sx = wb (ds_pending_buf s) (ds_lit_bufsize s + sx + 1 + 1).
Proof.
  intros s sx HP Hi. unfold sym_lc, sym_buf_get.
  replace (ds_lit_bufsize s + (sx + 1 + 1)) with (ds_lit_bufsize s + sx + 1 + 1) by lia.
  symmetry. apply wb_get; [exact HP | exact Hi].
Qed.

Lemma sym_dist_range : forall s sx, 0 <= sym_dist s sx < 65536.
Proof.
  intros s sx. rewrite sym_dist_eq.
  pose proof (wb_range (ds_pending_buf s) (ds_lit_bufsize s + sx)).
  pose proof (wb_range (ds_pending_buf s) (ds_lit_bufsize s + sx + 1)). lia.
Qed.






Local Ltac frw H1 H2 := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (H2 r Hr); exact (H1 r Hr).

Lemma sbs_if1 : forall s (c : bool) v l,
  sbs_run s (if negb c then [(v, l)] else []) = (if c then s else send_bits s v l).
Proof. intros s [|] v l; reflexivity. Qed.

Lemma sbs_ok_if1 : forall s (c : bool) v l,
  sbs_ok PBL s (if negb c then [(v, l)] else []) -> c = false -> 0 <= l <= 16 /\ sb_room PBL s l.
Proof. intros s [|] v l H E; [discriminate|]. cbn in H. tauto. Qed.

End Walk.
