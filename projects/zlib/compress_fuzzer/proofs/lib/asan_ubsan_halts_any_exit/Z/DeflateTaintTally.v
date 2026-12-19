(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintTally.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintTally () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00K47Corelib4Init5Logic3and01I47Corelib4Init5Logic2eq00C47Corelib4Init9Datatypes3fstI47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees<tr_tally_litC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState@set_dyn_ltree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_sym_nextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1ZADeflateTaintTally5tl_pbC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_sym_nextK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1ZADeflateTaintTally5tl_fcC47Corelib4Init9Datatypes3sndC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_sym_endC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5ZProg3blkI47Corelib4Init9Datatypes6option00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState5cstrm00K47Corelib4Init5Logic2eq01K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees=tr_tally_distC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState@set_dyn_dtree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1ZADeflateTaintTally5td_pbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1ZADeflateTaintTally5td_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1ZADeflateTaintTally5td_fd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition tl_pb (s : deflate_state) (c : Z) : arr :=
  arr_set (arr_set (arr_set (ds_pending_buf s) (ds_lit_bufsize s + ds_sym_next s) (wrap8 0))
                   (ds_lit_bufsize s + (ds_sym_next s + 1)) (wrap8 0))
          (ds_lit_bufsize s + (ds_sym_next s + 1 + 1)) (wrap8 (wrap8 c)).
Definition tl_fc (s : deflate_state) (c : Z) : arr :=
  arr_set (ds_dyn_ltree_fc s) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc s) (wrap8 c) + 1)).

Lemma tr_tally_lit_shape s c :
  fst (tr_tally_lit s c) = set_dyn_ltree_fc (set_sym_next (set_pending_buf s (tl_pb s c)) (ds_sym_next s + 1 + 1 + 1)) (tl_fc s c)
  /\ snd (tr_tally_lit s c) = Z.eqb (ds_sym_next s + 1 + 1 + 1) (ds_sym_end s).
Proof. ltac2:(KReplay.run1 (kr_t_DeflateTaintTally ()) [] "p%1p'2g0000S10g001US11g0023g002NS12Q10g002hS13Q10g003ES14g003eS15f1f0O2S16O3g005@S17g006fS18g008HS19f1g009mS1:f1f0O2O2g00;MS1;Q1;Q1;g00;jS1<f1O1g00=KS1=g00=iS1>O1O2Q1=Q1>O1O2Q1=Q1>O1O2S1?O2g00>NS1@f1f0O2O2O3Q12Q14g00?nS1AQ10Q14Q16O3g00@KS1BQ1?g00@hS1Cf1O1O2O3Q10Q12Q10Q13Q10Q14Q15f0f1O2S1DO3Q17Q18Q19f0Q1:f0f1O2O2Q1;Q1;Q1;Q1<f0O1Q1=Q1>O1O2Q1=Q1>O1O2Q1=Q1>O1O2S1EO2Q1@f0f1O2O2O3f1Q11g00BHS1FQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q1FQ11Q1FQ1FQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q1FQ1FQ1FQ1FQ1FQ1FQ11Q11Q11Q1FQ1FQ11Q11Q1FQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11g00C[S1Gg00DmS1HQ1GO1Q1HQ1GO1Q1HQ1GO1Q1HQ1GO1g00EOS1Ig00FlS1JQ10Q17Q18Q19g00GFfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OrS1KQ1:Q1Kp+025O2O2Q1;Q1;Q1;Q1<Q1KO1Q1=Q1>O1O2Q1=Q1>O1O2Q1=Q1>O1O2S1LO2Q1@Q1Kp+025O2O2O2i207ds_strmpB0120i21Bds_pending_buf_blkpB0121i22;ds_head_blkpB0122i23;ds_prev_blkpB0123i24=ds_window_blkpB0124i25;ds_self_blkpB0125i26=ds_high_waterpB0126i27;ds_bi_validpB0127i289ds_bi_bufpB0128i299ds_insertpB0129i2::ds_matchespB012:i2;=ds_static_lenpB012;i2<:ds_opt_lenpB012<i2=:ds_sym_endpB012=i2>;ds_sym_nextpB012>i2?>ds_lit_bufsizepB012?i2@8ds_depthpB012@i2A;ds_heap_maxpB012Ai2B;ds_heap_lenpB012Bi2C7ds_heappB012Ci2D;ds_bl_countpB012Di2E>ds_bl_max_codepB012Ei2F=ds_d_max_codepB012Fi2G=ds_l_max_codepB012Gi2H=ds_bl_tree_dlpB012Hi2I=ds_bl_tree_fcpB012Ii2J?ds_dyn_dtree_dlpB012Ji2K?ds_dyn_dtree_fcpB012Ki2L?ds_dyn_ltree_dlpB012Li2M?ds_dyn_ltree_fcpB012Mi2N=ds_nice_matchpB012Ni2O=ds_good_matchpB012Oi2P;ds_strategypB012Pi2Q8ds_levelpB012Qi2RAds_max_lazy_matchpB012Ri2SCds_max_chain_lengthpB012Si2T>ds_prev_lengthpB012Ti2U<ds_lookaheadpB012Ui2V>ds_match_startpB012Vi2W;ds_strstartpB012Wi2XBds_match_availablepB012Xi2Y=ds_prev_matchpB012Yi2Z?ds_match_lengthpB012Zi2[>ds_block_startpB012[i2\=ds_hash_shiftpB012\i2]<ds_hash_maskpB012]i2^<ds_hash_bitspB012^i2_<ds_hash_sizepB012_i2`8ds_ins_hpB012`i2a7ds_headpB012ai2b7ds_prevpB012bi2c>ds_window_sizepB012ci2d9ds_windowpB012di2e9ds_w_maskpB012ei2f9ds_w_bitspB012fi2g9ds_w_sizepB012gi2h=ds_last_flushpB012hi2i9ds_methodpB012ii2j:ds_gzindexpB012ji2k9ds_gzheadpB012ki2l7ds_wrappB012li2m:ds_pendingpB012mi2n>ds_pending_outpB012ni2oCds_pending_buf_sizepB012oi2p>ds_pending_bufpB012pi2q9ds_statuspB012qfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0Ori2r1dn0112r0001r112q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121120Q10Q12Q14Q1AQ10Q14Q1DO3Q1BQ1EQ1Cf0O1O2O3f1Q11Q1FQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q1FQ11Q1FQ1FQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q1FQ1FQ1FQ1FQ1FQ1FQ11Q11Q11Q1FQ1FQ11Q11Q1FQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q1GQ1HQ1GO1Q1HQ1GO1Q1HQ1GO1Q1HQ1GO1Q1IQ1JQ14Q1BQ1LQ1CQ1KO1O2O2pB0120pB0121pB0122pB0123pB0124pB0125pB0126pB0127pB0128pB0129pB012:pB012;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012DpB012EpB012FpB012GpB012HpB012IpB012JpB012KpB012LpB012MpB012NpB012OpB012PpB012QpB012RpB012SpB012TpB012UpB012VpB012WpB012XpB012YpB012ZpB012[pB012\pB012]pB012^pB012_pB012`pB012apB012bpB012cpB012dpB012epB012fpB012gpB012hpB012ipB012jpB012kpB012lpB012mpB012npB012opB012ppB012qfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0Orn0112r0001r112q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121120O4i2s1cpB012si2t1spB012to").
Qed.
Lemma tl_pb_len s c : arr_len (tl_pb s c) = arr_len (ds_pending_buf s).
Proof. unfold tl_pb. rewrite !arr_len_set. reflexivity. Qed.
Lemma tl_fc_len s c : arr_len (tl_fc s c) = arr_len (ds_dyn_ltree_fc s).
Proof. unfold tl_fc. rewrite !arr_len_set. reflexivity. Qed.

Definition td_pb (s : deflate_state) (d l : Z) : arr :=
  arr_set (arr_set (arr_set (ds_pending_buf s) (ds_lit_bufsize s + ds_sym_next s) (wrap8 (wrap16 d)))
                   (ds_lit_bufsize s + (ds_sym_next s + 1)) (wrap8 (Z.shiftr (wrap16 d) 8)))
          (ds_lit_bufsize s + (ds_sym_next s + 1 + 1)) (wrap8 (wrap8 l)).
Definition td_lcode (l : Z) : Z := arr_get length_code_a (wrap8 l) + LITERALS + 1.
Definition td_dcode (d : Z) : Z := d_code (wrap16 (wrap16 d - 1)).
Definition td_fc (s : deflate_state) (l : Z) : arr :=
  arr_set (ds_dyn_ltree_fc s) (td_lcode l) (wrap16 (arr_get (ds_dyn_ltree_fc s) (td_lcode l) + 1)).
Definition td_fd (s : deflate_state) (d : Z) : arr :=
  arr_set (ds_dyn_dtree_fc s) (td_dcode d) (wrap16 (arr_get (ds_dyn_dtree_fc s) (td_dcode d) + 1)).

Lemma tr_tally_dist_shape s d l :
  fst (tr_tally_dist s d l) = set_dyn_dtree_fc (set_dyn_ltree_fc (set_sym_next (set_pending_buf s (td_pb s d l)) (ds_sym_next s + 1 + 1 + 1)) (td_fc s l)) (td_fd s d)
  /\ snd (tr_tally_dist s d l) = Z.eqb (ds_sym_next s + 1 + 1 + 1) (ds_sym_end s).
Proof. ltac2:(KReplay.run1 (kr_t_DeflateTaintTally ()) [] "p%1p'2g0000S10g001US11Q11g0023g002NS12Q10g002hS13Q10g003ES14g00HkS15f2f1f0O3S16O3g00JGS17g005@S18g006fS19g008HS1:f2g00KmS1;f2f1f0O3O2g00;MS1<Q1<Q1<g00;jS1=f2O1g00=KS1>g00=iS1?O1O2Q1>Q1?O1O2Q1>Q1?O1O2S1@O2g00MMS1Af2f0O2O2g00NmS1Bf2f1O2O2O3Q12Q14g00?nS1CQ10Q14Q16O3g00@KS1DQ1@g00@hS1Ef2O1O2O3Q10Q12Q10Q13Q10Q14Q15f0f2f1O3S1FO3Q17Q18Q19Q1:f0Q1;f0f2f1O3O2Q1<Q1<Q1<Q1=f0O1Q1>Q1?O1O2Q1>Q1?O1O2Q1>Q1?O1O2S1GO2Q1Af0f1O2O2Q1Bf0f2O2O2O3f2Q11g00BHS1HQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q1HQ11Q1HQ1HQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q1HQ1HQ1HQ1HQ1HQ1HQ11Q11Q11Q1HQ1HQ11Q11Q1HQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11g00C[S1Ig00DmS1JQ1IO1Q1JQ1IO1Q1JQ1IO1Q1JQ1IO1g00EOS1Kg00FlS1LQ10Q17Q18Q19Q1:g00GFfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OrS1MQ1;Q1Mp+026p+025O3O2Q1<Q1<Q1<Q1=Q1MO1Q1>Q1?O1O2Q1>Q1?O1O2Q1>Q1?O1O2S1NO2Q1AQ1Mp+025O2O2Q1BQ1Mp+026O2O2O2i207ds_strmpB0120i21Bds_pending_buf_blkpB0121i22;ds_head_blkpB0122i23;ds_prev_blkpB0123i24=ds_window_blkpB0124i25;ds_self_blkpB0125i26=ds_high_waterpB0126i27;ds_bi_validpB0127i289ds_bi_bufpB0128i299ds_insertpB0129i2::ds_matchespB012:i2;=ds_static_lenpB012;i2<:ds_opt_lenpB012<i2=:ds_sym_endpB012=i2>;ds_sym_nextpB012>i2?>ds_lit_bufsizepB012?i2@8ds_depthpB012@i2A;ds_heap_maxpB012Ai2B;ds_heap_lenpB012Bi2C7ds_heappB012Ci2D;ds_bl_countpB012Di2E>ds_bl_max_codepB012Ei2F=ds_d_max_codepB012Fi2G=ds_l_max_codepB012Gi2H=ds_bl_tree_dlpB012Hi2I=ds_bl_tree_fcpB012Ii2J?ds_dyn_dtree_dlpB012Ji2K?ds_dyn_dtree_fcpB012Ki2L?ds_dyn_ltree_dlpB012Li2M?ds_dyn_ltree_fcpB012Mi2N=ds_nice_matchpB012Ni2O=ds_good_matchpB012Oi2P;ds_strategypB012Pi2Q8ds_levelpB012Qi2RAds_max_lazy_matchpB012Ri2SCds_max_chain_lengthpB012Si2T>ds_prev_lengthpB012Ti2U<ds_lookaheadpB012Ui2V>ds_match_startpB012Vi2W;ds_strstartpB012Wi2XBds_match_availablepB012Xi2Y=ds_prev_matchpB012Yi2Z?ds_match_lengthpB012Zi2[>ds_block_startpB012[i2\=ds_hash_shiftpB012\i2]<ds_hash_maskpB012]i2^<ds_hash_bitspB012^i2_<ds_hash_sizepB012_i2`8ds_ins_hpB012`i2a7ds_headpB012ai2b7ds_prevpB012bi2c>ds_window_sizepB012ci2d9ds_windowpB012di2e9ds_w_maskpB012ei2f9ds_w_bitspB012fi2g9ds_w_sizepB012gi2h=ds_last_flushpB012hi2i9ds_methodpB012ii2j:ds_gzindexpB012ji2k9ds_gzheadpB012ki2l7ds_wrappB012li2m:ds_pendingpB012mi2n>ds_pending_outpB012ni2oCds_pending_buf_sizepB012oi2p>ds_pending_bufpB012pi2q9ds_statuspB012qfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0Ori2r1dn0112r0001r112q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121120Q10Q12Q14Q1CQ10Q14Q1FO3Q1DQ1GQ1Ef0O1O2O3f2Q11Q1HQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q1HQ11Q1HQ1HQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q1HQ1HQ1HQ1HQ1HQ1HQ11Q11Q11Q1HQ1HQ11Q11Q1HQ11Q11Q11Q11Q11Q11Q11Q11Q11Q11Q1IQ1JQ1IO1Q1JQ1IO1Q1JQ1IO1Q1JQ1IO1Q1KQ1LQ14Q1DQ1NQ1EQ1MO1O2O2pB0120pB0121pB0122pB0123pB0124pB0125pB0126pB0127pB0128pB0129pB012:pB012;pB012<pB012=pB012>pB012?pB012@pB012ApB012BpB012CpB012DpB012EpB012FpB012GpB012HpB012IpB012JpB012KpB012LpB012MpB012NpB012OpB012PpB012QpB012RpB012SpB012TpB012UpB012VpB012WpB012XpB012YpB012ZpB012[pB012\pB012]pB012^pB012_pB012`pB012apB012bpB012cpB012dpB012epB012fpB012gpB012hpB012ipB012jpB012kpB012lpB012mpB012npB012opB012ppB012qfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0Orn0112r0001r112q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121120O4i2s1lpB012spB012ri2t1spB012to").
Qed.
Lemma td_pb_len s d l : arr_len (td_pb s d l) = arr_len (ds_pending_buf s).
Proof. unfold td_pb. rewrite !arr_len_set. reflexivity. Qed.
Lemma td_fc_len s l : arr_len (td_fc s l) = arr_len (ds_dyn_ltree_fc s).
Proof. unfold td_fc. rewrite !arr_len_set. reflexivity. Qed.
Lemma td_fd_len s d : arr_len (td_fd s d) = arr_len (ds_dyn_dtree_fc s).
Proof. unfold td_fd. rewrite !arr_len_set. reflexivity. Qed.

Lemma INV_tr_tally_lit s c : INV s -> INV (fst (tr_tally_lit s c)).
Proof.
  intros I. rewrite (proj1 (tr_tally_lit_shape s c)). pose proof (tl_pb_len s c) as L1. pose proof (tl_fc_len s c) as L2.
  pose proof (iv_tl s I) as TL. destruct I; constructor; dsr; rewrite ?L1, ?L2; try assumption; try lia.
Qed.
Lemma INV_tr_tally_dist s d l : INV s -> INV (fst (tr_tally_dist s d l)).
Proof.
  intros I. rewrite (proj1 (tr_tally_dist_shape s d l)). pose proof (td_pb_len s d l) as L1. pose proof (td_fc_len s l) as L2. pose proof (td_fd_len s d) as L3.
  pose proof (iv_tl s I) as TL. destruct I; constructor; dsr; rewrite ?L1, ?L2, ?L3; try assumption; try lia.
Qed.

Lemma wrap8_byte z : 0 <= wrap8 z < 256.
Proof. pose proof (wrap8_range z). change (2 ^ 8) with 256 in H. exact H. Qed.

Lemma tl_pb_aeq B s1 s2 c : ds_lit_bufsize s2 = ds_lit_bufsize s1 -> ds_sym_next s2 = ds_sym_next s1 ->
  aeq B (ds_pending_buf s1) (ds_pending_buf s2) ->
  aeq (Bx B (ds_lit_bufsize s1 + ds_sym_next s1) (ds_lit_bufsize s1 + ds_sym_next s1 + 3)) (tl_pb s1 c) (tl_pb s2 c).
Proof.
  intros E1 E2 A. unfold tl_pb. rewrite E1, E2.
  eapply aeq_mono; [apply aeq_set, aeq_set, aeq_set; exact A|].
  unfold Bx. intros i [X|X]; [left; left; left; exact X|].
  destruct (Z.eq_dec i (ds_lit_bufsize s1 + ds_sym_next s1)); [left; left; right; lia|].
  destruct (Z.eq_dec i (ds_lit_bufsize s1 + (ds_sym_next s1 + 1))); [left; right; lia|right; lia].
Qed.
Lemma td_pb_aeq B s1 s2 d l : ds_lit_bufsize s2 = ds_lit_bufsize s1 -> ds_sym_next s2 = ds_sym_next s1 ->
  aeq B (ds_pending_buf s1) (ds_pending_buf s2) ->
  aeq (Bx B (ds_lit_bufsize s1 + ds_sym_next s1) (ds_lit_bufsize s1 + ds_sym_next s1 + 3)) (td_pb s1 d l) (td_pb s2 d l).
Proof.
  intros E1 E2 A. unfold td_pb. rewrite E1, E2.
  eapply aeq_mono; [apply aeq_set, aeq_set, aeq_set; exact A|].
  unfold Bx. intros i [X|X]; [left; left; left; exact X|].
  destruct (Z.eq_dec i (ds_lit_bufsize s1 + ds_sym_next s1)); [left; left; right; lia|].
  destruct (Z.eq_dec i (ds_lit_bufsize s1 + (ds_sym_next s1 + 1))); [left; right; lia|right; lia].
Qed.

Lemma fc_aeq_bump (P : Z -> Prop) a b n len : aeq P a b -> arr_len a = len -> 0 <= n < len -> P n ->
  aeq P (arr_set a n (wrap16 (arr_get a n + 1))) (arr_set b n (wrap16 (arr_get b n + 1))).
Proof.
  intros A L Hn Pn. rewrite <- (aeq_get _ _ _ n A ltac:(rewrite L; exact Hn) Pn). apply aeq_set_keep. exact A.
Qed.

Lemma tr_tally_lit_rel W C B bnd ms pm s1 s2 c :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  snd (tr_tally_lit s1 c) = snd (tr_tally_lit s2 c)
  /\ REL W C (Bx B (ds_lit_bufsize s1 + ds_sym_next s1) (ds_lit_bufsize s1 + ds_sym_next s1 + 3)) bnd ms pm
         (fst (tr_tally_lit s1 c)) (fst (tr_tally_lit s2 c)).
Proof.
  intros R I1 I2. rewrite (proj1 (tr_tally_lit_shape s1 c)), (proj1 (tr_tally_lit_shape s2 c)), (proj2 (tr_tally_lit_shape s1 c)), (proj2 (tr_tally_lit_shape s2 c)).
  rewrite (rel_sym_next _ _ _ _ _ _ _ _ R). split; [rel_fields R; reflexivity|].
  eapply rel_set_dyn_ltree_fc.
  - apply rel_set_sym_next. eapply rel_set_pending_buf; [exact R|]. apply tl_pb_aeq; [apply (rel_lbs _ _ _ _ _ _ _ _ R)|apply (rel_sym_next _ _ _ _ _ _ _ _ R)|exact (r_pb _ _ _ _ _ _ _ _ R)].
  - unfold tl_fc. pose proof (wrap8_byte c). eapply fc_aeq_bump; [exact (r_lfc _ _ _ _ _ _ _ _ R)|exact (proj1 (iv_tl s1 I1))|lia|unfold L_CODES; lia].
Qed.

Lemma tr_tally_dist_rel W C B bnd ms pm s1 s2 d l :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  snd (tr_tally_dist s1 d l) = snd (tr_tally_dist s2 d l)
  /\ REL W C (Bx B (ds_lit_bufsize s1 + ds_sym_next s1) (ds_lit_bufsize s1 + ds_sym_next s1 + 3)) bnd ms pm
         (fst (tr_tally_dist s1 d l)) (fst (tr_tally_dist s2 d l)).
Proof.
  intros R I1 I2. rewrite (proj1 (tr_tally_dist_shape s1 d l)), (proj1 (tr_tally_dist_shape s2 d l)), (proj2 (tr_tally_dist_shape s1 d l)), (proj2 (tr_tally_dist_shape s2 d l)).
  rewrite (rel_sym_next _ _ _ _ _ _ _ _ R). split; [rel_fields R; reflexivity|].
  pose proof (length_code_bound (wrap8 l)) as HL.
  assert (HD : 0 <= d_code (wrap16 (wrap16 d - 1)) < 30) by (unfold d_code; destruct (Z.ltb _ 256); apply dist_code_bound).
  eapply rel_set_dyn_dtree_fc; [eapply rel_set_dyn_ltree_fc|].
  - apply rel_set_sym_next. eapply rel_set_pending_buf; [exact R|]. apply td_pb_aeq; [apply (rel_lbs _ _ _ _ _ _ _ _ R)|apply (rel_sym_next _ _ _ _ _ _ _ _ R)|exact (r_pb _ _ _ _ _ _ _ _ R)].
  - unfold td_fc, td_lcode in *. eapply fc_aeq_bump; [exact (r_lfc _ _ _ _ _ _ _ _ R)|exact (proj1 (iv_tl s1 I1))|unfold LITERALS, L_CODES in *; lia|unfold LITERALS, L_CODES in *; lia].
  - unfold td_fd, td_dcode in *. dsr. eapply fc_aeq_bump; [exact (r_dfc _ _ _ _ _ _ _ _ R)|exact (proj1 (proj2 (proj2 (iv_tl s1 I1))))|unfold D_CODES in *; lia|unfold D_CODES in *; lia].
Qed.
