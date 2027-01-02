(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBitsFwd.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 7 of its 67 lines of code are new or changed and 4 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)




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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefTreesApi.RefBitsLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefBitsFwd () := "I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState<set_bi_validC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel4upd4C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z5ZProg3blkI47Corelib4Init9Datatypes6option00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState5cstrm00K47Corelib4Init5Logic2eq01K99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.





Lemma upd4_set_pending : forall s A P B V v, set_pending (upd4 s A P B V) v = upd4 s A v B V.
Proof. intros. reflexivity. Qed.
Lemma upd4_set_bi_buf : forall s A P B V v, set_bi_buf (upd4 s A P B V) v = upd4 s A P v V.
Proof. intros. reflexivity. Qed.
Lemma upd4_set_bi_valid : forall s A P B V v, set_bi_valid (upd4 s A P B V) v = upd4 s A P B v.
Proof. ltac2:(KReplay.run1 (kr_t_RefBitsFwd ()) [] "p%1p'2g0000S10g001TS11g002fS12Q12Q12Q12Q10g003DQ10g003^g005?S13f0f5f4f3f2O5f1O2Q13f0f5f4f3f1O5O3f5Q12Q11Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q11Q12Q11Q11Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q11Q11Q11Q11Q11Q11Q12Q12Q12Q11Q11Q12Q12Q11Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12g006US14g007fS15Q14O1Q15Q14O1Q15Q14O1Q15Q14O1g008Hg009dQ10Q13g00:>fqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0Orp+029p+028p+027p+025O5O2i207ds_strmpB0120i21Bds_pending_buf_blkpB0121i22;ds_head_blkpB0122i23;ds_prev_blkpB0123i24=ds_window_blkpB0124i25;ds_self_blkpB0125i26=ds_high_waterpB0126i27;ds_bi_validpB0127i289ds_bi_bufpB0128i299ds_insertpB0129i2::ds_matchespB012:i2;=ds_static_lenpB012;i2<:ds_opt_lenpB012<i2=:ds_sym_endpB012=i2>;ds_sym_nextpB012>i2?>ds_lit_bufsizepB012?i2@8ds_depthpB012@i2A;ds_heap_maxpB012Ai2B;ds_heap_lenpB012Bi2C7ds_heappB012Ci2D;ds_bl_countpB012Di2E>ds_bl_max_codepB012Ei2F=ds_d_max_codepB012Fi2G=ds_l_max_codepB012Gi2H=ds_bl_tree_dlpB012Hi2I=ds_bl_tree_fcpB012Ii2J?ds_dyn_dtree_dlpB012Ji2K?ds_dyn_dtree_fcpB012Ki2L?ds_dyn_ltree_dlpB012Li2M?ds_dyn_ltree_fcpB012Mi2N=ds_nice_matchpB012Ni2O=ds_good_matchpB012Oi2P;ds_strategypB012Pi2Q8ds_levelpB012Qi2RAds_max_lazy_matchpB012Ri2SCds_max_chain_lengthpB012Si2T>ds_prev_lengthpB012Ti2U<ds_lookaheadpB012Ui2V>ds_match_startpB012Vi2W;ds_strstartpB012Wi2XBds_match_availablepB012Xi2Y=ds_prev_matchpB012Yi2Z?ds_match_lengthpB012Zi2[>ds_block_startpB012[i2\=ds_hash_shiftpB012\i2]<ds_hash_maskpB012]i2^<ds_hash_bitspB012^i2_<ds_hash_sizepB012_i2`8ds_ins_hpB012`i2a7ds_headpB012ai2b7ds_prevpB012bi2c>ds_window_sizepB012ci2d9ds_windowpB012di2e9ds_w_maskpB012ei2f9ds_w_bitspB012fi2g9ds_w_sizepB012gi2h=ds_last_flushpB012hi2i9ds_methodpB012ii2j:ds_gzindexpB012ji2k9ds_gzheadpB012ki2l7ds_wrappB012li2m:ds_pendingpB012mi2n>ds_pending_outpB012ni2oCds_pending_buf_sizepB012oi2p>ds_pending_bufpB012pi2q9ds_statuspB012qfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0Ori2r1dn0112r0001r112q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121120i2s1vpB012si2t1VpB012ti2u1BpB012ui2v1PpB012vi2w1ApB012wi2x1spB012xo").
Qed.
Lemma upd4_set_pending_buf : forall s A P B V v, set_pending_buf (upd4 s A P B V) v = upd4 s v P B V.
Proof. ltac2:(KReplay.run1 (kr_t_RefBitsFwd ()) [] "p%1p'2g0000S10g001TS11g002fS12Q12Q12Q11g009dQ10g005?f5f0f3f2f1O5O2i201vpB0120i211VpB0121i221BpB0122i231PpB0123i241ApB0124i251spB0125o").
Qed.

Lemma set_bi_buf_upd4_self : forall s j,
  set_bi_buf s j = upd4 s (ds_pending_buf s) (ds_pending s) j (ds_bi_valid s).
Proof. intros. destruct s; reflexivity. Qed.

Lemma upd4_eq_self : forall s A P B V,
  A = ds_pending_buf s -> P = ds_pending s -> B = ds_bi_buf s -> V = ds_bi_valid s -> upd4 s A P B V = s.
Proof. intros; subst. apply upd4_self. Qed.

Lemma upd4_eq_set_bi_buf : forall s A P B V j,
  A = ds_pending_buf s -> P = ds_pending s -> B = j -> V = ds_bi_valid s -> upd4 s A P B V = set_bi_buf s j.
Proof. intros; subst. symmetry. apply set_bi_buf_upd4_self. Qed.





Section Rel4.
Variable F : franges.
Variable S : Z.
Variable p : ds_ptrs.
Variable PBL : Z.
Local Notation PB := (p_pending_buf p).
End Rel4.

Lemma wrap16_id' : forall v x, v = x -> 0 <= x < 2 ^ 16 -> v = wrap16 x.
Proof. intros v x -> Hx. rewrite wrap16_mod'. symmetry. apply Z.mod_small. exact Hx. Qed.

Lemma mod16_congr : forall a b, a = b -> a mod 2 ^ 16 = b mod 2 ^ 16.
Proof. intros a b ->. reflexivity. Qed.


Ltac rhs_upd4 :=
  repeat first [ rewrite upd4_set_bi_buf | rewrite upd4_set_bi_valid
               | rewrite upd4_set_pending | rewrite upd4_set_pending_buf | rewrite upd4_upd4 ].


Ltac st_eq4 :=
  rhs_upd4;
  lazymatch goal with
  | |- upd4 ?s _ _ _ _ = upd4 ?s _ _ _ _ => apply upd4_congr
  | |- upd4 ?s _ _ _ _ = set_bi_buf ?s _ => apply upd4_eq_set_bi_buf
  | |- upd4 ?s _ _ _ _ = ?s => apply upd4_eq_self
  end.
