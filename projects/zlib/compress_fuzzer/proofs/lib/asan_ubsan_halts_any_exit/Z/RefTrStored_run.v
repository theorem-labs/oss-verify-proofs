(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefTrStored_run.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefBitsLib.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefTreesApi.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefTrStored_run () := "C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees?tr_stored_blockC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9SendModel4BINVI47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<TrSmallModel6tsb_hPC47Corelib4Init5Logic6eq_indI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<TrSmallModel8tsb_tailC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<TrSmallModel6tsb_hAC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<TrSmallModelBtr_stored_block_eqI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<TrSmallModel@tsb_tail_pending".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.
Variable F : franges.
Variable S : Z.
Variable p : ds_ptrs.
Variable PBL : Z.
Variable ds : deflate_state.
Variable sp : Z.
Variable buf : option Z.
Variable bufp : Z.
Variable len : Z.
Variable last : Z.
Local Notation PB := (p_pending_buf p).
Local Notation W := (p_window p).
Local Notation WL := (arr_len (ds_window ds)).
Local Notation pend := (ds_pending ds).
Local Notation bv := (ds_bi_valid ds).
Local Notation bb := (ds_bi_buf ds).
Local Notation nb := (sb_nb ds last).
Hypothesis Hbinv : BINV PBL ds.
Hypothesis Hroom : ds_pending (tr_stored_block ds buf len last) <= PBL.
Hypothesis Hlast : 0 <= last <= 1.
Hypothesis Hlen : 0 <= len.

Lemma HR1 : tsb_hP ds + 1 + 1 + 1 + 1 + len <= PBL.
Proof.
  ltac2:(KReplay.run1 (kr_t_RefTrStored_run ()) [] "p%1p'2p,5Hroomg0000S10g000LS11g001lp,2dsp,3bufp,3lenp,4lastO4S12O1p,3PBLO2p,5Hbinvg003Jp,3PBLp,2dsO2g004aS13Q13Q10g005<S14g005ZS15p,2dsO1O2Q10Q15p,2dsO1g007;S16g007YS17Q17Q17Q17g008>S18O1O1O1O1O1S19O2O2S1:Q13Q13Q10Q14g008cS1;p,2dsO1O2g00:BQ1;p,2dsO1g00:^Q16Q17Q18O1O1Q19O2O2O2S1<Q13Q10Q14Q11p,2dsO1O2Q10Q11p,2dsO1p,3PBLO2O2S1=O2S1>Q10g00;;S1?Q1?Q1?Q1?Q1?g00;XS1@p,2dsO1Q16Q18O1O2Q16Q18O1O2Q16Q18O1O2Q16Q18O1O2p,3lenO2S1Ap,3PBLO2S1Bf0Q1:Q1>Q13Q1<Q1=Q1Bf0Q1<Q1=g00=4S1Cg00=PS1DQ12Q1DQ10Q11f0O1p,3PBLO2i201dpB0120f9g00?5p,2dsg00@Sp,2dsp,4lastO2S1EQ1@p,2dsO1p,3bufp,3lenO5S1Fg00Aop,2dsp,3bufp,3lenp,4lastf5f1O6O6Q10Q11Q1FO1S1Gp,3PBLO2Q1Cg00CWS1HQ1GQ1HQ10f0p,3PBLO2i211zpB0121f0Q1Ag00D5p,2dsQ1EQ1@p,2dsO1p,3bufp,3lenO5O6Q1Bf0i221HpB2122pB2122i232_HpB0123i243HbbpB0124f1f0O2n2001000000121000000i252H0pB0125i263HbvpB0126f1f0O2n2001000000121000000pB2125pB2122o").
Qed.
Definition hVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 65536); (36%nat, 17);
   (37%nat, 2); (38%nat, 2 ^ 63); (39%nat, 2 ^ 63)].
Definition tVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 64)].

Local Ltac len_bytes :=
  rewrite ?upd4_pending_buf;
  repeat first [ apply tsb_b0 | apply tsb_b1 | apply tsb_b2 | apply tsb_b3 | reflexivity | lia | f_equal ].

End Walk.
