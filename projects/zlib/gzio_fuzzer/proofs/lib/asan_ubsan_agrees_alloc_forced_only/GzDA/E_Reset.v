(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Reset: piece E3 at deflateReset: the budget [E_Pot.ebud] a reset leaves is 23

    A state with nothing pending, no symbol, no lazy literal, an empty window and no lookahead, before its gzip
    header ([GZIP_STATE], wrap 2), has [ebud = 23]: the header's 10, the final block's 5 and the trailer's 8
    ([ebud_fresh]).  deflateReset leaves such a state ([dreset_E]); so does deflateInit2 ([E_Init.dinit_E]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe DeflateOverlay
  RefDeflateRel RefDeflSafeI1 BoundArith BoundTfb.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_reset Br_qzd E_Pot.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Lemma ebud_fresh : forall s, ds_pending s = 0 -> ds_bi_valid s = 0 -> ds_sym_next s = 0 -> ds_match_available s = 0 ->
  ds_strstart s = 0 -> ds_block_start s = 0 -> ds_lookahead s = 0 -> ds_status s = GZIP_STATE -> ds_wrap s = 2 ->
  ebud s = 23.
Proof.
  intros s P V N M S B L St W. unfold ebud, Mloc, nsym, Rres, cdiv8.
  rewrite P, V, N, M, S, B, L, St, W. reflexivity.
Qed.

Lemma ebud_rst : forall s, ebud (rst s) = 23.
Proof.
  intros s. apply ebud_fresh; [apply rst_pending | apply rst_bi_valid | apply rst_sym_next | apply rst_match_available
                              | apply rst_strstart | apply rst_block_start | apply rst_lookahead | apply rst_status
                              | apply rst_wrap].
Qed.

(** E3, reset: HRESET's [dbud (d_reset d) <= HB0] with [HB0 = 23] *)
Theorem dreset_E : forall ds, dinvq ds -> ebud (fst (deflateReset ds)) = 23.
Proof.
  intros ds (((D & _) & P & _) & _).
  rewrite (dreset_eq4 ds (df_status _ D) P). exact (ebud_rst ds).
Qed.
