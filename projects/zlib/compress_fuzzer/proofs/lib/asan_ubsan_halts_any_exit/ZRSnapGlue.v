(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk ZBitsOut BwStream Deflate Trees CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  ZRTreeState ZREvSnap ZReproG6N.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma farok_eq_tok_far_ok : FarOkTok = ZReproG6N.tok_far_ok.
Proof. reflexivity. Qed.

Lemma farok_forall_iff : forall l,
  Forall FarOkTok l <-> Forall ZReproG6N.tok_far_ok l.
Proof. intro l. rewrite farok_eq_tok_far_ok. reflexivity. Qed.

Lemma farok_forall_to : forall l,
  Forall FarOkTok l -> Forall ZReproG6N.tok_far_ok l.
Proof. intro l. apply farok_forall_iff. Qed.

Print Assumptions farok_eq_tok_far_ok.
