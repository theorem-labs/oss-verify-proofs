(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefBitsLib.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 4 of its 63 lines of code are new or changed and 1 line of the source is left out. *)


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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefBitsLib () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface3arrC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z9SendModel4upd4K47Corelib4Init5Logic2eq01I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Rel.
Variable F : franges.
Variable S : Z.
Variable p : ds_ptrs.
Variable PBL : Z.
Local Notation PB := (p_pending_buf p).

End Rel.

Section Rel2.
Variable F : franges.
Variable S : Z.
Variable p : ds_ptrs.
Variable PBL : Z.
Local Notation PB := (p_pending_buf p).

End Rel2.

Lemma upd4_congr : forall s A A' P P' B B' V V',
  A = A' -> P = P' -> B = B' -> V = V' -> upd4 s A P B V = upd4 s A' P' B' V'.
Proof.
ltac2:(KReplay.run1 (kr_t_RefBitsLib ()) [] "h01Ah11Bh21Ph31Vh42A'h52B'h62P'h72V'h81sp;3p;5p;2p;6g0000R0p4p70g001BR1p4p710p8g001`j30Tg002:j51Tg003Pj23TP1j62Tg003jR1g005NR2f7R3f6R4500f5R59024f4R69025f3R79026P0f:R8f=R9f0R:P8f8R;P4D1P9f;R<f9R=P3P5D1R>501X00P2P;P9P<P:P;P4D1=01>X22P2P4P9P<P=P:P4D1=01>X12P2P6P9P<P=P3P:D1=01>X32f<P8P;P4P6D1,31P5P:E2P3f1E2P=f2E2P<P7E2UUUUX72X32X52X12X62W2X40X00W8o"). Qed.

Ltac u4 t :=
  lazymatch t with
  | set_bi_valid ?t1 ?v =>
      let r := u4 t1 in lazymatch r with upd4 ?s ?A ?P ?B ?V => constr:(upd4 s A P B v) end
  | set_bi_buf ?t1 ?v =>
      let r := u4 t1 in lazymatch r with upd4 ?s ?A ?P ?B ?V => constr:(upd4 s A P v V) end
  | set_pending ?t1 ?v =>
      let r := u4 t1 in lazymatch r with upd4 ?s ?A ?P ?B ?V => constr:(upd4 s A v B V) end
  | set_pending_buf ?t1 ?v =>
      let r := u4 t1 in lazymatch r with upd4 ?s ?A ?P ?B ?V => constr:(upd4 s v P B V) end
  | upd4 _ _ _ _ _ => t
  | ?s => constr:(upd4 s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s))
  end.

Ltac st_eq :=
  lazymatch goal with
  | |- ?a = ?b =>
      let a' := u4 a in let b' := u4 b in
      change (a' = b'); apply upd4_congr; dsred
  end.
