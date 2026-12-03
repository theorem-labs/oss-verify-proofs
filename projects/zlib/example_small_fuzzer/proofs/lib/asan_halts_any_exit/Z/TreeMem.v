(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/TreeMem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 4 of its 48 lines of code are new or changed and 1 line of the source is left out. *)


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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Export TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_TreeMem () := "C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface4parrC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z9mod_smallc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z7TreeMem2hvI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums8positive03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section WithSegs.

Fixpoint layout_gap (L : list (Z * nat)) (lo hi : Z) : bool :=
  match L with
  | [] => true
  | (o, w) :: L' => ((o + Z.of_nat w <=? lo) || (hi <=? o)) && layout_gap L' lo hi
  end.

Section Scalars.
Variables SL SD SB : Z.
End Scalars.

End WithSegs.

Definition hv (h : arr) (i : Z) : Z := (arr_get h i) mod 573.

Lemma hv_get : forall h i, 0 <= arr_get h i < 573 -> hv h i = arr_get h i.
Proof.
ltac2:(KReplay.run1 (kr_t_TreeMem ()) [] "h01Hh11hh21ip;1p;3p;2g0000R0p4p710g001FR1p4p710p8P1j1:TP0j32Tg002Yj24Tg0035j11Tg003Zj10Tg004?j19Tg004]j28Tg0059j25Tg005Tj36Tg0067j27Tg007Ij33Tg007cR0#:g008Af1R1f0R2520R3'4g008_#1#1#1#0#0#0#0#1#0#9R4,83'5f2R3=201R5?6421731=305eW0X20W1o"). Qed.

Section Reads.
End Reads.

Ltac arr_range_auto :=
  first [ lia
        | match goal with
          | R : forall j, _ -> 0 <= arr_get ?a j < _ |- 0 <= arr_get ?a _ < _ => apply R; lia
          | R : forall j, _ -> 0 <= arr_get ?a j < _ |- 0 <= arr_get ?a _ < _ =>
              eapply (fun j H => proj1 (conj (R j H) I)); lia
          end
        | match goal with
          | R : forall j, _ -> 0 <= arr_get ?a j < ?B |- 0 <= arr_get ?a ?i < ?C =>
              let H := fresh in pose proof (R i) as H; lia
          end ].
