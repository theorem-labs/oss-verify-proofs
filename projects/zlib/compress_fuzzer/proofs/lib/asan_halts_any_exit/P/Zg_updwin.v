(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 10 lemmas that no proof uses are taken out; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_ikit Z_infl_pure2 Z_updwin_pure Zh_kit Z_updwin Zg_updwin_pure Zg_updwin_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface InflateState RefUpdWin1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_UW_FULL : Z := 0x1f068.

Lemma arr_slice_nat_app : forall (src : arr) o na nb,
  arr_slice_nat src o (na + nb) = arr_slice_nat src o na ++ arr_slice_nat src (o + Z.of_nat na) nb.
Proof.
  intros src o na nb. revert o. induction na as [|na IH]; intros o.
  - cbn [arr_slice_nat Nat.add app]. f_equal. lia.
  - cbn [arr_slice_nat Nat.add app]. rewrite IH. f_equal. f_equal. f_equal. lia.
Qed.

Lemma arr_slice_app : forall (src : arr) o a b, 0 <= a -> 0 <= b ->
  arr_slice src o (a + b) = arr_slice src o a ++ arr_slice src (o + a) b.
Proof.
  intros src o a b Ha Hb. unfold arr_slice. rewrite Z2Nat.inj_add by lia. rewrite arr_slice_nat_app. rewrite Z2Nat.id by lia. reflexivity.
Qed.
