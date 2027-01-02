(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the lemmas iout_slice_bytes, adler32_callG and leave_preG, which no proof uses,
   are taken out, and so is what is left of the section Leave. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_ikit Z_infl_defs Z_infl_defs2 Zg_infl_defs Z_infl_pure Z_infl_pure2 Zg_infl_pure Z_adler32 Zh_kit Zg_infl_iface Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface ZChkAdl AdlerModel InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateArms RefInflateSafeS2 RefInflateSafeOK3 RefInflate_runA DeflateLz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma bZ_map8 : forall l, (forall k, (k < length l)%nat -> 0 <= nth k l 0 < 256) -> bZ (map (Z_to_bv 8) l) = l.
Proof.
  intros l. induction l as [|x l IH]; intros H; [reflexivity|].
  cbn [map bZ]. unfold bZ in IH |- *. cbn [map]. f_equal.
  - apply bv8_small. apply (H 0%nat). cbn. lia.
  - apply IH. intros k Hk. apply (H (S k)). cbn. lia.
Qed.

Lemma bZ_slice : forall a so n, 0 <= so -> 0 <= n -> (forall i, so <= i < so + n -> 0 <= arr_get a i < 256) ->
  bZ (map (Z_to_bv 8) (arr_slice a so n)) = arr_slice a so n.
Proof.
  intros a so n Hso Hn Hb. apply bZ_map8. intros k Hk. unfold arr_slice in *. rewrite arr_slice_nat_length in Hk.
  rewrite arr_slice_nat_nth by exact Hk. apply Hb. lia.
Qed.
