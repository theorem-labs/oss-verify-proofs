(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 d1b27fadc444ba2bc7f56cde7f6114ae *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_tr_kit Core.P.Z_tr_rod Asan.P.Z_tr_emit Asan.P.Z_tr_scan1
  Asan.P.Z_tr_scan2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.FillWinModel ubsan_halts.Z.ScanModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac regs_eq tac :=
  f_equal; unfold mkR;
  repeat match goal with
  | |- TNode _ _ _ = TNode _ _ _ => f_equal
  | |- Some _ = Some _ => f_equal
  | |- Z_to_bv 64 _ = Z_to_bv 64 _ => first [reflexivity | (f_equal; tac)]
  | |- _ = _ => reflexivity
  end.





Lemma guard_dl_facts : forall (dl : arr) N mc, arr_len dl = N -> 0 <= mc -> mc + 1 < N ->
  (forall i, 0 <= i < N -> 0 <= arr_get dl i < 65536) -> (forall i, 0 <= i <= mc -> 0 <= arr_get dl i <= 15) ->
  (forall i, 0 <= i < N -> 0 <= arr_get (arr_set dl (mc + 1) (wrap16 65535)) i < 65536)
  /\ (forall i, 0 <= i <= mc -> 0 <= arr_get (arr_set dl (mc + 1) (wrap16 65535)) i <= 15)
  /\ arr_get (arr_set dl (mc + 1) (wrap16 65535)) 0 = arr_get dl 0.
Proof.
  intros dl N mc LN H0 H1 HA HB.
  assert (G : forall i, arr_get (arr_set dl (mc + 1) (wrap16 65535)) i = if mc + 1 =? i then 65535 else arr_get dl i).
  { intros i. rewrite arr_get_set. unfold arr_inb. rewrite LN. destruct (Z.eqb_spec (mc + 1) i); cbn [andb]; [|reflexivity].
    rewrite (proj2 (Z.leb_le 0 (mc + 1))), (proj2 (Z.ltb_lt (mc + 1) N)) by lia. reflexivity. }
  split; [|split].
  - intros i Hi. rewrite G. destruct (mc + 1 =? i); [lia| apply HA; lia].
  - intros i Hi. rewrite G. destruct (Z.eqb_spec (mc + 1) i); [lia| apply HB; lia].
  - rewrite G. destruct (Z.eqb_spec (mc + 1) 0); [lia| reflexivity].
Qed.




