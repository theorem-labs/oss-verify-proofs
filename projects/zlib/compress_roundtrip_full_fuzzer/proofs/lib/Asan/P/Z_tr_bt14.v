(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 4f2f3bc0bb79afbe24327bf4d0723f20 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Asan.P.Z_tr_bt_iface Core.P.Z_tr_kit Core.P.Z_tr_rod
  Asan.P.Z_tr_emit Asan.P.Z_tr_scan1 Asan.P.Z_tr_cb3 Asan.P.Z_tr_bt1 Asan.P.Z_tr_bt2 Asan.P.Z_tr_bt10
  ubsan_halts.P.Z_tr_bt12 Asan.P.Z_tr_bt13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.TreeModel
  ubsan_halts.Z.BuildTreeModel ubsan_halts.Z.GenBitlenModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma find_char : forall t s FC DL HP HL HM DP BC OL SL MC ML r,
  r = gen_bitlen_find (Z.to_nat ML) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) (ML - 1) -> 0 <= r -> 0 <= ML ->
  r <= ML - 1 /\ (forall j, r < j <= ML - 1 -> arr_get BC j = 0) /\ arr_get BC r <> 0.
Proof.
  intros until r. intros Er Hr HML. rewrite Er in Hr.
  destruct (find_spec (Z.to_nat ML) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) (ML - 1) Hr) as (A & B & C). rewrite <- Er in A, B, C, Hr.
  split; [exact A|]. split.
  - intros j Hj. rewrite <- (bt_bl_count_get s t FC DL HP HL HM DP BC OL SL MC j). apply B. exact Hj.
  - destruct C as [C|C]; [exfalso; lia|]. rewrite bt_bl_count_get in C. exact C.
Qed.

Lemma lor_hi32 : forall x, 0 <= x -> Z.lor 4294967295 (x * 4294967296) = x * 4294967296 + 4294967295.
Proof.
  intros x Hx. rewrite Z.add_comm. symmetry. apply Z.add_nocarry_lor.
  change 4294967295 with (Z.ones 32). rewrite Z.land_comm, Z.land_ones by lia. change (2^32) with 4294967296. apply Z.mod_mul. lia.
Qed.

Definition gl2R (L : dlay) (T ovf mc ML : Z) (ra sp gp tp t0 t1 t2 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (wz (dl_As L + 2976)) (wz (dl_As L + 2976 + ML * 2)) (wz ovf) (wz 18446744069414584320) (wz (dl_As L + 2976 + ML * 2)) (wz ((ML + 1) * 4294967296)) (wz 2) a5 a6 a7
      (wz T) (wz mc) (wz (dl_As L + 5300)) s5 s6 (wz T) (wz mc) (wz ML) s10 s11 t3 t4 t5 t6.

Lemma wz_sub32 : forall x, wz (x * 4294967296 + 18446744069414584320) = wz ((x - 1) * 4294967296).
Proof.
  intros x. apply Z_to_bv_eqm. replace (x * 4294967296 + 18446744069414584320) with ((x - 1) * 4294967296 + 1 * 2^64) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Definition gl2fR (L : dlay) (T ovf mc ML A0 A6 : Z) (a7 : word) (ra sp gp tp t0 t1 t2 s5 s6 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (wz (dl_As L + 2976)) (wz (dl_As L + 2976 + ML * 2)) (wz A0) (wz 18446744069414584320) (wz (dl_As L + 2976 + ML * 2))
      (wz ((ML + 1) * 4294967296)) (wz 2) (wz ovf) (wz A6) a7
      (wz T) (wz mc) (wz (dl_As L + 5300)) s5 s6 (wz T) (wz mc) (wz ML) s10 s11 t3 t4 t5 t6.


Lemma shr31 : forall x, 0 <= x -> Z.shiftr (x * 4294967296) 31 = x * 2.
Proof. intros. rewrite Z.shiftr_div_pow2 by lia. change (2^31) with 2147483648. replace (x * 4294967296) with (x * 2 * 2147483648) by lia. apply Z.div_mul. lia. Qed.
Lemma le2_wrap16 : forall x y, x = y -> le2 (wz x) = le2 (wz (wrap16 y)).
Proof. intros x y ->. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem. reflexivity. Qed.

Notation Wg2 L := [(dl_As L + 2976, dl_As L + 3008)] (only parsing).



Lemma bl_adj_len : forall ML BC r, arr_len (bl_adj ML BC r) = arr_len BC.
Proof. intros. unfold bl_adj. rewrite !arr_len_set. reflexivity. Qed.
Lemma arr_set_range16 : forall (a : arr) i v n, (forall j, 0 <= j < n -> 0 <= arr_get a j < 65536) -> forall j, 0 <= j < n -> 0 <= arr_get (arr_set a i (wrap16 v)) j < 65536.
Proof.
  intros a i v n H j Hj. rewrite arr_get_set. destruct ((i =? j) && arr_inb a i); [apply SendModel.wrap16_range'| apply H; exact Hj].
Qed.
Lemma bl_adj_range : forall ML BC r, (forall j, 0 <= j < 16 -> 0 <= arr_get BC j < 65536) -> forall j, 0 <= j < 16 -> 0 <= arr_get (bl_adj ML BC r) j < 65536.
Proof. intros ML BC r H. unfold bl_adj. apply arr_set_range16. apply arr_set_range16. apply arr_set_range16. exact H. Qed.


