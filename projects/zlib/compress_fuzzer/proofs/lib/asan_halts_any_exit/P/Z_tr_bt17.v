
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 4 lemmas that no proof uses are taken out; files that nothing here uses are no
   longer loaded; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_scan1 Z_tr_cb3 Z_tr_bt1 Z_tr_bt2 Z_tr_bt12 Z_tr_bt13 Z_tr_bt14 Z_tr_bt16.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel TreeModel BuildTreeModel GenBitlenModel GenCodesModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition eqm (a b : Z) : Prop := a mod 2 ^ 16 = b mod 2 ^ 16.
Lemma eqm_refl : forall a, eqm a a. Proof. intros. reflexivity. Qed.
Lemma eqm_add : forall a a' b b', eqm a a' -> eqm b b' -> eqm (a + b) (a' + b').
Proof. unfold eqm. intros a a' b b' H1 H2. rewrite Zplus_mod, H1, H2, <- Zplus_mod. reflexivity. Qed.
Lemma eqm_addc : forall a a' b b', eqm a b' -> eqm b a' -> eqm (a + b) (a' + b').
Proof. intros a a' b b' H1 H2. rewrite (Z.add_comm a' b'). apply eqm_add; assumption. Qed.
Lemma eqm_mul2 : forall a a', eqm a a' -> eqm (a * 2) (a' * 2 ^ 1).
Proof. unfold eqm. intros a a' H. change (2 ^ 1) with 2. rewrite Zmult_mod, H, <- Zmult_mod. reflexivity. Qed.
Lemma eqm_shl1 : forall a a', eqm a a' -> eqm (Z.shiftl a 1) (a' * 2 ^ 1).
Proof. intros a a' H. rewrite Z.shiftl_mul_pow2 by lia. unfold eqm. rewrite Zmult_mod, H, <- Zmult_mod. reflexivity. Qed.
Lemma eqm_mod64 : forall a a', eqm a a' -> eqm (a mod 18446744073709551616) a'.
Proof. unfold eqm. intros a a' H. rewrite lo16_mod64. exact H. Qed.
Lemma eqm_uwz : forall a a', eqm a a' -> eqm (bv_unsigned (wz a)) a'.
Proof. unfold eqm. intros a a' H. rewrite lo16_unsigned_wz. exact H. Qed.
Lemma eqm_sx16 : forall a a', eqm a a' -> eqm (bv_unsigned (sx16 (wz a))) a'.
Proof. unfold eqm. intros a a' H. rewrite lo16_sx16, lo16_unsigned_wz. exact H. Qed.
Lemma eqm_zx16 : forall a a', eqm a a' -> eqm (bv_unsigned (zx16 (wz a))) a'.
Proof. unfold eqm. intros a a' H. rewrite lo16_zx16, lo16_unsigned_wz. exact H. Qed.

Ltac eqm_go := first
  [ apply eqm_refl
  | apply eqm_mod64; eqm_go
  | apply eqm_shl1; eqm_go
  | apply eqm_mul2; eqm_go
  | apply eqm_sx16; eqm_go
  | apply eqm_zx16; eqm_go
  | apply eqm_uwz; eqm_go
  | apply eqm_add; eqm_go
  | apply eqm_addc; eqm_go ].

Lemma NC_get : forall blc k, (forall i, 0 <= i < 16 -> 0 <= arr_get blc i < 65536) -> 1 <= k <= 15 ->
  arr_get (NC blc) k = wrap16 (gcode (arr_get blc) (Z.to_nat k)).
Proof. intros blc k RB Hk. destruct (NC_spec blc RB) as [_ E]. rewrite <- (E (Z.to_nat k)) by lia. f_equal. lia. Qed.

Lemma le2_eqm_NC : forall blc (w : word) k, (forall i, 0 <= i < 16 -> 0 <= arr_get blc i < 65536) -> 1 <= k <= 15 ->
  eqm (bv_unsigned w) (gcode (arr_get blc) (Z.to_nat k)) -> le2 w = le2 (wz (arr_get (NC blc) k)).
Proof.
  intros blc w k RB Hk E. apply le2_wz_mod. rewrite (NC_get blc k RB Hk). rewrite wrap16_mod. rewrite lo16_idem. exact E.
Qed.

Lemma le2_of_bytes : forall j : list byte, length j = 2%nat -> exists w0 : word, le2 w0 = j.
Proof.
  intros [|x [|y [|z l]]] H; try discriminate.
  exists (wz (bv_unsigned x + 256 * bv_unsigned y)).
  pose proof (bv_unsigned_in_range 8 x) as Rx. pose proof (bv_unsigned_in_range 8 y) as Ry. unfold bv_modulus in Rx, Ry. cbn in Rx, Ry.
  unfold le2. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z_to_le_bytes].
  rewrite Z.mod_small by (cbn; lia).
  f_equal; [| f_equal]; apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus.
  - change (2 ^ Z.of_N 8) with 256. Z.div_mod_to_equations. lia.
  - change (2 ^ Z.of_N 8) with 256. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256. Z.div_mod_to_equations. lia.
Qed.

Lemma zseq_16 : zseq 16 = [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15]. Proof. reflexivity. Qed.

Definition ncR (L : dlay) (a0 a1 a2 a3 a4 a5 a6 a7 : word) (ra sp gp tp t0 t1 t2 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (wz (dl_As L + 2976)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Definition nc_phase_post (L : dlay) (BC : arr) (ra sp gp tp t0 t1 t2 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 a4 a5 a6 a7 w0 m',
    ms' = MS (ncR L a0 a1 a2 a3 a4 a5 a6 a7 ra sp gp tp t0 t1 t2 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1c21c) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp + 8, bv_unsigned sp + 40)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' (bv_unsigned sp + 8) (u16s (ncl w0 (NC BC))).

Ltac eqmk := cbn [gcode Z.of_nat Pos.of_succ_nat Pos.succ]; eqm_go.

Definition gcs_post (s : deflate_state) (t : tree_id) (L : dlay) (T N mc : Z) (DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state)
    (ra sp gp tp t2 s1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 a0 a1 a2 a3 a4 a5 a6 a7 s3x FC' junk' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz (dl_As L + 2976)) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz T) s3x s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz 0x1c290) fc None m' (seg_rom psegs)
    /\ munch (Wgc T N sp) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' T (u16s (avct FC' DL N)) /\ rw_cells psegs m' (bv_unsigned sp + 8) [CB 32 junk']
    /\ R = bt_upd s t FC' DL HP HL HM DP BC OL SL MC /\ arr_len FC' = N.
