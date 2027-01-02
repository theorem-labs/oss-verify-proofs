(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 a867b3eee01dcc969f9a900e12d647b8 *)
                                               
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
  ubsan_halts.P.Z_tr_bt12 Asan.P.Z_tr_bt13 Asan.P.Z_tr_bt14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.TreeModel
  ubsan_halts.Z.BuildTreeModel ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.GenCodesModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma gc2_model : forall s t FC DL HP HL HM DP BC OL SL MC f nc mc n R,
  R = gen_codes_loop2 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc n -> n <= mc ->
  R = (if arr_get DL n =? 0 then gen_codes_loop2 f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc (n + 1)
       else gen_codes_loop2 f (bt_upd s t (arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) DL HP HL HM DP BC OL SL MC) t
              (arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1))) mc (n + 1)).
Proof.
  intros until R. intros ER Hn.
  rewrite <- (bt_set_tree_fc s t FC DL HP HL HM DP BC OL SL MC FC) in ER. rewrite loop2_S in ER.
  rewrite (proj2 (Z.leb_le n mc) Hn) in ER. cbv zeta in ER. rewrite !bt_Len in ER. rewrite !bt_set_tree_fc in ER. exact ER.
Qed.

Lemma gc2_out : forall f X t nc mc n, mc < n -> gen_codes_loop2 f X t nc mc n = X.
Proof. intros. apply loop2_out. assumption. Qed.

Definition res_ok (r l : Z) : Prop := 0 <= r < 2 ^ (16 - l).
Lemma res_ok_0 : forall l, 1 <= l <= 15 -> res_ok 0 l.
Proof. intros l H. unfold res_ok. split; [lia|]. apply Z.pow_pos_nonneg; lia. Qed.
Lemma res_ok_lor : forall c r l, 1 <= l <= 15 -> res_ok r l -> 0 <= Z.lor (c mod 2 ^ 1) r < 2 ^ 31.
Proof.
  intros c r l Hl H. unfold res_ok in H.
  assert (B : 1 < 2 ^ (16 - l)) by (apply (Z.pow_gt_1 2); lia).
  pose proof (lor_bit_bound r c (16 - l) ltac:(lia) H B) as X.
  assert (2 ^ (16 - l) <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia). lia.
Qed.
Lemma res_ok_step : forall c r l, 2 <= l <= 15 -> res_ok r l -> res_ok (Z.lor (c mod 2 ^ 1) r * 2 ^ 1) (l - 1).
Proof.
  intros c r l Hl H. unfold res_ok in *.
  assert (B : 1 < 2 ^ (16 - l)) by (apply (Z.pow_gt_1 2); lia).
  pose proof (lor_bit_bound r c (16 - l) ltac:(lia) H B) as X.
  replace (16 - (l - 1)) with (16 - l + 1) by lia. rewrite Z.pow_add_r by lia. lia.
Qed.

Lemma res_ok_bound : forall r l, 1 <= l <= 15 -> res_ok r l -> 0 <= r < 65536.
Proof. intros r l Hl H. unfold res_ok in H. assert (2 ^ (16 - l) <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia). lia. Qed.
Lemma srliw1 : forall c, 0 <= c < 65536 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 1) = c / 2 ^ 1.
Proof.
  intros c Hc. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. rewrite Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia. apply bv_swrap32_id. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia.
Qed.

Definition gcR (T n mc1 : Z) (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 s0 s1 (wz n) (wz (bv_unsigned sp + 8)) (wz mc1) (wz 1) a4 a5 a6 a7
      (wz T) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.



Definition ncl (w0 : word) (nc : arr) : list word := upd (av16 nc 16) 0 w0.
Lemma ncl_length : forall w0 nc, length (ncl w0 nc) = 16%nat.
Proof. intros. unfold ncl. rewrite upd_length, av16_length. reflexivity. Qed.
Lemma ncl_zlength : forall w0 nc, Z.of_nat (length (u16s (ncl w0 nc))) = 32.
Proof. intros. rewrite u16s_length, ncl_length. reflexivity. Qed.
Lemma ncl_nth : forall w0 nc i, 1 <= i < 16 -> nth_error (ncl w0 nc) (Z.to_nat i) = Some (wz (arr_get nc i)).
Proof. intros w0 nc i Hi. unfold ncl. rewrite nth_error_upd_other by lia. apply av16_nth. lia. Qed.
Lemma upd_comm : forall {X} (l : list X) i j (x y : X), i <> j -> upd (upd l i x) j y = upd (upd l j y) i x.
Proof. intros X l. induction l as [|h l IH]; intros [|i] [|j] x y H; cbn [upd]; try reflexivity; [lia|]. f_equal. apply IH. lia. Qed.


Notation Wgc T N sp := [(T%Z, (T + 4 * N)%Z); (bv_unsigned sp + 8, bv_unsigned sp + 40)] (only parsing).




Lemma gc2_model' : forall s t FC DL HP HL HM DP BC OL SL MC f nc mc n R,
  R = gen_codes_loop2 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc n -> n <= mc ->
  R = gen_codes_loop2 f (bt_upd s t (if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) DL HP HL HM DP BC OL SL MC) t
        (if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1))) mc (n + 1).
Proof. intros until R. intros ER Hn. pose proof (gc2_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ER Hn) as E. destruct (arr_get DL n =? 0); exact E. Qed.


