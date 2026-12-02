(*         (Part D,           ): small lemmas for the K_INF / K_DEF serializer walks (dsl_serialize, ser_gzhead) on the UBSan
   image: le_bytes split, ser_u64 / ser_i64 as two ser_u32 words, the words the machine passes to dsl_ser_u32 after lw / ld /
   srai (zstep's normal forms) to the model's, one frame byte (a C1 cell) as bytes. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_serstr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** the model: ser_u64 / ser_i64 as two little-endian u32 words        *)
(* ===================================================================== *)
Lemma le_bytes_app : forall a b v, le_bytes (a + b) v = le_bytes a v ++ le_bytes b (v / 2^(8 * Z.of_nat a)).
Proof.
  induction a as [|a IH]; intros b v.
  - cbn [le_bytes Nat.add app]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.div_1_r. reflexivity.
  - cbn [le_bytes Nat.add app]. f_equal. rewrite IH. f_equal. f_equal.
    assert (P : 0 < 2 ^ (8 * Z.of_nat a)) by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.div_div by lia. f_equal.
    rewrite Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia. change (2^8) with 256. lia.
Qed.

Lemma ser_u64_split : forall x, DslState.ser_u64 x = DslState.ser_u32 x ++ DslState.ser_u32 (x / 2^32).
Proof. intros x. unfold DslState.ser_u64, DslState.ser_u32. change 8%nat with (4 + 4)%nat. rewrite le_bytes_app. reflexivity. Qed.

Lemma ser_i64_split : forall t, -2^31 <= t < 2^31 ->
  DslState.ser_i64 t = DslState.ser_u32 t ++ DslState.ser_u32 (if t <? 0 then -1 else 0).
Proof.
  intros t Ht. unfold DslState.ser_i64. change (le_bytes 8 (m64 t)) with (DslState.ser_u64 (m64 t)). rewrite ser_u64_split.
  unfold m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  f_equal; apply ser_u32_mod.
  - apply Z.mod_mod_divide. exists (2^32). reflexivity.
  - destruct (Z.ltb_spec t 0); Z.div_mod_to_equations; lia.
Qed.

(* ===================================================================== *)
(** ** the machine's words (zstep's normal forms) to the model's          *)
(* ===================================================================== *)
(** lw of a C4 cell, low word *)
Lemma lw_lo : forall v, DslState.ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 v))) = DslState.ser_u32 v.
Proof.
  intros v. rewrite ser_u32_swrap. apply ser_u32_mod. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

(** lw of an int then srai 31: the sign word *)
Lemma lw_hi : forall t, -2^31 <= t < 2^31 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (sx32 (Z_to_bv 64 t))) 31) = DslState.ser_u32 (if t <? 0 then -1 else 0).
Proof.
  intros t Ht. rewrite sx32_small by exact Ht. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (Z.div 18446744073709551616 2) with 9223372036854775808.
  rewrite Z.shiftr_div_pow2 by lia. change (2^31) with 2147483648 in *.
  destruct (Z.ltb_spec t 0); Z.div_mod_to_equations; lia.
Qed.

(** ld of a C8 cell then sext.w: the low word *)
Lemma ld_lo : forall x, DslState.ser_u32 (bv_swrap 32 (x mod 18446744073709551616 + 0)) = DslState.ser_u32 x.
Proof.
  intros x. rewrite Z.add_0_r, ser_u32_swrap. apply ser_u32_mod. change 18446744073709551616 with (2^64).
  apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

(** ld of a C8 cell then srai 32: the high word *)
Lemma ld_hi : forall x, 0 <= x < 2^64 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 32) = DslState.ser_u32 (x / 2^32).
Proof.
  intros x Hx. apply ser_u32_mod. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (Z.div 18446744073709551616 2) with 9223372036854775808.
  rewrite Z.shiftr_div_pow2 by lia. change (2^32) with 4294967296. change (2^64) with 18446744073709551616 in Hx.
  Z.div_mod_to_equations. nia.
Qed.

(** the two words of an int / of a u64, as the model's field *)
Lemma i64_words : forall t, -2^31 <= t < 2^31 ->
  DslState.ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 t))) ++ DslState.ser_u32 (Z.shiftr (bv_signed (sx32 (Z_to_bv 64 t))) 31)
  = DslState.ser_i64 t.
Proof. intros t Ht. rewrite lw_lo, (lw_hi t Ht), (ser_i64_split t Ht). reflexivity. Qed.

Lemma u64_words : forall x, 0 <= x < 2^64 ->
  DslState.ser_u32 (bv_swrap 32 (x mod 18446744073709551616 + 0)) ++ DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 32)
  = DslState.ser_u64 x.
Proof. intros x Hx. rewrite ld_lo, (ld_hi x Hx), ser_u64_split. reflexivity. Qed.

(* ===================================================================== *)
(** ** a frame byte                                                       *)
(* ===================================================================== *)
Lemma rw_cells_C1_bytes : forall m X (cs1 cs2 : list cell) (b : bv 8),
  rw_cells psegs m X (cs1 ++ C1 b :: cs2) -> bytes_at psegs m (X + Z.of_nat (cells_size cs1)) [b].
Proof.
  intros m X cs1 cs2 b H. pose proof (proj2 (proj1 (rw_cells_app psegs m X cs1 (C1 b :: cs2)) H)) as H2.
  pose proof (proj1 (proj1 (rw_cells_app psegs m _ [C1 b] cs2) H2)) as H3.
  exact (rw_cells_bytes_at psegs m _ [C1 b] H3).
Qed.
