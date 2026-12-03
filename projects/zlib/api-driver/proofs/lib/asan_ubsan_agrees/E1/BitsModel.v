(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Lemma lor_mod_pow2 : forall a b n, 0 <= n ->
  (Z.lor a b) mod 2 ^ n = Z.lor (a mod 2 ^ n) (b mod 2 ^ n).
Proof.
  intros a b n Hn. rewrite <- !Z.land_ones by lia. apply Z.land_lor_distr_l.
Qed.

Lemma mod_pow2_mod_pow2 : forall x m n, 0 <= n <= m -> (x mod 2 ^ m) mod 2 ^ n = x mod 2 ^ n.
Proof.
  intros x m n H. apply Z.mod_mod_divide.
  exists (2 ^ (m - n)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma wrap16_mod' : forall z, wrap16 z = z mod 2 ^ 16.
Proof. intros. rewrite wrap16_mod. reflexivity. Qed.
Lemma wrap8_mod' : forall z, wrap8 z = z mod 2 ^ 8.
Proof. intros. rewrite wrap8_mod. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma zaluw_sll_mod16 : forall a b, (zaluw ALU_SLL a b) mod 2 ^ 16 = (a * 2 ^ (b mod 32)) mod 2 ^ 16.
Proof.
  intros a b. rewrite <- (mod_pow2_mod_pow2 (zaluw ALU_SLL a b) 32 16) by lia.
  rewrite zaluw_sll_mod32. apply mod_pow2_mod_pow2. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma wrap8_land255 : forall w, wrap8 (Z.land w 255) = wrap8 w.
Proof. intros w. unfold wrap8. rewrite <- Z.land_assoc. rewrite Z.land_diag. reflexivity. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma pending_buf_set_pending : forall s n, ds_pending_buf (set_pending s n) = ds_pending_buf s.
Proof. intros. reflexivity. Qed.
Lemma pending_set_pending_buf : forall s a, ds_pending (set_pending_buf s a) = ds_pending s.
Proof. intros. reflexivity. Qed.
Lemma pending_buf_set_bi_buf : forall s v, ds_pending_buf (set_bi_buf s v) = ds_pending_buf s.
Proof. intros. reflexivity. Qed.
Lemma pending_set_bi_buf : forall s v, ds_pending (set_bi_buf s v) = ds_pending s.
Proof. intros. reflexivity. Qed.

(* [comment removed for export] *)
Lemma put_byte_eq : forall s c,
  put_byte s c = set_pending_buf (set_pending s (ds_pending s + 1))
                                 (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 c)).
Proof. intros. reflexivity. Qed.

(* [comment removed for export] *)
End FXG.
