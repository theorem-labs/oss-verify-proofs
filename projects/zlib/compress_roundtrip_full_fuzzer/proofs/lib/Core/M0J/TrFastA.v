(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate / route (A) phase (b): inflate_fast of the two models (Z/InflateFast against
   spec/zmodel/InflateFast) commutes with the translation. Z/ gives inflate_fast's three errors their own message ids
   (28 / 29 / 30); spec/zmodel reuses inflate.c's: msgmap (Tr) carries one to the other. *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM Core.M0J.TrLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateFast.
Open Scope Z_scope.

(** spec/zmodel's helpers are Z/'s (the same texts over shared types): spec -> Z, as function equalities *)
Lemma h_wrap8 : ubsan_halts.ZlibSpec.zmodel.ZIface.wrap8 = ubsan_halts.Z.ZIface.wrap8. Proof. reflexivity. Qed.
Lemma h_wrap32 : ubsan_halts.ZlibSpec.zmodel.ZIface.wrap32 = ubsan_halts.Z.ZIface.wrap32. Proof. reflexivity. Qed.
Lemma h_wrap64 : ubsan_halts.ZlibSpec.zmodel.ZIface.wrap64 = ubsan_halts.Z.ZIface.wrap64. Proof. reflexivity. Qed.
Lemma h_shl32 : ubsan_halts.ZlibSpec.zmodel.ZIface.shl32 = ubsan_halts.Z.ZIface.shl32. Proof. reflexivity. Qed.
Lemma h_shl64 : ubsan_halts.ZlibSpec.zmodel.ZIface.shl64 = ubsan_halts.Z.ZIface.shl64. Proof. reflexivity. Qed.
Lemma h_arr_get : forall A, @ubsan_halts.ZlibSpec.zmodel.ZIface.arr_get A = @ubsan_halts.Z.ZIface.arr_get A. Proof.
  reflexivity. Qed.
Lemma h_arr_set : forall A, @ubsan_halts.ZlibSpec.zmodel.ZIface.arr_set A = @ubsan_halts.Z.ZIface.arr_set A. Proof.
  reflexivity. Qed.
Lemma h_zmask : ubsan_halts.ZlibSpec.zmodel.InflateFast.zmask = ubsan_halts.Z.InflateFast.zmask. Proof. reflexivity.
  Qed.
Lemma h_code_bits : ubsan_halts.ZlibSpec.zmodel.InflateState.code_bits = ubsan_halts.Z.InflateState.code_bits. Proof.
  reflexivity. Qed.
Lemma h_code_op : ubsan_halts.ZlibSpec.zmodel.InflateState.code_op = ubsan_halts.Z.InflateState.code_op. Proof.
  reflexivity. Qed.
Lemma h_code_val : ubsan_halts.ZlibSpec.zmodel.InflateState.code_val = ubsan_halts.Z.InflateState.code_val. Proof.
  reflexivity. Qed.
#[global] Hint Rewrite h_wrap8 h_wrap32 h_wrap64 h_shl32 h_shl64 h_arr_get h_arr_set h_zmask h_code_bits h_code_op
  h_code_val : trh.

Definition trFP (f : ubsan_halts.Z.InflateFast.fromptr) : ubsan_halts.ZlibSpec.zmodel.InflateFast.fromptr := match f
  with ubsan_halts.Z.InflateFast.FWin i => ubsan_halts.ZlibSpec.zmodel.InflateFast.FWin i |
  ubsan_halts.Z.InflateFast.FOut i => ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut i end.
Definition trF (f : ubsan_halts.Z.InflateFast.ffs) : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffs :=
  ubsan_halts.ZlibSpec.zmodel.InflateFast.mkF (ubsan_halts.Z.InflateFast.f_in f) (ubsan_halts.Z.InflateFast.f_out f)
    (ubsan_halts.Z.InflateFast.f_hold f) (ubsan_halts.Z.InflateFast.f_bits f) (ubsan_halts.Z.InflateFast.f_len f)
    (ubsan_halts.Z.InflateFast.f_dist f) (ubsan_halts.Z.InflateFast.f_op f) (trFP (ubsan_halts.Z.InflateFast.f_from f))
         (ubsan_halts.Z.InflateFast.f_ob f).
Definition trFX (x : ubsan_halts.Z.InflateFast.ffx) : ubsan_halts.ZlibSpec.zmodel.InflateFast.ffx :=
  ubsan_halts.ZlibSpec.zmodel.InflateFast.mkFX (ubsan_halts.Z.InflateFast.x_input x) (ubsan_halts.Z.InflateFast.x_last
    x) (ubsan_halts.Z.InflateFast.x_beg x) (ubsan_halts.Z.InflateFast.x_end x) (ubsan_halts.Z.InflateFast.x_wsize x)
    (ubsan_halts.Z.InflateFast.x_whave x) (ubsan_halts.Z.InflateFast.x_wnext x)
          (ubsan_halts.Z.InflateFast.x_window x) (ubsan_halts.Z.InflateFast.x_lmask x)
            (ubsan_halts.Z.InflateFast.x_dmask x) (ubsan_halts.Z.InflateFast.x_sane x).
Definition trFS (r : ubsan_halts.Z.InflateFast.fstep) : ubsan_halts.ZlibSpec.zmodel.InflateFast.fstep :=
  match r with ubsan_halts.Z.InflateFast.FCont f => ubsan_halts.ZlibSpec.zmodel.InflateFast.FCont (trF f) |
    ubsan_halts.Z.InflateFast.FBreak f mode msg => ubsan_halts.ZlibSpec.zmodel.InflateFast.FBreak (trF f) mode
    (option_map msgmap msg) end.

(* spec terms in Z/ terms: projections of a translation are Z/'s projections; spec setters / helpers on translations
   are translations of Z/'s *)
Lemma p_f_in : forall f, ubsan_halts.ZlibSpec.zmodel.InflateFast.f_in (trF f) = ubsan_halts.Z.InflateFast.f_in f. Proof.
  reflexivity. Qed.
Lemma p_f_out : forall f, ubsan_halts.ZlibSpec.zmodel.InflateFast.f_out (trF f) = ubsan_halts.Z.InflateFast.f_out f.
  Proof. reflexivity. Qed.
Lemma p_f_hold : forall f, ubsan_halts.ZlibSpec.zmodel.InflateFast.f_hold (trF f) = ubsan_halts.Z.InflateFast.f_hold f.
  Proof. reflexivity. Qed.
Lemma p_f_bits : forall f, ubsan_halts.ZlibSpec.zmodel.InflateFast.f_bits (trF f) = ubsan_halts.Z.InflateFast.f_bits f.
  Proof. reflexivity. Qed.
Lemma p_f_len : forall f, ubsan_halts.ZlibSpec.zmodel.InflateFast.f_len (trF f) = ubsan_halts.Z.InflateFast.f_len f.
  Proof. reflexivity. Qed.
Lemma p_f_dist : forall f, ubsan_halts.ZlibSpec.zmodel.InflateFast.f_dist (trF f) = ubsan_halts.Z.InflateFast.f_dist f.
  Proof. reflexivity. Qed.
Lemma p_f_op : forall f, ubsan_halts.ZlibSpec.zmodel.InflateFast.f_op (trF f) = ubsan_halts.Z.InflateFast.f_op f. Proof.
  reflexivity. Qed.
Lemma p_f_from : forall f, ubsan_halts.ZlibSpec.zmodel.InflateFast.f_from (trF f) = trFP
  (ubsan_halts.Z.InflateFast.f_from f). Proof. reflexivity. Qed.
Lemma p_f_ob : forall f, ubsan_halts.ZlibSpec.zmodel.InflateFast.f_ob (trF f) = ubsan_halts.Z.InflateFast.f_ob f. Proof.
  reflexivity. Qed.
Lemma p_x_input : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_input (trFX x) = ubsan_halts.Z.InflateFast.x_input
  x. Proof. reflexivity. Qed.
Lemma p_x_last : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_last (trFX x) = ubsan_halts.Z.InflateFast.x_last x.
  Proof. reflexivity. Qed.
Lemma p_x_beg : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_beg (trFX x) = ubsan_halts.Z.InflateFast.x_beg x.
  Proof. reflexivity. Qed.
Lemma p_x_end : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_end (trFX x) = ubsan_halts.Z.InflateFast.x_end x.
  Proof. reflexivity. Qed.
Lemma p_x_wsize : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wsize (trFX x) = ubsan_halts.Z.InflateFast.x_wsize
  x. Proof. reflexivity. Qed.
Lemma p_x_whave : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_whave (trFX x) = ubsan_halts.Z.InflateFast.x_whave
  x. Proof. reflexivity. Qed.
Lemma p_x_wnext : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_wnext (trFX x) = ubsan_halts.Z.InflateFast.x_wnext
  x. Proof. reflexivity. Qed.
Lemma p_x_window : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_window (trFX x) =
  ubsan_halts.Z.InflateFast.x_window x. Proof. reflexivity. Qed.
Lemma p_x_lmask : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_lmask (trFX x) = ubsan_halts.Z.InflateFast.x_lmask
  x. Proof. reflexivity. Qed.
Lemma p_x_dmask : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_dmask (trFX x) = ubsan_halts.Z.InflateFast.x_dmask
  x. Proof. reflexivity. Qed.
Lemma p_x_sane : forall x, ubsan_halts.ZlibSpec.zmodel.InflateFast.x_sane (trFX x) = ubsan_halts.Z.InflateFast.x_sane x.
  Proof. reflexivity. Qed.

Lemma s_fset_in : forall f v, ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_in (trF f) v = trF
  (ubsan_halts.Z.InflateFast.fset_in f v). Proof. reflexivity. Qed.
Lemma s_fset_out : forall f v, ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_out (trF f) v = trF
  (ubsan_halts.Z.InflateFast.fset_out f v). Proof. reflexivity. Qed.
Lemma s_fset_hold : forall f v, ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_hold (trF f) v = trF
  (ubsan_halts.Z.InflateFast.fset_hold f v). Proof. reflexivity. Qed.
Lemma s_fset_bits : forall f v, ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_bits (trF f) v = trF
  (ubsan_halts.Z.InflateFast.fset_bits f v). Proof. reflexivity. Qed.
Lemma s_fset_len : forall f v, ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_len (trF f) v = trF
  (ubsan_halts.Z.InflateFast.fset_len f v). Proof. reflexivity. Qed.
Lemma s_fset_dist : forall f v, ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_dist (trF f) v = trF
  (ubsan_halts.Z.InflateFast.fset_dist f v). Proof. reflexivity. Qed.
Lemma s_fset_op : forall f v, ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_op (trF f) v = trF
  (ubsan_halts.Z.InflateFast.fset_op f v). Proof. reflexivity. Qed.
Lemma s_fset_from : forall f v, ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_from (trF f) (trFP v) = trF
  (ubsan_halts.Z.InflateFast.fset_from f v). Proof. reflexivity. Qed.
Lemma s_fset_ob : forall f v, ubsan_halts.ZlibSpec.zmodel.InflateFast.fset_ob (trF f) v = trF
  (ubsan_halts.Z.InflateFast.fset_ob f v). Proof. reflexivity. Qed.
Lemma s_FWin : forall i, ubsan_halts.ZlibSpec.zmodel.InflateFast.FWin i = trFP (ubsan_halts.Z.InflateFast.FWin i).
  Proof. reflexivity. Qed.
Lemma s_FOut : forall i, ubsan_halts.ZlibSpec.zmodel.InflateFast.FOut i = trFP (ubsan_halts.Z.InflateFast.FOut i).
  Proof. reflexivity. Qed.
Lemma s_from_succ : forall f, ubsan_halts.ZlibSpec.zmodel.InflateFast.from_succ (trFP f) = trFP
  (ubsan_halts.Z.InflateFast.from_succ f). Proof. intros [i|i]; reflexivity. Qed.

#[global] Hint Rewrite p_f_in p_f_out p_f_hold p_f_bits p_f_len p_f_dist p_f_op p_f_from p_f_ob p_x_input p_x_last
  p_x_beg p_x_end p_x_wsize p_x_whave p_x_wnext p_x_window p_x_lmask p_x_dmask p_x_sane : trfast.
#[global] Hint Rewrite s_fset_in s_fset_out s_fset_hold s_fset_bits s_fset_len s_fset_dist s_fset_op s_fset_from
  s_fset_ob s_FWin s_FOut s_from_succ : trfast.

Ltac fnorm := cbv zeta; autorewrite with trfast trh.

(** the leaf helpers *)
Lemma s_fpull : forall x f, ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull (trFX x) (trF f) = trF
  (ubsan_halts.Z.InflateFast.fpull x f).
Proof. intros x f. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull, ubsan_halts.Z.InflateFast.fpull. fnorm.
  reflexivity. Qed.

Lemma s_fpull2_if : forall x f, ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull2_if (trFX x) (trF f) = trF
  (ubsan_halts.Z.InflateFast.fpull2_if x f).
Proof. intros x f. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.fpull2_if, ubsan_halts.Z.InflateFast.fpull2_if. fnorm.
  rewrite !s_fpull. destruct (ubsan_halts.Z.InflateFast.f_bits f <? 15); reflexivity. Qed.

Lemma s_fdrop : forall f op, ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop (trF f) op = trF
  (ubsan_halts.Z.InflateFast.fdrop f op).
Proof. intros f op. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.fdrop, ubsan_halts.Z.InflateFast.fdrop. fnorm.
  reflexivity. Qed.

Lemma s_cp1 : forall x f, ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1 (trFX x) (trF f) = trF
  (ubsan_halts.Z.InflateFast.cp1 x f).
Proof.
  intros x f. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.cp1, ubsan_halts.Z.InflateFast.cp1. fnorm. destruct
    (ubsan_halts.Z.InflateFast.f_from f) as [i|i]; cbn [trFP]; fnorm; reflexivity.
Qed.
#[global] Hint Rewrite s_fpull s_fpull2_if s_fdrop s_cp1 : trfast.

Lemma s_copy_op : forall x f, ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_op (trFX x) (trF f) = trF
  (ubsan_halts.Z.InflateFast.copy_op x f).
Proof.
  intros x f. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_op, ubsan_halts.Z.InflateFast.copy_op. rewrite p_f_op.
    symmetry. apply (tr_loopZ trF).
  intros g. fnorm. split; reflexivity.
Qed.

Lemma s_copy_while3 : forall x f, ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_while3 (trFX x) (trF f) = trF
  (ubsan_halts.Z.InflateFast.copy_while3 x f).
Proof.
  intros x f. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_while3, ubsan_halts.Z.InflateFast.copy_while3. rewrite
    p_f_len. symmetry. apply (tr_loopZ trF).
  intros g. fnorm. destruct (2 <? ubsan_halts.Z.InflateFast.f_len g); fnorm; split; reflexivity.
Qed.

Lemma s_copy_do3 : forall x f, ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_do3 (trFX x) (trF f) = trF
  (ubsan_halts.Z.InflateFast.copy_do3 x f).
Proof.
  intros x f. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_do3, ubsan_halts.Z.InflateFast.copy_do3. rewrite
    p_f_len. symmetry. apply (tr_loopZ trF).
  intros g. fnorm. split; reflexivity.
Qed.

Lemma s_copy_tail : forall x f, ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_tail (trFX x) (trF f) = trF
  (ubsan_halts.Z.InflateFast.copy_tail x f).
Proof.
  intros x f. unfold ubsan_halts.ZlibSpec.zmodel.InflateFast.copy_tail, ubsan_halts.Z.InflateFast.copy_tail. fnorm.
  destruct (negb (ubsan_halts.Z.InflateFast.f_len f =? 0)); [| reflexivity]. fnorm. destruct (1 <?
    ubsan_halts.Z.InflateFast.f_len (ubsan_halts.Z.InflateFast.cp1 x f)); fnorm; reflexivity.
Qed.
#[global] Hint Rewrite s_copy_op s_copy_while3 s_copy_do3 s_copy_tail : trfast.

Lemma s_code_at : forall s p i, ubsan_halts.ZlibSpec.zmodel.InflateState.code_at (trIS s) (trCP p) i =
  ubsan_halts.Z.InflateState.code_at s p i.
Proof. intros s [o| |] i; reflexivity. Qed.
Lemma s_is_distcode : forall s, ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode (trIS s) = trCP
  (ubsan_halts.Z.InflateState.is_distcode s). Proof. reflexivity. Qed.
Lemma s_is_lencode : forall s, ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode (trIS s) = trCP
  (ubsan_halts.Z.InflateState.is_lencode s). Proof. reflexivity. Qed.
#[global] Hint Rewrite s_is_distcode s_is_lencode s_code_at : trfast.

