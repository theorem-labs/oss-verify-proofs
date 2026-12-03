(* unit-d           , M0 inflate / route (A) phase (b): inflate_fast of the two models (Z/InflateFast against
   spec/zmodel/InflateFast) commutes with the translation. Z/ gives inflate_fast's three errors their own message ids
   (28 / 29 / 30); spec/zmodel reuses inflate.c's: msgmap (Tr) carries one to the other. *)

From Stdlib Require Import ZArith List Bool FunctionalExtensionality.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Module ZF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Module SF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Open Scope Z_scope.

(** spec/zmodel's helpers are Z/'s (the same texts over shared types): spec -> Z, as function equalities *)
Lemma h_wrap8 : SI.wrap8 = ZI.wrap8. Proof. reflexivity. Qed.
Lemma h_wrap32 : SI.wrap32 = ZI.wrap32. Proof. reflexivity. Qed.
Lemma h_wrap64 : SI.wrap64 = ZI.wrap64. Proof. reflexivity. Qed.
Lemma h_shl32 : SI.shl32 = ZI.shl32. Proof. reflexivity. Qed.
Lemma h_shl64 : SI.shl64 = ZI.shl64. Proof. reflexivity. Qed.
Lemma h_arr_get : forall A, @SI.arr_get A = @ZI.arr_get A. Proof. reflexivity. Qed.
Lemma h_arr_set : forall A, @SI.arr_set A = @ZI.arr_set A. Proof. reflexivity. Qed.
Lemma h_zmask : SF.zmask = ZF.zmask. Proof. reflexivity. Qed.
Lemma h_code_bits : SS.code_bits = ZS.code_bits. Proof. reflexivity. Qed.
Lemma h_code_op : SS.code_op = ZS.code_op. Proof. reflexivity. Qed.
Lemma h_code_val : SS.code_val = ZS.code_val. Proof. reflexivity. Qed.
#[global] Hint Rewrite h_wrap8 h_wrap32 h_wrap64 h_shl32 h_shl64 h_arr_get h_arr_set h_zmask h_code_bits h_code_op
  h_code_val : trh.

Definition trFP (f : ZF.fromptr) : SF.fromptr := match f with ZF.FWin i => SF.FWin i | ZF.FOut i => SF.FOut i end.
Definition trF (f : ZF.ffs) : SF.ffs :=
  SF.mkF (ZF.f_in f) (ZF.f_out f) (ZF.f_hold f) (ZF.f_bits f) (ZF.f_len f) (ZF.f_dist f) (ZF.f_op f) (trFP (ZF.f_from f))
         (ZF.f_ob f).
Definition trFX (x : ZF.ffx) : SF.ffx :=
  SF.mkFX (ZF.x_input x) (ZF.x_last x) (ZF.x_beg x) (ZF.x_end x) (ZF.x_wsize x) (ZF.x_whave x) (ZF.x_wnext x)
          (ZF.x_window x) (ZF.x_lmask x) (ZF.x_dmask x) (ZF.x_sane x).
Definition trFS (r : ZF.fstep) : SF.fstep :=
  match r with ZF.FCont f => SF.FCont (trF f) | ZF.FBreak f mode msg => SF.FBreak (trF f) mode (option_map msgmap msg) end.

(* spec terms in Z/ terms: projections of a translation are Z/'s projections; spec setters / helpers on translations
   are translations of Z/'s *)
Lemma p_f_in : forall f, SF.f_in (trF f) = ZF.f_in f. Proof. reflexivity. Qed.
Lemma p_f_out : forall f, SF.f_out (trF f) = ZF.f_out f. Proof. reflexivity. Qed.
Lemma p_f_hold : forall f, SF.f_hold (trF f) = ZF.f_hold f. Proof. reflexivity. Qed.
Lemma p_f_bits : forall f, SF.f_bits (trF f) = ZF.f_bits f. Proof. reflexivity. Qed.
Lemma p_f_len : forall f, SF.f_len (trF f) = ZF.f_len f. Proof. reflexivity. Qed.
Lemma p_f_dist : forall f, SF.f_dist (trF f) = ZF.f_dist f. Proof. reflexivity. Qed.
Lemma p_f_op : forall f, SF.f_op (trF f) = ZF.f_op f. Proof. reflexivity. Qed.
Lemma p_f_from : forall f, SF.f_from (trF f) = trFP (ZF.f_from f). Proof. reflexivity. Qed.
Lemma p_f_ob : forall f, SF.f_ob (trF f) = ZF.f_ob f. Proof. reflexivity. Qed.
Lemma p_x_input : forall x, SF.x_input (trFX x) = ZF.x_input x. Proof. reflexivity. Qed.
Lemma p_x_last : forall x, SF.x_last (trFX x) = ZF.x_last x. Proof. reflexivity. Qed.
Lemma p_x_beg : forall x, SF.x_beg (trFX x) = ZF.x_beg x. Proof. reflexivity. Qed.
Lemma p_x_end : forall x, SF.x_end (trFX x) = ZF.x_end x. Proof. reflexivity. Qed.
Lemma p_x_wsize : forall x, SF.x_wsize (trFX x) = ZF.x_wsize x. Proof. reflexivity. Qed.
Lemma p_x_whave : forall x, SF.x_whave (trFX x) = ZF.x_whave x. Proof. reflexivity. Qed.
Lemma p_x_wnext : forall x, SF.x_wnext (trFX x) = ZF.x_wnext x. Proof. reflexivity. Qed.
Lemma p_x_window : forall x, SF.x_window (trFX x) = ZF.x_window x. Proof. reflexivity. Qed.
Lemma p_x_lmask : forall x, SF.x_lmask (trFX x) = ZF.x_lmask x. Proof. reflexivity. Qed.
Lemma p_x_dmask : forall x, SF.x_dmask (trFX x) = ZF.x_dmask x. Proof. reflexivity. Qed.
Lemma p_x_sane : forall x, SF.x_sane (trFX x) = ZF.x_sane x. Proof. reflexivity. Qed.

Lemma s_fset_in : forall f v, SF.fset_in (trF f) v = trF (ZF.fset_in f v). Proof. reflexivity. Qed.
Lemma s_fset_out : forall f v, SF.fset_out (trF f) v = trF (ZF.fset_out f v). Proof. reflexivity. Qed.
Lemma s_fset_hold : forall f v, SF.fset_hold (trF f) v = trF (ZF.fset_hold f v). Proof. reflexivity. Qed.
Lemma s_fset_bits : forall f v, SF.fset_bits (trF f) v = trF (ZF.fset_bits f v). Proof. reflexivity. Qed.
Lemma s_fset_len : forall f v, SF.fset_len (trF f) v = trF (ZF.fset_len f v). Proof. reflexivity. Qed.
Lemma s_fset_dist : forall f v, SF.fset_dist (trF f) v = trF (ZF.fset_dist f v). Proof. reflexivity. Qed.
Lemma s_fset_op : forall f v, SF.fset_op (trF f) v = trF (ZF.fset_op f v). Proof. reflexivity. Qed.
Lemma s_fset_from : forall f v, SF.fset_from (trF f) (trFP v) = trF (ZF.fset_from f v). Proof. reflexivity. Qed.
Lemma s_fset_ob : forall f v, SF.fset_ob (trF f) v = trF (ZF.fset_ob f v). Proof. reflexivity. Qed.
Lemma s_FWin : forall i, SF.FWin i = trFP (ZF.FWin i). Proof. reflexivity. Qed.
Lemma s_FOut : forall i, SF.FOut i = trFP (ZF.FOut i). Proof. reflexivity. Qed.
Lemma s_from_succ : forall f, SF.from_succ (trFP f) = trFP (ZF.from_succ f). Proof. intros [i|i]; reflexivity. Qed.

#[global] Hint Rewrite p_f_in p_f_out p_f_hold p_f_bits p_f_len p_f_dist p_f_op p_f_from p_f_ob p_x_input p_x_last
  p_x_beg p_x_end p_x_wsize p_x_whave p_x_wnext p_x_window p_x_lmask p_x_dmask p_x_sane : trfast.
#[global] Hint Rewrite s_fset_in s_fset_out s_fset_hold s_fset_bits s_fset_len s_fset_dist s_fset_op s_fset_from
  s_fset_ob s_FWin s_FOut s_from_succ : trfast.

Ltac fnorm := cbv zeta; autorewrite with trfast trh.

(** the leaf helpers *)
Lemma s_fpull : forall x f, SF.fpull (trFX x) (trF f) = trF (ZF.fpull x f).
Proof. intros x f. unfold SF.fpull, ZF.fpull. fnorm. reflexivity. Qed.

Lemma s_fpull2_if : forall x f, SF.fpull2_if (trFX x) (trF f) = trF (ZF.fpull2_if x f).
Proof. intros x f. unfold SF.fpull2_if, ZF.fpull2_if. fnorm. rewrite !s_fpull. destruct (ZF.f_bits f <? 15); reflexivity. Qed.

Lemma s_fdrop : forall f op, SF.fdrop (trF f) op = trF (ZF.fdrop f op).
Proof. intros f op. unfold SF.fdrop, ZF.fdrop. fnorm. reflexivity. Qed.

Lemma s_cp1 : forall x f, SF.cp1 (trFX x) (trF f) = trF (ZF.cp1 x f).
Proof.
  intros x f. unfold SF.cp1, ZF.cp1. fnorm. destruct (ZF.f_from f) as [i|i]; cbn [trFP]; fnorm; reflexivity.
Qed.
#[global] Hint Rewrite s_fpull s_fpull2_if s_fdrop s_cp1 : trfast.

Lemma s_copy_op : forall x f, SF.copy_op (trFX x) (trF f) = trF (ZF.copy_op x f).
Proof.
  intros x f. unfold SF.copy_op, ZF.copy_op. rewrite p_f_op. symmetry. apply (tr_loopZ trF).
  intros g. fnorm. split; reflexivity.
Qed.

Lemma s_copy_while3 : forall x f, SF.copy_while3 (trFX x) (trF f) = trF (ZF.copy_while3 x f).
Proof.
  intros x f. unfold SF.copy_while3, ZF.copy_while3. rewrite p_f_len. symmetry. apply (tr_loopZ trF).
  intros g. fnorm. destruct (2 <? ZF.f_len g); fnorm; split; reflexivity.
Qed.

Lemma s_copy_do3 : forall x f, SF.copy_do3 (trFX x) (trF f) = trF (ZF.copy_do3 x f).
Proof.
  intros x f. unfold SF.copy_do3, ZF.copy_do3. rewrite p_f_len. symmetry. apply (tr_loopZ trF).
  intros g. fnorm. split; reflexivity.
Qed.

Lemma s_copy_tail : forall x f, SF.copy_tail (trFX x) (trF f) = trF (ZF.copy_tail x f).
Proof.
  intros x f. unfold SF.copy_tail, ZF.copy_tail. fnorm.
  destruct (negb (ZF.f_len f =? 0)); [| reflexivity]. fnorm. destruct (1 <? ZF.f_len (ZF.cp1 x f)); fnorm; reflexivity.
Qed.
#[global] Hint Rewrite s_copy_op s_copy_while3 s_copy_do3 s_copy_tail : trfast.

Lemma s_code_at : forall s p i, SS.code_at (trIS s) (trCP p) i = ZS.code_at s p i.
Proof. intros s [o| |] i; reflexivity. Qed.
Lemma s_is_distcode : forall s, SS.is_distcode (trIS s) = trCP (ZS.is_distcode s). Proof. reflexivity. Qed.
Lemma s_is_lencode : forall s, SS.is_lencode (trIS s) = trCP (ZS.is_lencode s). Proof. reflexivity. Qed.
#[global] Hint Rewrite s_is_distcode s_is_lencode s_code_at : trfast.

