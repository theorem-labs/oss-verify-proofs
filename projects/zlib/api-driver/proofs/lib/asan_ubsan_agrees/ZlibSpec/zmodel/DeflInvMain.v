(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  TreeModel FillWinModel SendModel CompressModel DeflRoom OverlayFBS OverlayFlush OverlayNeed OverlayTFB
  RefFlushBlk11 RefDeflateRel RefDeflateSafe DeflateInv DeflInvFbo DeflInvCore PblFBS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Theorem tfb_safe_holds : tfb_safe_stmt.
Proof.
  intros syms s buf len last FB HL.
  apply (tfb_safe_need syms s buf len last FB).
  apply (dyn_need_128 syms s buf len last FB). unfold LS. exact HL.
Qed.

Theorem tfb_room_holds : tfb_room_stmt.
Proof.
  intros syms s buf len last FB HL.
  apply (tfb_room_need syms s buf len last FB).
  apply (dyn_need_128 syms s buf len last FB). unfold LS. exact HL.
Qed.

(* [comment removed for export] *)
Theorem deflate_DI : deflate_safe_stmtG.
Proof. exact (deflate_safeG tfb_safe_holds tfb_room_holds). Qed.

(*         (the PBL threading): deflate_DI under its old `2048 <=` premise, for the replayed proofs of the fixed-size
   lanes (spec/FlushBound ..) that pass a 2048 fact; their terms cite this name in place of deflate_DI *)
Definition deflate_DI_2048 s0 zc flush (H : 2048 <= ds_lit_bufsize s0 * 4) :=
  deflate_DI s0 zc flush (Z.le_trans 512 2048 _ ltac:(lia) H).

(* [comment removed for export] *)

(* [comment removed for export] *)
