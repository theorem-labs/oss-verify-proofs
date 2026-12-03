(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflInvMain to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/DeflInvMain.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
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

 
Theorem deflate_DI : deflate_safe_stmtG.
Proof. exact (deflate_safeG tfb_safe_holds tfb_room_holds). Qed.



Definition deflate_DI_2048 s0 zc flush (H : 2048 <= ds_lit_bufsize s0 * 4) :=
  deflate_DI s0 zc flush (Z.le_trans 512 2048 _ ltac:(lia) H).
