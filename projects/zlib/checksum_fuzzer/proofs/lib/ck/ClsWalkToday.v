(* SPDX-License-Identifier: MIT *)
(** * ck/ClsWalkToday: the classifier walk statement W7 from ClsW/

    [cls_walk_today] is [Walks.cls_walk_stmt] (accepts_all of
    [Images.classifier_a_asan]), proved by
    [ubsan_agrees_alloc_forced_only/ClsW/Cls/ClassifierWalks.ClsAccept.cls_accepts_all]. That
    lemma is about its own image [cls_image] (the image module of
    the UBSan classifier build) and its own copy of [accepts_all]; both
    are [Walks.cls_walk_stmt] by conversion, because the classifier images
    of all builds hold the same segments ([OTops.cls_a_ubsan_is]).

    No axiom, no parameter, no unfinished proof. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Walks.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ubsan_agrees_alloc_forced_only.ClsW.Cls Require ClassifierWalks.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Theorem cls_walk_today : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.Walks.cls_walk_stmt.
Proof.
  exact ClassifierWalks.ClsAccept.cls_accepts_all.
Qed.
