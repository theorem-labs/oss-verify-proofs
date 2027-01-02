(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVprintfTailA GzipRuntimePinA GzipPrintShadowA.
Local Open Scope Z_scope.
Local Notation image := DASImg.psegsAS.

Lemma keep loc m m' tp W :
  GzipRuntimePinA.pin image loc m tp -> munch W m m' -> wmono image m m' ->
  (forall a, GzipRuntimePinA.region loc tp a -> outside W a) ->
  GzipRuntimePinA.pin image loc m' tp.
Proof.
  intros (locale & (layout & bytes) & prefix) writes mono away.
  split; [eapply GzVprintfTailA.gzv_lpin_keepA; [exact locale|exact writes|exact mono|intros a hit;apply away;now left]|].
  split.
  - split; [exact layout|].
    eapply (DrvAgree.bytes_at_magree image _ m m' _ _ (DrvAgree.magree_of_munch image W m m' writes mono) bytes).
    intros a bound. apply away. left. right. cbn in bound; lia.
  - eapply Shadow.unpoisoned_agree; [exact prefix|]. intros y part.
    change (GzipPrintShadowA.prefix_byte y) in part.
    apply writes; rewrite wa_unsigned by exact (proj1 (GzipPrintShadowA.prefix_bounds y part)).
    apply away; now right.
Qed.
