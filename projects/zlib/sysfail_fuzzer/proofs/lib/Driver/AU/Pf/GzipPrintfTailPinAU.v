(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInterceptorPointerAU GzipRuntimePinAU GzipPrintShadowAU.
Local Open Scope Z_scope.
Local Notation image := DAUSImg.psegsAUS.

Local Lemma keep_locale : forall (LOCPS : Z) (m m' : word -> option byte) (tp : word) (W : list (Z * Z)),
  GzCallAU.gz_locale_pinA image LOCPS m tp ->
  munch W m m' -> wmono image m m' ->
  (forall a, bv_unsigned tp - 48 <= a < bv_unsigned tp - 40 \/ LOCPS + 40 <= a < LOCPS + 48 -> outside W a) ->
  GzCallAU.gz_locale_pinA image LOCPS m' tp.
Proof.
  intros LOCPS m m' tp W (T & LR & C1 & (c & C2) & R) MU WM HO.
  pose proof (DrvAgree.magree_of_munch image W m m' MU WM) as MG.
  split; [exact T |]. split; [exact LR |]. split; [| split; [exists c | exact R]].
  - destruct C1 as (Hwf & HB). split; [exact Hwf |].
    apply (DrvAgree.bytes_at_magree image _ m m' _ _ MG HB).
    intros a Ha. apply HO. left. cbn in Ha. lia.
  - destruct C2 as (Hwf & HB). split; [exact Hwf |].
    apply (DrvAgree.bytes_at_magree image _ m m' _ _ MG HB).
    intros a Ha. apply HO. right. cbn in Ha. lia.
Qed.

Lemma keep loc m m' tp W :
  GzipRuntimePinAU.pin image loc m tp -> munch W m m' -> wmono image m m' ->
  (forall a, GzipRuntimePinAU.region loc tp a -> outside W a) ->
  GzipRuntimePinAU.pin image loc m' tp.
Proof.
  intros (locale & (zero & pointer) & prefix) writes mono away.
  split; [eapply keep_locale; [exact locale|exact writes|exact mono|intros a hit;apply away;now left]|].
  pose proof (DrvAgree.magree_of_munch image W m m' writes mono) as same.
  split.
  - split.
    + destruct zero as [layout bytes]. split; [exact layout|].
      eapply (DrvAgree.bytes_at_magree image _ m m' _ _ same bytes).
      intros a bound. apply away. left. right. cbn in bound; lia.
    + eapply (DrvAgree.rw_cells_magree image _ m m' _ _ same pointer).
      intros a bound. apply away. right. right. exact bound.
  - eapply Shadow.unpoisoned_agree; [exact prefix|]. intros y part.
    change (GzipPrintShadowAU.prefix_byte y) in part.
    apply writes; rewrite wa_unsigned by exact (proj1 (GzipPrintShadowAU.prefix_bounds y part)).
    apply away; right; now left.
Qed.
