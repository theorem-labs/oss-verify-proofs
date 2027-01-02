(* SPDX-License-Identifier: MIT *)
(** * Top.Thm_asan_ubsan_agrees: [Statements.asan_ubsan_agrees] (api driver, plain build against the ASan+UBSan
    build, memory requests fail only when forced, sanitizer budgets) with no open premise.

    - [world_plain_is_images] / [world_asan_ubsan_is_images]: the world image of each build that the library is
      stated over is the release image of the same build ([Join/ImageJoin.image_join_plain] /
      [image_join_asan_ubsan]).
    - [asan_ubsan_agrees_holds]: the row. Three joins, as in the UBSan and ASan rows' tops:
      (a) [Shapes.agrees_in_is_lps]: [agrees_in] is the process model's strong-universal error-free form;
      (b) [Shapes.alloc_forced_only_is]: [Env.alloc_forced_only] is the record of [FOCore.alloc_forced_cfg];
      (c) the two image joins above;
      then the closed library theorem [D17b/ASU/AsanTopC.zc_dsl_asan_closed]. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopC.
From OSSVerify.Core Require Shapes.
From OSSVerify.zlib.api_driver Require Statements Images.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Join Require ImageJoin.

(** the image join: each world image is the release image of the same build *)
Lemma world_plain_is_images :
  mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_init_pc
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.DPImg.p_phdrs = OSSVerify.zlib.api_driver.Images.plain.
Proof. exact (eq_sym OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Join.ImageJoin.image_join_plain). Qed.

Lemma world_asan_ubsan_is_images :
  mkImage OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_init_pc
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.a_phdrs = OSSVerify.zlib.api_driver.Images.asan_ubsan.
Proof. exact (eq_sym OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Join.ImageJoin.image_join_asan_ubsan). Qed.

(** THE ROW *)
Theorem asan_ubsan_agrees_holds : OSSVerify.zlib.api_driver.Statements.asan_ubsan_agrees.
Proof.
  unfold OSSVerify.zlib.api_driver.Statements.asan_ubsan_agrees.
  rewrite OSSVerify.Core.Shapes.agrees_in_is_lps, OSSVerify.Core.Shapes.alloc_forced_only_is.
  rewrite <- world_plain_is_images, <- world_asan_ubsan_is_images.
  exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.AsanTopC.zc_dsl_asan_closed).
Qed.
