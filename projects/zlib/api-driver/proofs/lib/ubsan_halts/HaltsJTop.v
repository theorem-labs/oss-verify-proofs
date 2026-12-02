(* SPDX-License-Identifier: MIT *)
(** * Halts.HaltsJTop: [Statements.plain_halts] and [Statements.ubsan_halts] from the obligations the r2 agreement top
    takes for the same builds ([D17b/DslSpec/ZTopDsl]: [PIMPL] / [UIMPL], the machine walks, and [MOKP] / [MOKU], the
    model halves), at the r2 world images [DPImg] / [DUImg]. Edition of Halts.HaltsR2Top (          , c32d3d9c) whose
    image step goes through       's shared join lemmas [ImageJoin.image_join_plain] / [image_join_ubsan] (e405e99d):
    the repository image of each build equals the image of the r2 world module that [DPImg] / [DUImg] read.

    - [world_plain_is_images] / [world_ubsan_is_images]: the world image of each build is the statement's image.
    - [plain_halts_top] / [ubsan_halts_top]: the rows from [PIMPL] + [MOKP] (resp. [UIMPL] + [MOKU]), by
      [HaltsTree.halts_of_trees] at the statement budget (HaltsR2Top's proof, word for word). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Monad PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ProgD ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Core Require Shapes.
From OSSVerify.zlib.api_driver Require Statements Images.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Join Require ImageJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_halts Require Import HaltsTree.
Open Scope Z_scope.

Lemma world_plain_is_images : mkImage DPImg.psegs DPImg.p_init_pc DPImg.p_phdrs = Images.plain.
Proof. exact (eq_sym ImageJoin.image_join_plain). Qed.

Lemma world_ubsan_is_images : mkImage DUImg.usegs DUImg.u_init_pc DUImg.u_phdrs = Images.ubsan.
Proof. exact (eq_sym ImageJoin.image_join_ubsan). Qed.

Lemma lim_source_floor_top : 2^31 <= ShippedBudgets.lim_source.
Proof. cbv. discriminate. Qed.

Section JTop.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.

  Theorem plain_halts_top :
    ZTopDsl.plainD_impl_stmt zstepD zkill_def zkill_inf zser_def zser_inf ->
    ZTopDsl.model_okD_stmt zstepD zkill_def zkill_inf zser_def zser_inf
      DPImg.psegs DPImg.p_init_pc DPImg.p_phdrs DPImg.PREAD_STAGE ->
    Statements.plain_halts.
  Proof.
    intros PIMPL MOKP.
    unfold Statements.plain_halts. rewrite Shapes.halts_within_budget_is_lps, <- world_plain_is_images.
    apply (halts_of_trees DPImg.psegs DPImg.p_init_pc DPImg.p_phdrs ShippedBudgets.lim_source _
             (ZTopDsl.tP zstepD zkill_def zkill_inf zser_def zser_inf) _ PIMPL).
    intros en inp Hve Hvi. exact (MOKP ShippedBudgets.lim_source en inp lim_source_floor_top Hve Hvi).
  Qed.

  Theorem ubsan_halts_top :
    ZTopDsl.ubsanD_impl_stmt zstepD zkill_def zkill_inf zser_def zser_inf ->
    ZTopDsl.model_okD_stmt zstepD zkill_def zkill_inf zser_def zser_inf
      DUImg.usegs DUImg.u_init_pc DUImg.u_phdrs DUImg.UREAD_STAGE ->
    Statements.ubsan_halts.
  Proof.
    intros UIMPL MOKU.
    unfold Statements.ubsan_halts. rewrite Shapes.halts_within_budget_is_lps, <- world_ubsan_is_images.
    apply (halts_of_trees DUImg.usegs DUImg.u_init_pc DUImg.u_phdrs ShippedBudgets.lim_source _
             (ZTopDsl.tU zstepD zkill_def zkill_inf zser_def zser_inf) _ UIMPL).
    intros en inp Hve Hvi. exact (MOKU ShippedBudgets.lim_source en inp lim_source_floor_top Hve Hvi).
  Qed.
End JTop.
