(* SPDX-License-Identifier: MIT *)
(** * Top.Thm_ubsan_agrees: [Statements.ubsan_agrees] (api driver, plain build against the UBSan build, memory
    requests fail only when forced, standard budgets) with no open premise.

    - [ubsan_agrees_top]: the r2 reduction [D17b/DslSpec/ZTopDsl.zc_dsl_ubsan] at THE instance ([z_stepD_allP],
      [zkillD_defP], [zkillD_infP], [ZArmsModel.ZSD], [ZArmsModel.ZSI]), applied to
      - PIMPL: [D17b/DP/PlainImplInst.plainD_impl_instP] at [D17b/DP/Tr2/Pf/P_C_inst1.target_run_instP1];
      - UIMPL: [D17b/DU/PlainImplInst.ubsanD_impl_instU] at [D17b/DU/Tr2/Pf/U_C_inst1.target_run_instU1];
      - MOKP / MOKU: [D17b/DslSpec/ZArmsInst.MOKP_inst] / [ZArmsInst.MOKU_inst];
      - EQV: [D17b/DslSpec/EquivD.equivD] at [ZArmsInst.AM_inst], [ZArmsInst.AR_inst], [ZArmsInst.LIBINV_OKH_inst].
    - [world_plain_is_images] / [world_ubsan_is_images]: the r2 world image of each build is the release image
      ([Join/ImageJoin.image_join_plain] / [ImageJoin.image_join_ubsan]).
    - [ubsan_agrees_holds]: the row. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FO Require FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require DUImg.
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.PlainImplInst.
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.PlainImplInst.
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf.P_C_inst1.
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.U_C_inst1.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZTopDsl ZArmsModel ZArmsInst EquivD.
From OSSVerify.Core Require Shapes.
From OSSVerify.zlib.api_driver Require Statements Images.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Join Require ImageJoin.

(** the r2 agreement statement at the r2 world images, no hypothesis *)
Theorem ubsan_agrees_top :
  strong_universal_error_free_T_scfg_budgets OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FO.FOCore.alloc_forced_cfg
    ShippedBudgets.lim_source ShippedBudgets.lim_target
    (mkImage OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.p_init_pc
       OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.p_phdrs)
    (mkImage OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.usegs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.u_init_pc
       OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.u_phdrs).
Proof.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZTopDsl.zc_dsl_ubsan
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.ZArmsGen.z_stepD_allP
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.ZArmsD.zkillD_defP
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.ZArmsD.zkillD_infP
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI
           (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.PlainImplInst.plainD_impl_instP
              (fun rc => @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf.P_C_inst1.target_run_instP1 rc))
           (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.PlainImplInst.ubsanD_impl_instU
              (fun rc => @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.U_C_inst1.target_run_instU1 rc))
           (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsInst.MOKP_inst
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI)
           (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsInst.MOKU_inst
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI)
           (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.EquivD.equivD
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.ZArmsGen.z_stepD_allP
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.ZArmsD.zkillD_defP
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.ZArmsD.zkillD_infP
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI
              _
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsInst.AM_inst
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsInst.AR_inst
              OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsInst.LIBINV_OKH_inst)).
Qed.

(** the image join: each r2 world image is the release image of the same build *)
Lemma world_plain_is_images :
  mkImage OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.p_init_pc
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.p_phdrs = OSSVerify.zlib.api_driver.Images.plain.
Proof. exact (eq_sym OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Join.ImageJoin.image_join_plain). Qed.

Lemma world_ubsan_is_images :
  mkImage OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.usegs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.u_init_pc
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.u_phdrs = OSSVerify.zlib.api_driver.Images.ubsan.
Proof. exact (eq_sym OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Join.ImageJoin.image_join_ubsan). Qed.

(** THE ROW *)
Theorem ubsan_agrees_holds : OSSVerify.zlib.api_driver.Statements.ubsan_agrees.
Proof.
  unfold OSSVerify.zlib.api_driver.Statements.ubsan_agrees.
  rewrite OSSVerify.Core.Shapes.agrees_in_is_lps, OSSVerify.Core.Shapes.alloc_forced_only_is.
  rewrite <- world_plain_is_images, <- world_ubsan_is_images.
  exact ubsan_agrees_top.
Qed.
