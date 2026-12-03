(*                      (claim                            ;        team                     ): THE MODEL HALF of the api agreement
   and halting rows at THE instance, image-free (both builds), over       alone:
     AM_inst          : ArmSpec.arm_model z_stepD_allP zkillD_defP zkillD_infP (LibInvD.libinvD OIdef.OI_D)
     AR_inst          : arm_rsim z_stepD_allP zkillD_defP zkillD_infP
     LIBINV_OKH_inst  : the library invariant gives the streams' value facts at every handle
     MOKP_inst / MOKU_inst : ZTopDsl.model_okD_stmt at DPImg / DUImg (the MOKP / MOKU of ZTopDsl's agreement top and of the
                        halting reduction                                   ), for every zser_def / zser_inf.
   Route: the 11-15 D17b/DslZlibClosed.v l.618-619 assembly, word for word: ZArmsModel.AM / AR at OI := OIdef.OI_D (its two
   state-check laws OI_D_def / OI_D_inf, OI_OKH by identity) with ARMS_P / ARMS_L / ARMS_R := ZArmsAll.ARMS_*_of ZArmsAll.ARMS_*_none
   (every arm's three fields: ZArmsN / Def1..4 / Inf1..6, arm_todo empty). The model_okD forms: ModelOKD.model_okD with the five
   placement facts of      's                    /                    
   Over       plus the 11-15 texts D17b/DslSpec/ZArmsDef3 / ZArmsDef4 / ZArmsInf5 / ZArmsInf6 / ZArmsAll (byte-identical to the
   replay-free m7e copy and to          's d1 tree, which built them over the r2 base; not yet placed in      ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require OIdef RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ModelOKD ZTopDsl ZArmsModel ZArmsAll.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg DPImgFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require DUImg DUImgFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.   (* LAST *)
Open Scope Z_scope.

(** THE MODEL RECORD at the instance (11-15 DslZlibClosed l.618: zc_dsl_ubsan_model OI OI_D_def OI_D_inf (fun _ H => H)
    (ARMS_P_of ARMS_P_none) (ARMS_L_of ARMS_L_none) ..) *)
Theorem AM_inst : arm_model z_stepD_allP zkillD_defP zkillD_infP (libinvD OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.OIdef.OI_D).
Proof.
  apply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.AM OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.OIdef.OI_D).
  all: [> exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.OIdef.OI_D_def
       | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.OIdef.OI_D_inf
       | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsAll.ARMS_P_of OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsAll.ARMS_P_none)
       | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsAll.ARMS_L_of OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsAll.ARMS_L_none) ].
Qed.

(** the lockstep record at the instance (DslZlibClosed l.619: ARMS_R_of ARMS_R_none) *)
Theorem AR_inst : arm_rsim z_stepD_allP zkillD_defP zkillD_infP.
Proof.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.AR.
  all: [> exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsAll.ARMS_R_of OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsAll.ARMS_R_none) ].
Qed.

(** the value facts at every handle (ZArmsModel.LIBINV_OKH at OI := OI_D; OI_OKH by identity, as DslZlibClosed) *)
Lemma LIBINV_OKH_inst : forall d, libinvD OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.OIdef.OI_D d ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.RSimD.OKH (d_h d).
Proof.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZArmsModel.LIBINV_OKH OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.OIdef.OI_D
           (fun _ H => H)).
Qed.

(** MOKP: ZTopDsl's model half at the plain image (ModelOKD.model_okD with DPImgFacts' five placement facts) *)
Theorem MOKP_inst : forall zser_def zser_inf,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZTopDsl.model_okD_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.p_init_pc
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.p_phdrs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.PREAD_STAGE.
Proof.
  intros zser_def zser_inf.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ModelOKD.model_okD z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
           (libinvD OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.OIdef.OI_D) AM_inst
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.p_init_pc
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.p_phdrs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImg.PREAD_STAGE
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImgFacts.top_pos_dslP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImgFacts.ceil_dslP
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImgFacts.floor_dslP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImgFacts.resv_dslP
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.DPImgFacts.low_dslP).
Qed.

(** MOKU: the same at the UBSan image (DUImgFacts) *)
Theorem MOKU_inst : forall zser_def zser_inf,
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZTopDsl.model_okD_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.usegs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.u_init_pc
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.u_phdrs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.UREAD_STAGE.
Proof.
  intros zser_def zser_inf.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ModelOKD.model_okD z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
           (libinvD OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.OIdef.OI_D) AM_inst
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.usegs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.u_init_pc
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.u_phdrs OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImg.UREAD_STAGE
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImgFacts.top_pos_dslU OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImgFacts.ceil_dslU
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImgFacts.floor_dslU OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImgFacts.resv_dslU
           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.DUImgFacts.low_dslU).
Qed.
