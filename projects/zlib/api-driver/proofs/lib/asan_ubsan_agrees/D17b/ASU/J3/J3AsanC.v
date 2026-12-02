From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad PState Prog ModelInv AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZTopDsl. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require NodesA ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pBase AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.J3 Require J3AsanB J3StartA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J3 Require ZArmsAInst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation PSEGS := DPImg.psegs.  #[local] Abbreviation PPC := DPImg.p_init_pc.  #[local] Abbreviation PPH := DPImg.p_phdrs.
#[local] Abbreviation ASEGS := D17b.DUAU.Tr2.AsanW.AImg.asegs.   #[local] Abbreviation APC := D17b.DUAU.Tr2.AsanW.AImg.a_init_pc.   #[local] Abbreviation APH := D17b.DUAU.Tr2.AsanW.AImg.a_phdrs.
#[local] Abbreviation LIM := SanitizerBudgets.lim_source.

Section J3C. Context {rc : runConstT}.
  
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AM : arm_model ZArmsGen.z_stepD_allP ZArmsD.zkillD_defP ZArmsD.zkillD_infP libinv.
  Hypothesis LIBINV_CAP : forall d, dinv d -> libinv d -> Z.of_nat (length (d_blocks d)) <= CapsD.LIB_CAP.
  Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).
  
  Hypothesis ROOM : forall en inp w V m mo, D17b.ASU.MokA.MokA.ROOM_A en inp w V m mo.

  
  Theorem j3_asanC : forall en inp w V m mo enS,
    D17b.ASU.A_j2pBase.j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
    valid_entry (mkImage PSEGS PPC PPH) enS inp -> valid_entry (mkImage ASEGS APC APH) en inp ->
    valid_input_either inp -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    trace_equiv (tree_traces (tP ZArmsGen.z_stepD_allP ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsModel.ZSD ZArmsModel.ZSI inp enS)
                             (mo0 PSEGS LIM enS inp))
                (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (D17b.ASU.AsanTopDefs.t_start en inp V) (D17b.ASU.AsanTopDefs.demat mo))
    /\ leaves_unreachable_m NodesA.nstepA (D17b.ASU.AsanTopDefs.t_start en inp V) (D17b.ASU.AsanTopDefs.demat mo).
  Proof using ROOM LIBINV_OKH LIBINV_CAP AM libinv.
    exact (D17b.ASU.J3.J3AsanB.j3_asanB ZArmsGen.z_stepD_allP ZArmsD.zkillD_defP ZArmsD.zkillD_infP libinv AM LIBINV_CAP LIBINV_OKH
             ZArmsAInst.HA_inst ZArmsAInst.HKd_inst ZArmsAInst.HKi_inst
             (fun en inp w V m mo enS J HAT _ _ _ HVI => D17b.ASU.J3.J3StartA.j3_startA en inp w V m mo enS J HAT HVI) ROOM).
  Qed.
End J3C.
