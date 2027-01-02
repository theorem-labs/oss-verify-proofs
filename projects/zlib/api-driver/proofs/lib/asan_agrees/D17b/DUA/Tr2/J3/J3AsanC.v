(* g-residue            (C2 / J3, DEV): J3 FOR THE ASan TOP, PER START, at THE instance: J3AsanB.j3_asanB at side 1 =
   z_stepD_allP / zkillD_defP / zkillD_infP, with J3-B's arm half from pc-inflate's DUA/J3/ZArmsAInst (HA_inst / HKd_inst /
   HKi_inst) and J3-D from        's DUA/J3/J3StartA (j3_startA). What is left: MODEL-OK's ROOM_A (         ) and side
   1's own library records (AM, LIBINV_CAP, LIBINV_OKH: the P top's, as in DslSpec/EquivD). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad PState Prog ModelInv AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import ZTopDsl. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require NodesA ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_j2pBase AsanTopDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J3 Require J3AsanB ZArmsAInst J3StartA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation PSEGS := DPImg.psegs.  #[local] Abbreviation PPC := DPImg.p_init_pc.  #[local] Abbreviation PPH := DPImg.p_phdrs.
#[local] Abbreviation ASEGS := AImg.asegs.   #[local] Abbreviation APC := AImg.a_init_pc.   #[local] Abbreviation APH := AImg.a_phdrs.
#[local] Abbreviation LIM := SanitizerBudgets.lim_source.

Section J3C. Context {rc : runConstT}.
  (** side 1's library records (the P top's) *)
  Variable libinv : dstate bptr zt zobj -> Prop.
  Hypothesis AM : arm_model ZArmsGen.z_stepD_allP ZArmsD.zkillD_defP ZArmsD.zkillD_infP libinv.
  Hypothesis LIBINV_CAP : forall d, dinv d -> libinv d -> Z.of_nat (length (d_blocks d)) <= CapsD.LIB_CAP.
  Hypothesis LIBINV_OKH : forall d, libinv d -> OKH (d_h d).
  (**          's MODEL-OK room, at every start *)
  Hypothesis ROOM : forall en inp w V m mo, MokA.ROOM_A en inp w V m mo.

  (** J3 FOR THE ASan TOP, PER START, AT THE INSTANCE *)
  Theorem j3_asanC : forall en inp w V m mo enS,
    A_j2pBase.j2at en inp w V m mo -> ATOP = bv_unsigned (en_sp en) - stack_max_size -> SECRET = entry_secret en ->
    valid_entry (mkImage PSEGS PPC PPH) enS inp -> valid_entry (mkImage ASEGS APC APH) en inp ->
    valid_input_either inp -> target_alloc_limit <= vm_limit (m_vmmaps mo) ->
    trace_equiv (tree_traces (tP ZArmsGen.z_stepD_allP ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsModel.ZSD ZArmsModel.ZSI inp enS)
                             (mo0 PSEGS LIM enS inp))
                (ITreeAU2.ptraces NodesA.nstepA NodesA.nexitA (AsanTopDefs.t_start en inp V) (AsanTopDefs.demat mo))
    /\ leaves_unreachable_m NodesA.nstepA (AsanTopDefs.t_start en inp V) (AsanTopDefs.demat mo).
  Proof using ROOM LIBINV_OKH LIBINV_CAP AM libinv.
    exact (J3AsanB.j3_asanB ZArmsGen.z_stepD_allP ZArmsD.zkillD_defP ZArmsD.zkillD_infP libinv AM LIBINV_CAP LIBINV_OKH
             ZArmsAInst.HA_inst ZArmsAInst.HKd_inst ZArmsAInst.HKi_inst
             (fun en inp w V m mo enS J HAT _ _ _ HVI => J3StartA.j3_startA en inp w V m mo enS J HAT HVI) ROOM).
  Qed.
End J3C.
