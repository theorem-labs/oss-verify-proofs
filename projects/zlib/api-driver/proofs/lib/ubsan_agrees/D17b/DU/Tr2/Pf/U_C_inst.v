(*                       (api r2          UBSAN, lps         ): P_C_COMPOSE layer I, stage 0 (UBSan), made by                       
   Layer A (U_C_assemble.target_run_asmU) at THE instance: zstepD := ZArmsGen.z_stepD_allP, zkill_def := ZArmsD.zkillD_defP,
   zkill_inf := ZArmsD.zkillD_infP (ZArmsModel's ZSTEP / ZKD / ZKI), librep := D17b/DU/Tr2/LibRepP.librepP, hp := LibRepP.hpP;
   zser_def / zser_inf free (ZArmsModel's ZSD / ZSI at the top). Leaves: layer A's, at the instance, one per arm.
   Each leaf is discharged here as its proof lands (                                           ).    PLACEABLE edition (                      ): target path       AgentSubmission/D17b/DU/Tr2/Pf/U_C_inst.v;
   imports through AgentSubmission roots only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_ifaceX.   (* the x form of the top *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.   (* C: the arm budget (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DriverDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpineTall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S01_T U_S02_R U_S03_L U_S04_FL U_S05_J
  U_S06_VOP U_S07_U0 U_S08_TD U_S09_E U_S10_SRE U_S11_X.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A00 U_A01 U_A02 U_A03 U_A04 U_A05 U_A06 U_A07 U_A08 U_A09 U_A10 U_A11 U_A12 U_A13 U_A14 U_A15 U_A16 U_A17 U_A18 U_A19 U_A20 U_A21 U_A22 U_A23 U_A24 U_A25 U_A26 U_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U_C_assemble.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Inst.
  Context {rc : runConstT}.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  (** librepP's representation parameters (D17b/DU/Tr2/LibRepP Section LibRepP), free here;        fixes them *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.

  Hypothesis AMP_I : arm_machP z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (*         LibRepP.arm_machP_of + kills + sers *)
  Hypothesis ARM00_I : U_A00_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A00 at the instance *)
  Hypothesis ARM01_I : U_A01_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A01 at the instance *)
  Hypothesis ARM02_I : U_A02_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A02 at the instance *)
  Hypothesis ARM03_I : U_A03_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A03 at the instance *)
  Hypothesis ARM04_I : U_A04_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A04 at the instance *)
  Hypothesis ARM05_I : U_A05_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A05 at the instance *)
  Hypothesis ARM06_I : U_A06_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A06 at the instance *)
  Hypothesis ARM07_I : U_A07_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A07 at the instance *)
  Hypothesis ARM08_I : U_A08_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A08 at the instance *)
  Hypothesis ARM09_I : U_A09_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A09 at the instance *)
  Hypothesis ARM10_I : U_A10_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A10 at the instance *)
  Hypothesis ARM11_I : U_A11_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A11 at the instance *)
  Hypothesis ARM12_I : U_A12_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A12 at the instance *)
  Hypothesis ARM13_I : U_A13_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A13 at the instance *)
  Hypothesis ARM14_I : U_A14_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A14 at the instance *)
  Hypothesis ARM15_I : U_A15_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A15 at the instance *)
  Hypothesis ARM16_I : U_A16_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A16 at the instance *)
  Hypothesis ARM17_I : U_A17_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A17 at the instance *)
  Hypothesis ARM18_I : U_A18_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A18 at the instance *)
  Hypothesis ARM19_I : U_A19_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A19 at the instance *)
  Hypothesis ARM20_I : U_A20_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A20 at the instance *)
  Hypothesis ARM21_I : U_A21_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A21 at the instance *)
  Hypothesis ARM22_I : U_A22_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A22 at the instance *)
  Hypothesis ARM23_I : U_A23_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A23 at the instance *)
  Hypothesis ARM24_I : U_A24_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A24 at the instance *)
  Hypothesis ARM25_I : U_A25_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A25 at the instance *)
  Hypothesis ARM26_I : U_A26_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A26 at the instance *)
  Hypothesis ARM27_I : U_A27_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_A27 at the instance *)
  Hypothesis FRR_I : frag_R_stmtP z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf hpP.   (* row U_S02_R *)
  Hypothesis HCHK_I : forall sub, 1 <= sub <= 7 -> V_check_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP sub.   (* rows U_V2 .. U_V6 *)
  Hypothesis HSNAP_I : V_snap_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row U_V1 *)

  Theorem target_run_instU : ptarget_run_stmtx (runDP z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf).
  Proof.
    eapply (U_C_assemble.target_run_asmU z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP); eassumption.
  Qed.
End Inst.
