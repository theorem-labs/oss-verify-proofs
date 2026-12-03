(*                       (api r2          PLAIN, lps         ): P_C_COMPOSE layer I, stage 0 (plain), made by                       
   Layer A (P_C_assemble.target_run_asmP) at THE instance: zstepD := ZArmsGen.z_stepD_allP, zkill_def := ZArmsD.zkillD_defP,
   zkill_inf := ZArmsD.zkillD_infP (ZArmsModel's ZSTEP / ZKD / ZKI), librep := D17b/DP/Tr2/LibRepP.librepP, hp := LibRepP.hpP;
   zser_def / zser_inf free (ZArmsModel's ZSD / ZSI at the top). Leaves: layer A's, at the instance, one per arm.
   Each leaf is discharged here as its proof lands (                                           ).    PLACEABLE edition (                      ): target path       AgentSubmission/D17b/DP/Tr2/Pf/P_C_inst.v;
   imports through AgentSubmission roots only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.   (*            Orig r1: the exit kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_ifaceX.   (* the x form of the top *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.   (* C: the arm budget (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineTall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S01_T P_S02_R P_S03_L P_S04_FL P_S05_J
  P_S06_VOP P_S07_U0 P_S08_TD P_S09_E P_S10_SRE P_S11_X.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_C_assemble.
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
  (** librepP's representation parameters (D17b/DP/Tr2/LibRepP Section LibRepP), free here;        fixes them *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.

  Hypothesis AMP_I : arm_machP z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (*         LibRepP.arm_machP_of + kills + sers *)
  Hypothesis ARM00_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 0%N.   (* row P_A00 at the instance *)
  Hypothesis ARM01_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 1%N.   (* row P_A01 at the instance *)
  Hypothesis ARM02_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 2%N.   (* row P_A02 at the instance *)
  Hypothesis ARM03_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 3%N.   (* row P_A03 at the instance *)
  Hypothesis ARM04_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 4%N.   (* row P_A04 at the instance *)
  Hypothesis ARM05_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 5%N.   (* row P_A05 at the instance *)
  Hypothesis ARM06_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 6%N.   (* row P_A06 at the instance *)
  Hypothesis ARM07_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 7%N.   (* row P_A07 at the instance *)
  Hypothesis ARM08_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 8%N.   (* row P_A08 at the instance *)
  Hypothesis ARM09_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 9%N.   (* row P_A09 at the instance *)
  Hypothesis ARM10_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 10%N.   (* row P_A10 at the instance *)
  Hypothesis ARM11_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 11%N.   (* row P_A11 at the instance *)
  Hypothesis ARM12_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 12%N.   (* row P_A12 at the instance *)
  Hypothesis ARM13_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 13%N.   (* row P_A13 at the instance *)
  Hypothesis ARM14_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 14%N.   (* row P_A14 at the instance *)
  Hypothesis ARM15_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 15%N.   (* row P_A15 at the instance *)
  Hypothesis ARM16_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 16%N.   (* row P_A16 at the instance *)
  Hypothesis ARM17_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 17%N.   (* row P_A17 at the instance *)
  Hypothesis ARM18_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 18%N.   (* row P_A18 at the instance *)
  Hypothesis ARM19_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 19%N.   (* row P_A19 at the instance *)
  Hypothesis ARM20_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 20%N.   (* row P_A20 at the instance *)
  Hypothesis ARM21_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 21%N.   (* row P_A21 at the instance *)
  Hypothesis ARM22_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 22%N.   (* row P_A22 at the instance *)
  Hypothesis ARM23_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 23%N.   (* row P_A23 at the instance *)
  Hypothesis ARM24_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 24%N.   (* row P_A24 at the instance *)
  Hypothesis ARM25_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 25%N.   (* row P_A25 at the instance *)
  Hypothesis ARM26_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 26%N.   (* row P_A26 at the instance *)
  Hypothesis ARM27_I : arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP 27%N.   (* row P_A27 at the instance *)
  Hypothesis HCHK_I : forall sub, 1 <= sub <= 7 -> V_check_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP sub.   (* rows P_V2 .. P_V6 *)
  Hypothesis HSNAP_I : V_snap_stmt z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP.   (* row P_V1 *)
  Hypothesis MALLOC : rmalloc_stmt.   (* RF_malloc_spec.rmalloc_spec (      ) *)

  Theorem target_run_instP : ptarget_run_stmtx (runDP z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf).
  Proof.
    assert (ARMS : forall k, (k < 28)%N -> arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP k).
    { intros k Hk.
    destruct (N.eq_dec k 0%N) as [->|N00]; [exact ARM00_I|].
    destruct (N.eq_dec k 1%N) as [->|N01]; [exact ARM01_I|].
    destruct (N.eq_dec k 2%N) as [->|N02]; [exact ARM02_I|].
    destruct (N.eq_dec k 3%N) as [->|N03]; [exact ARM03_I|].
    destruct (N.eq_dec k 4%N) as [->|N04]; [exact ARM04_I|].
    destruct (N.eq_dec k 5%N) as [->|N05]; [exact ARM05_I|].
    destruct (N.eq_dec k 6%N) as [->|N06]; [exact ARM06_I|].
    destruct (N.eq_dec k 7%N) as [->|N07]; [exact ARM07_I|].
    destruct (N.eq_dec k 8%N) as [->|N08]; [exact ARM08_I|].
    destruct (N.eq_dec k 9%N) as [->|N09]; [exact ARM09_I|].
    destruct (N.eq_dec k 10%N) as [->|N10]; [exact ARM10_I|].
    destruct (N.eq_dec k 11%N) as [->|N11]; [exact ARM11_I|].
    destruct (N.eq_dec k 12%N) as [->|N12]; [exact ARM12_I|].
    destruct (N.eq_dec k 13%N) as [->|N13]; [exact ARM13_I|].
    destruct (N.eq_dec k 14%N) as [->|N14]; [exact ARM14_I|].
    destruct (N.eq_dec k 15%N) as [->|N15]; [exact ARM15_I|].
    destruct (N.eq_dec k 16%N) as [->|N16]; [exact ARM16_I|].
    destruct (N.eq_dec k 17%N) as [->|N17]; [exact ARM17_I|].
    destruct (N.eq_dec k 18%N) as [->|N18]; [exact ARM18_I|].
    destruct (N.eq_dec k 19%N) as [->|N19]; [exact ARM19_I|].
    destruct (N.eq_dec k 20%N) as [->|N20]; [exact ARM20_I|].
    destruct (N.eq_dec k 21%N) as [->|N21]; [exact ARM21_I|].
    destruct (N.eq_dec k 22%N) as [->|N22]; [exact ARM22_I|].
    destruct (N.eq_dec k 23%N) as [->|N23]; [exact ARM23_I|].
    destruct (N.eq_dec k 24%N) as [->|N24]; [exact ARM24_I|].
    destruct (N.eq_dec k 25%N) as [->|N25]; [exact ARM25_I|].
    destruct (N.eq_dec k 26%N) as [->|N26]; [exact ARM26_I|].
    destruct (N.eq_dec k 27%N) as [->|N27]; [exact ARM27_I|].
      exfalso; lia. }
    eapply (P_C_assemble.target_run_asmP z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP srep_def srep_inf trep tfp) hpP); eassumption.
  Qed.
End Inst.
