(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzqLeaf.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rngF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation gz_mode := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_mode.
#[local] Abbreviation gz_past := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_past.
#[local] Abbreviation gz_pos := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_pos.
#[local] Abbreviation gz_skip := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_skip.
#[local] Abbreviation gz_err := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_err.
#[local] Abbreviation gzeof_cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzeof_cells.
#[local] Abbreviation gztell_cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gztell_cells.
#[local] Abbreviation gzerror_cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_cells.
#[local] Abbreviation gz_blkA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzHandleSAU.gz_blkA.
#[local] Abbreviation gz_fpA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzHandleSAU.gz_fpA.

Section ArmGzLeafRetStmtSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Definition GZLEAF_DEPTH_A : Z := 16.

  Definition arm_gz_leaf_ret_stmtSA : Prop :=
    forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (lo mid : list byte) (sv : list word) (slot : N) (g : gzst) (pv : Z),
      actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
        (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
      length sv = 13%nat -> fpA F RNG ->
      MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
      dinv d ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) -> nthN slot (pws c) 0 = pv -> 0 < pv ->
       
      (mem_inv psegsAUS m /\ 0 <= ac_s1 F < 2^64
       /\ stk psegsAUS m (ac_lo F) (ac_s1 F) /\ ac_lo F + GZLEAF_DEPTH_A <= ac_s1 F /\ ATOP <= ac_lo F
       /\ rngF RNG (ac_lo F) (ac_s1 F - ac_lo F)
       /\ rngF RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
       /\ gzeof_cells psegsAUS m pv (gz_mode g) (gz_past g)
       /\ gztell_cells psegsAUS m pv (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g)
       /\ (exists msg : Z, gzerror_cells psegsAUS m pv (gz_mode g) (gz_err g) msg)
       /\ shbase_ok psegsAUS m /\ gz_blkA m pv /\ gz_fpA RNG pv
       /\ pv + 248 <= ac_s1 F - GZLEAF_DEPTH_A /\ GzStateS.gz_ranges g)
       
      /\ (forall m' : mem,
            munch [(ac_s1 F - GZLEAF_DEPTH_A, ac_s1 F)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
            stk psegsAUS m' (ac_lo F) (ac_s1 F) ->
            MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\ dframeA F FB lo mid sv m' /\ dfkA FB m'
            /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m').
End ArmGzLeafRetStmtSA.
