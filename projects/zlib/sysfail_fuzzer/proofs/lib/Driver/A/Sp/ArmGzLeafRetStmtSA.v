(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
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
#[local] Abbreviation gz_blkA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzHandleSA.gz_blkA.
#[local] Abbreviation gz_fpA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzHandleSA.gz_fpA.

Section ArmGzLeafRetStmtSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Definition GZLEAF_DEPTH_A : Z := 16.

  Definition arm_gz_leaf_ret_stmtSA : Prop :=
    forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (lo mid : list byte) (sv : list word) (slot : N) (g : gzst) (pv : Z),
      actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
        (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
      length sv = 13%nat -> fpA F RNG ->
      MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
      dinv d ->
      (slot < 16)%N -> h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) -> nthN slot (pws c) 0 = pv -> 0 < pv ->
       
      (mem_inv psegsAS m /\ 0 <= ac_s1 F < 2^64
       /\ stk psegsAS m (ac_lo F) (ac_s1 F) /\ ac_lo F + GZLEAF_DEPTH_A <= ac_s1 F /\ ATOP <= ac_lo F
       /\ rngF RNG (ac_lo F) (ac_s1 F - ac_lo F)
       /\ rngF RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
       /\ gzeof_cells psegsAS m pv (gz_mode g) (gz_past g)
       /\ gztell_cells psegsAS m pv (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g)
       /\ (exists msg : Z, gzerror_cells psegsAS m pv (gz_mode g) (gz_err g) msg)
       /\ shbase_ok psegsAS m /\ gz_blkA m pv /\ gz_fpA RNG pv
       /\ pv + 248 <= ac_s1 F - GZLEAF_DEPTH_A)
       
      /\ (forall m' : mem,
            munch [(ac_s1 F - GZLEAF_DEPTH_A, ac_s1 F)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
            stk psegsAS m' (ac_lo F) (ac_s1 F) ->
            MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\ dframeA F FB lo mid sv m' /\ dfkA FB m'
            /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m').
End ArmGzLeafRetStmtSA.
