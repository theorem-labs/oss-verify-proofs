(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_A08_stages SU_A08_NC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section NC2.
  Context {rc : runConstT}.

   
  Lemma pre_keep_rpres8 : forall st (LB pre LA0 LBL : list block) sp (X : Z -> Prop) (m m' : mem),
    RHEAP st (LB ++ (pre ++ LA0) ++ LBL) m -> rpres (LB ++ (pre ++ LA0) ++ LBL) sp X m m' ->
    (forall a, 0 <= a < ATOP -> ~ X a) ->
    forall b0 A0 cs, In b0 pre -> rw_cells psegsUS m A0 cs -> blk_addr b0 <= A0 ->
      A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 -> rw_cells psegsUS m' A0 cs.
  Proof.
    intros st LB pre LA0 LBL sp X m m' HP RP NX b0 A0 cs Hb RC H1 H2.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_pre_heap8 LB pre LA0 LBL b0 Hb)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    eapply rpres_rw_cells; [exact RP| exact RC| |].
    - right. right. exists b0. split; [apply in_pre_heap8; exact Hb| split; [exact H1| exact H2]].
    - intros a Ha. apply NX. lia.
  Qed.

  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma su8_minvb_of_NL : forall (lr : mem -> DS -> list Z -> list block -> list block -> Prop) F d s m c LA LBL,
    MemInvSUcNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> lr m d (pws c) LA LBL ->
    su8_minvb hp lr F d s m c LA LBL.
  Proof.
    intros lr F d s m c LA LBL (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                                 & H20 & H21 & H22 & H23 & H24) H8.
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
            (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21 (conj H22
            (conj H23 H24))))))))))))))))))))))).
  Qed.

  Lemma su8_minvb_to_NL : forall (lr : mem -> DS -> list Z -> list block -> list block -> Prop) F d s m c LA LBL,
    su8_minvb hp lr F d s m c LA LBL ->
    MemInvSUcNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) /\ lr m d (pws c) LA LBL.
  Proof.
    intros lr F d s m c LA LBL (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                                 & H19 & H20 & H21 & H22 & H23 & H24).
    split; [| exact H8].
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13
            (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21 (conj H22 (conj H23
            H24)))))))))))))))))))))).
  Qed.
End NC2.
