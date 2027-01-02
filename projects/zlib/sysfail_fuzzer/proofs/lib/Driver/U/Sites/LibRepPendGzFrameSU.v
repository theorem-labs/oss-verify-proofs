(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepPendGzSU.    

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section PendGzFrameSU.
  Context {rc : runConstT}.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.

   
  Theorem pendgz_frame_SU : forall (g : GzStateS.gzst) pv nb,
    LR_FRAME_S_lawSU (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepPendGzSU.librepPendGz srep_def srep_inf trep tfp g pv nb).
  Proof using srep_def_frame srep_inf_frame trep_frame trep_fp.
    intros g pv nb m m' d ps LA LBL (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & PM & FRS & PVR & GI & GS & TA & DW) AG AB.
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LRn|]. split; [exact EB|].
    split.
    { eapply (lrH_frame_s srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp HA); [exact LX| | exact AB].
      intros a Ha. apply AG. destruct Ha as [(b & Hb & R)|Ha]; [left; exists b; split; [apply in_or_app; right; exact Hb| exact R]| right; exact Ha]. }
    split; [exact PM|]. split; [exact FRS|]. split; [exact PVR|].
    pose proof (slot_rep_frame srep_def srep_inf srep_def_frame srep_inf_frame m m' (bmap (nb ++ bl0) (NL ++ LBL0)) HA LA pv
                  (hput_eS K_GZ (ZO_gz g) 0)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepPendGzSU.pgz_slot_rep srep_def srep_inf m _ HA LA pv g 0 PVR GI GS))
      as SR'.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepPendGzSU.pgz_of_slot_rep srep_def srep_inf m' _ HA LA pv g 0
                (SR' ltac:(intros a Ha; apply AG; left; exact (fp_blks_in_block _ _ _ a Ha)))) as [GI' GS'].
    split; [exact GI'|]. split; [exact GS'|]. split; [exact TA| exact DW].
  Qed.
End PendGzFrameSU.
