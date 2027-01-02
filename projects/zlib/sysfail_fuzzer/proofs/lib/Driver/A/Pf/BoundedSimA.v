(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A26_sim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA A_vop_libA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).

Module VLA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_vop_libA.
Module HSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.
Module HS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.
Module UAS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_sim.

 
Lemma u8DSA_u8DA : forall d : DS, VLA.u8DSA d = HS.u8DA d.
Proof. intros d. reflexivity. Qed.

 
Lemma dkeepA_transB : forall d1 d2 d3 : DS, HSA.dkeepA d1 d2 -> HSA.dkeepA d2 d3 -> HSA.dkeepA d1 d3.
Proof.
  intros d1 d2 d3 K1 K2. unfold HSA.dkeepA in *.
  decompose [and] K1. decompose [and] K2. repeat split; congruence.
Qed.

Section BoundedSimA.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.

   
  Lemma u16_simA : forall (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    fst (VLA.u16DSA d) = u16_val c (to_bytes (d_prog d))
    /\ vm_rel hp PAY CFG (snd (VLA.u16DSA d)) (set_pc c (u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (VLA.u16DSA d)) /\ HSA.dkeepA d (snd (VLA.u16DSA d)).
  Proof using hp PAY CFG.
    intros d c R WF. unfold VLA.u16DSA. change VLA.u8DSA with HS.u8DA.
    pose proof (HSA.u8_simA hp PAY CFG d c R WF) as (A1 & R1 & W1 & K1).
    destruct (HS.u8DA d) as [a d1]. cbn [fst snd] in *.
    pose proof (HSA.u8_simA hp PAY CFG d1 _ R1 W1) as (A2 & R2 & W2 & K2).
    destruct (HS.u8DA d1) as [b d2]. cbn [fst snd] in *.
    pose proof (UAS.u16_two_u8 c (to_bytes (d_prog d))) as [EV EP].
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    rewrite EPG in A2. subst a b.
    split; [rewrite EV; reflexivity|].
    split; [| split; [exact W2| exact (dkeepA_transB d d1 d2 K1 K2)]].
    rewrite EP.
    replace (set_pc c (u8_pc (set_pc c (u8_pc c)))) with (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
      by reflexivity.
    exact R2.
  Qed.
End BoundedSimA.
