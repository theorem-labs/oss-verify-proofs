(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS SysState.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).
#[local] Abbreviation PSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

 
Definition OKGA (d : DSA) : Prop :=
  forall i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g.

 
Definition WQGA (d : DSA) : Prop :=
  forall i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g.

 
Definition UIGA (d : DSA) : Prop :=
  forall i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzUI g.

 
Definition WBGA (d : DSA) : Prop :=
  forall i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzWB g.

 
Definition DPREA (d : DSA) : Prop :=
  Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) /\ OKGA d /\ SysState.sys_wf (zt_sys (d_t d)) /\ WQGA d
  /\ UIGA d /\ WBGA d.

 
Lemma DPREA_intro : forall (d : DSA), Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) -> OKGA d ->
  SysState.sys_wf (zt_sys (d_t d)) -> WQGA d -> UIGA d -> WBGA d -> DPREA d.
Proof. intros d P O S W U B. exact (conj P (conj O (conj S (conj W (conj U B))))). Qed.
Lemma DPREA_perm : forall (d : DSA), DPREA d -> Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)).
Proof. intros d H. exact (proj1 H). Qed.
Lemma DPREA_okg : forall (d : DSA), DPREA d -> OKGA d.
Proof. intros d H. exact (proj1 (proj2 H)). Qed.
Lemma DPREA_sys : forall (d : DSA), DPREA d -> SysState.sys_wf (zt_sys (d_t d)).
Proof. intros d H. exact (proj1 (proj2 (proj2 H))). Qed.
Lemma DPREA_wq : forall (d : DSA), DPREA d -> WQGA d.
Proof. intros d H. exact (proj1 (proj2 (proj2 (proj2 H)))). Qed.
Lemma DPREA_ui : forall (d : DSA), DPREA d -> UIGA d.
Proof. intros d H. exact (proj1 (proj2 (proj2 (proj2 (proj2 H))))). Qed.
Lemma DPREA_wb : forall (d : DSA), DPREA d -> WBGA d.
Proof. intros d H. exact (proj2 (proj2 (proj2 (proj2 (proj2 H))))). Qed.

Section DinvLiftA.
  Context {rc : runConstT}.
   
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : zstrm -> deflate_state -> MDA unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDA unit.
  Variable zkill_gz : GzStateS.gzst -> MDA unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.

  

  Definition dinv_keepA (k : N) : Prop :=
    forall (d : DSA) (s : PSA),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d -> DPREA d ->
      tall (fun p : (Z * DSA) * PSA => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (snd (fst p)))
           (dtD_step (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV
                        zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k d s).

   
  Definition dinv_keep59A : Prop := forall k, (k < 59)%N -> dinv_keepA k.
End DinvLiftA.
