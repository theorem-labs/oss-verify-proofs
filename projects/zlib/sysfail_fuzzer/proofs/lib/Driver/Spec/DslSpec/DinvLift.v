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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).



Definition OKG (d : DS) : Prop :=
  forall i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g.





Definition WQG (d : DS) : Prop :=
  forall i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.WQ g.



Definition UIG (d : DS) : Prop :=
  forall i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzUI g.

 
Definition WBG (d : DS) : Prop :=
  forall i g, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzStateS.gz_mode g = GzStateS.GZ_READ -> OIdef.GzWB g.

Definition DPRE (d : DS) : Prop :=
  Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) /\ OKG d /\ SysState.sys_wf (zt_sys (d_t d)) /\ WQG d
  /\ UIG d /\ WBG d.

 
Lemma DPRE_intro : forall (d : DS), Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)) -> OKG d ->
  SysState.sys_wf (zt_sys (d_t d)) -> WQG d -> UIG d -> WBG d -> DPRE d.
Proof. intros d P O S W U B. exact (conj P (conj O (conj S (conj W (conj U B))))). Qed.
Lemma DPRE_perm : forall (d : DS), DPRE d -> Permutation (map fst (d_blocks d)) (LibInvD.slots_blks (d_h d)).
Proof. intros d H. exact (proj1 H). Qed.
Lemma DPRE_okg : forall (d : DS), DPRE d -> OKG d.
Proof. intros d H. exact (proj1 (proj2 H)). Qed.
Lemma DPRE_sys : forall (d : DS), DPRE d -> SysState.sys_wf (zt_sys (d_t d)).
Proof. intros d H. exact (proj1 (proj2 (proj2 H))). Qed.
Lemma DPRE_wq : forall (d : DS), DPRE d -> WQG d.
Proof. intros d H. exact (proj1 (proj2 (proj2 (proj2 H)))). Qed.
Lemma DPRE_ui : forall (d : DS), DPRE d -> UIG d.
Proof. intros d H. exact (proj1 (proj2 (proj2 (proj2 (proj2 H))))). Qed.
Lemma DPRE_wb : forall (d : DS), DPRE d -> WBG d.
Proof. intros d H. exact (proj2 (proj2 (proj2 (proj2 (proj2 H))))). Qed.

 
Definition keeps_dinv {A} (P : DS -> Prop) (m : MDP A) : Prop :=
  forall (d : DS) (s : PState), P d -> tall (fun p : (A * DS) * PState => dinv (snd (fst p))) (m d s).



Record arm_dinv (zstepD : N -> MDP Z) (zkill_def : zstrm -> deflate_state -> MDP unit)
                (zkill_inf : zstrm -> inflate_state -> MDP unit) (zkill_gz : GzStateS.gzst -> MDP unit) : Prop := mkArmDinv {
  ad_step : forall k, (k < 59)%N -> k <> 27%N ->
    keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (zstepD k);
  ad_kill_def : forall (d : DS) i z ds (s : PState), dinv d -> DPRE d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    tall (fun p : (unit * DS) * PState => dinv (snd (fst p))) (zkill_def z ds (hclr i d) s);
  ad_kill_inf : forall (d : DS) i z st (s : PState), dinv d -> DPRE d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    tall (fun p : (unit * DS) * PState => dinv (snd (fst p))) (zkill_inf z st (hclr i d) s);
  ad_kill_gz : forall (d : DS) i g (s : PState), dinv d -> DPRE d -> d_alloc_n d + GZCLOSE_TICKS_S < 2^31 ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    tall (fun p : (unit * DS) * PState => dinv (snd (fst p))) (zkill_gz g (hclr i d) s)
}.

Section DinvLift.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zkill_gz : GzStateS.gzst -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.

  

  Definition dinv_keep (k : N) : Prop :=
    forall (d : DS) (s : PState), dinv d -> arm_room d -> DPRE d ->
      tall (fun p : (Z * DS) * PState => dinv (snd (fst p)))
           (dtD_step (zlib_targetSP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k d s).

  

  Definition dinv_keep_all : Prop := forall k, dinv_keep k.
End DinvLift.
