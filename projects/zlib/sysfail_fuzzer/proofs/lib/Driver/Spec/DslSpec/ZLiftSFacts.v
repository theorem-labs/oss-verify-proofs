(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     MI_Inv MI_Cnt LB_Tables LB_Inv LB_Sum LB_StmtA LB_Raw LB_Logic LB_Alloc LB_Hist LB_PTarget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).



Definition zapplyS (l : list zev) (ps : list bptr) (g : zgS) (d : DS) : DS :=
  sd_alloc_n (sd_t (sd_blocks d (rapply l ps (d_blocks d))) (zt_set_errno (zt_set_sys (d_t d) (gs_sys g)) (gs_errno g)))
             (gs_tick g).

 
Definition zapplyS_blocks_stmt : Prop :=
  forall l ps g (d : DS), d_blocks (zapplyS l ps g d) = rapply l ps (d_blocks d).
Definition zapplyS_alloc_n_stmt : Prop :=
  forall l ps g (d : DS), d_alloc_n (zapplyS l ps g d) = gs_tick g.
Definition zapplyS_sys_stmt : Prop :=
  forall l ps g (d : DS), zt_sys (d_t (zapplyS l ps g d)) = gs_sys g.
Definition zapplyS_errno_stmt : Prop :=
  forall l ps g (d : DS), zt_errno (d_t (zapplyS l ps g d)) = gs_errno g.
 
Definition zapplyS_t_stmt : Prop :=
  forall l ps g (d : DS), d_t (zapplyS l ps g d) = zt_set_errno (zt_set_sys (d_t d) (gs_sys g)) (gs_errno g).
 
Definition zapplyS_rest_stmt : Prop :=
  forall l ps g (d : DS), zapplyS l ps g d = sd_t (zapply l ps (gs_tick g) d) (d_t (zapplyS l ps g d)).
 
Definition zapplyS_zapply_stmt : Prop :=
  forall l ps g (d : DS), gs_sys g = zt_sys (d_t d) -> gs_errno g = zt_errno (d_t d) ->
    zapplyS l ps g d = zapply l ps (gs_tick g) d.

Section LiftS.
  Implicit Types (d : DS).

   
  Definition zliftS_G_stmt : Prop :=
    forall {A} X d0 (garb : Z -> Z -> Z) (m : gzhooks zgS -> SM zgS A) (a : A) (g : zgS),
      m (hooksS garb) (gs0 d0) = Prog.MRet (a, g) ->
      Forall req_okP (gs_log g) ->
      dspecP (atG X d0) (@zliftS PState bptr raw_malloc raw_free A garb m)
             (fun a' d s mo => a' = a /\ (exists ps, length ps = nZA (gs_log g) /\ d = zapplyS (rev (gs_log g)) ps g d0)
                               /\ GI (dheld d ++ X) s mo).

   
  Definition zliftS_L_stmt : Prop :=
    forall {A} X d0 (garb : Z -> Z -> Z) (m : gzhooks zgS -> SM zgS A) (a : A) (g : zgS),
      m (hooksS garb) (gs0 d0) = Prog.MRet (a, g) ->
      Forall req_okT (gs_log g) -> dinv d0 -> lib_transient (nZA (gs_log g)) (d_blocks d0) ->
      dspecL (atQ X d0) (@zliftS PState bptr raw_malloc raw_free A garb m)
             (fun a' d s mo => a' = a /\ (exists ps, length ps = nZA (gs_log g) /\ d = zapplyS (rev (gs_log g)) ps g d0)
                               /\ QC X d s mo).
End LiftS.
