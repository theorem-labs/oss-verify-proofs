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



Definition zapplyZC (l : list zev) (ps : list bptr) (g : zghost) (d : DS) : DS :=
  let d1 := zapply l ps (zg_tick g) d in
  if has_deny (zg_log g) then sd_t d1 (zt_set_errno (d_t d1) DslZlibS.ENOMEM) else d1.

 
Definition zapplyZC_nodeny_stmt : Prop :=
  forall l ps g (d : DS), has_deny (zg_log g) = false -> zapplyZC l ps g d = zapply l ps (zg_tick g) d.
Definition zapplyZC_deny_stmt : Prop :=
  forall l ps g (d : DS), has_deny (zg_log g) = true ->
    zapplyZC l ps g d = sd_t (zapply l ps (zg_tick g) d) (zt_set_errno (d_t (zapply l ps (zg_tick g) d)) DslZlibS.ENOMEM).
 
Definition zapplyZC_blocks_stmt : Prop :=
  forall l ps g (d : DS), d_blocks (zapplyZC l ps g d) = rapply l ps (d_blocks d).
Definition zapplyZC_alloc_n_stmt : Prop :=
  forall l ps g (d : DS), d_alloc_n (zapplyZC l ps g d) = zg_tick g.
Definition zapplyZC_h_stmt : Prop :=
  forall l ps g (d : DS), d_h (zapplyZC l ps g d) = d_h d.


Definition zt_set_sys_same_stmt : Prop :=
  forall t : zt, zt_set_sys t (zt_sys t) = t.

Section LiftZC.
  Implicit Types (d : DS).

   
  Definition zliftZC_G_stmt : Prop :=
    forall {A} X d0 (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (a : A) (g : zghost),
      m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
      Forall req_okP (zg_log g) ->
      dspecP (atG X d0) (@zliftZC PState bptr raw_malloc raw_free A req garb m)
             (fun a' d s mo => a' = a /\ (exists ps, length ps = nZA (zg_log g) /\ d = zapplyZC (rev (zg_log g)) ps g d0)
                               /\ GI (dheld d ++ X) s mo).

   
  Definition zliftZC_L_stmt : Prop :=
    forall {A} X d0 (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (a : A) (g : zghost),
      m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
      Forall req_okT (zg_log g) -> dinv d0 -> lib_transient (nZA (zg_log g)) (d_blocks d0) ->
      dspecL (atQ X d0) (@zliftZC PState bptr raw_malloc raw_free A req garb m)
             (fun a' d s mo => a' = a /\ (exists ps, length ps = nZA (zg_log g) /\ d = zapplyZC (rev (zg_log g)) ps g d0)
                               /\ QC X d s mo).
End LiftZC.
