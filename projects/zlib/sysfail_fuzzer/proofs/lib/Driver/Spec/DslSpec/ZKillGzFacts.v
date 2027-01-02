(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD LibInvX OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Definition gz_kill_blocks (g : GzStateS.gzst) (d d' : DS) : Prop :=
  Permutation (map fst (d_blocks d') ++ GzStateS.gz_blks g) (map fst (d_blocks d)).

Section KillsGz.
  Variable libinv : DS -> Prop.

   
  Definition LIBG_law : Prop :=
    forall (d : DS) i g, dinv d -> libinv d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      GzCloseRunS.gzclose_ok g /\ exists rest, Permutation (map fst (d_blocks d)) (rest ++ GzStateS.gz_blks g).

  

  Definition LIBK_gz_law : Prop :=
    forall (d : DS) i g (d' : DS), dinv d -> libinv d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      kill_frame_gz (hclr i d) d' -> gz_kill_blocks g d d' -> libinv d'.

   
  Definition AK_specP_gz_ok_stmt : Prop :=
    GzCloseRunNoWf.gzclose_run_nowf_stmt -> LIBG_law -> LIBK_gz_law ->
    forall g (d : DS) (X : list bptr) i, dinv d -> libinv d -> d_alloc_n d + GZCLOSE_TICKS_S < 2^31 ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      mspecP (GI (dheld d ++ X)) (zkillD_gzP g (hclr i d))
             (fun r s mo => GI (dheld (snd r) ++ X) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame_gz (hclr i d) (snd r)).

  

  Definition LIBF_law : Prop := forall (d : DS), dinv d -> libinv d -> lib_facts (d_blocks d).

   
  Definition AK_live_gz_ok_stmt : Prop :=
    GzCloseRunNoWf.gzclose_run_nowf_stmt -> LIBG_law -> LIBK_gz_law -> LIBF_law ->
    forall g (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> d_alloc_n d + GZCLOSE_TICKS_S < 2^31 ->
      callerX X ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      mspecL LBUDGET (QD X d) (zkillD_gzP g (hclr i d))
             (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame_gz (hclr i d) (snd r)).
End KillsGz.

 
Definition LIBG_libinvD_stmt : Prop :=
  forall OI : zobj -> Prop, (forall o, OI o -> OIdef.OI_D o) -> LIBG_law (LibInvD.libinvD OI).
Definition LIBK_gz_libinvD_stmt : Prop :=
  forall OI : zobj -> Prop, LIBK_gz_law (LibInvD.libinvD OI).

 
Definition LIBG_libinvX_stmt : Prop :=
  forall OI : zobj -> Prop, (forall o, OI o -> OIdef.OI_D o) -> forall nb : list N, LIBG_law (LibInvX.libinvX OI nb).
Definition LIBK_gz_libinvX_stmt : Prop :=
  forall (OI : zobj -> Prop) (nb : list N), LIBK_gz_law (LibInvX.libinvX OI nb).
