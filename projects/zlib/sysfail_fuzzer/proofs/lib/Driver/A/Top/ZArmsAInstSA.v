(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.                               
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.                            
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe Stdio StepB KEv ModelInv RSim RSimProg
  PTotal AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsModelSA.       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import PairA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import OwnA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import OwnALaws. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import PairAInst. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapLawsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import RunDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require ZArmsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Open Scope Z_scope.

Section ZArmsAInst. Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Notation OWNJ := (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A).
  #[local] Notation RXA := (RXP_A OWNJ).
   
  #[local] Abbreviation armI k := (forall E w, LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
    RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA E w
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_sc_io k)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_io k) eqA).

   
  Hypothesis HKgzA_Ck : forall g : GzStateS.gzst, GzCloseRunS.gzclose_ok g ->
    RSD (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free g)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz (amallocD RESV) afreeD g).
  Hypothesis HKgzA_Rk : forall k, 0 <= k -> forall g : GzStateS.gzst, GzCloseRunS.gzclose_ok g ->
    RSD (CAP:=CAPr (CAP:=CAP_A) (LROOM:=LROOM_A) k) nstep nstep PhiP PhiPA RXA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free g)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz (amallocD RESV) afreeD g).
   
  Hypothesis AR_39 : armI 39%N.
  Hypothesis AR_40 : armI 40%N.  Hypothesis AR_41 : armI 41%N.  Hypothesis AR_42 : armI 42%N.  Hypothesis AR_43 : armI 43%N.
  Hypothesis AR_44 : armI 44%N.  Hypothesis AR_45 : armI 45%N.  Hypothesis AR_46 : armI 46%N.  Hypothesis AR_47 : armI 47%N.
  Hypothesis AR_48 : armI 48%N.  Hypothesis AR_49 : armI 49%N.  Hypothesis AR_50 : armI 50%N.  Hypothesis AR_51 : armI 51%N.
  Hypothesis AR_52 : armI 52%N.  Hypothesis AR_53 : armI 53%N.  Hypothesis AR_54 : armI 54%N.  Hypothesis AR_55 : armI 55%N.
  Hypothesis AR_56 : armI 56%N.  Hypothesis AR_57 : armI 57%N.  Hypothesis AR_58 : armI 58%N.

   
  Lemma RXA_perm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RXA X s1 mo1 s2 mo2 -> RXA Y s1 mo1 s2 mo2.
  Proof.
    intros X Y s1 mo1 s2 mo2 HP (H1 & H2 & Hr).
    destruct (own_a_laws_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A) as (_ & _ & LP).
    unfold RXP_A. split; [| split; [| exact Hr]].
    - eapply OWN_perm; [| exact H1]. unfold pXA. apply Permutation_map. exact HP.
    - exact (LP _ _ _ _ (Permutation_map _ HP) H2).
  Qed.

   
  Lemma HA_inst : forall k, (k < 59)%N -> k <> 27%N ->
    forall E w, LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
      RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA E w
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_sc_io k)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_io k) eqA.
  Proof.
    exact (ZArmsSA.HA_A RESV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_sc_io OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_io
             PhiP PhiPA RXA (RXA_get RESV) (RXA_set RESV) RXA_perm (HM_A RESV) CL_A (HF_A RESV) HKgzA_Ck HKgzA_Rk
             AR_39 AR_40 AR_41 AR_42 AR_43 AR_44 AR_45 AR_46 AR_47 AR_48 AR_49 AR_50 AR_51 AR_52 AR_53 AR_54 AR_55
             AR_56 AR_57 AR_58).
  Qed.
  Lemma HKd_inst : forall z ds, RSDA RESV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_defP z ds) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def (amallocD RESV) afreeD z ds).
  Proof. exact (ZArmsSA.HKd_A RESV PhiP PhiPA RXA RXA_perm CL_A (HF_A RESV)). Qed.
  Lemma HKi_inst : forall z st, RSDA RESV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_infP z st) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf (amallocD RESV) afreeD z st).
  Proof. exact (ZArmsSA.HKi_A RESV PhiP PhiPA RXA RXA_perm CL_A (HF_A RESV)). Qed.
   
  Lemma HKgk_inst : forall g : GzStateS.gzst, GzCloseRunS.gzclose_ok g ->
    RSDA RESV (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gzP g) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz (amallocD RESV) afreeD g).
  Proof. intros g Hg. exact (HKgzA_Ck g Hg). Qed.
End ZArmsAInst.
