(* pc-inflate            (C2 / J3-B, DEV): DUA/J3/ZArmsA's three facts at RunDA's instance: RXA (DUA/PairA.RXP_A at
   DUA/OwnA.OWN_A with J3CapSites' caps), CL_A, HM_A / HF_A, guards PtTotal.PhiP / DUA/J3/PhiPA.PhiPA. These are
   RunDA.runDA_R's Section hypotheses HA / HKd / HKi at side 1 = z_stepD_allP / zkillD_defP / zkillD_infP and side 2 =
   z_stepD_all / zkillD_def / zkillD_inf at amallocD RESV / afreeD. The one new law is RXA_perm (runD_zlib_R does not use
   HXperm; the arms and the kills do). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe Stdio StepB KEv ModelInv RSim RSimProg
  PTotal AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA PairA OwnA OwnALaws PairAInst J3CapSites J3CapLaws.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.J3 Require Import PhiPA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J3 Require Import RunDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.J3 Require ZArmsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Section ZArmsAInst. Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Notation OWNJ := (OWN_A RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A).
  #[local] Notation RXA := (RXP_A OWNJ).

  (** RSimD's HXperm at RXA: side 1 by Spec's OWN_perm, side 2 by own_a_laws' third law *)
  Lemma RXA_perm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RXA X s1 mo1 s2 mo2 -> RXA Y s1 mo1 s2 mo2.
  Proof.
    intros X Y s1 mo1 s2 mo2 HP (H1 & H2 & Hr).
    destruct (own_a_laws_inst RESV PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A) as (_ & _ & LP).
    unfold RXP_A. split; [| split; [| exact Hr]].
    - eapply OWN_perm; [| exact H1]. unfold pXA. apply Permutation_map. exact HP.
    - exact (LP _ _ _ _ (Permutation_map _ HP) H2).
  Qed.

  (** RunDA's HA / HKd / HKi at the instance *)
  Lemma HA_inst : forall k, (k < 28)%N -> k <> 27%N ->
    forall E w, LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
      RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RXA E w (ZArmsGen.z_stepD_allP k)
        (ZArmsGen.z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa k) eqA.
  Proof.
    exact (ZArmsA.HA_A RESV PhiP PhiPA RXA (RXA_get RESV) (RXA_set RESV) RXA_perm (HM_A RESV) CL_A
             (HF_A RESV)).
  Qed.
  Lemma HKd_inst : forall z ds, RSDA RESV (ZArmsD.zkillD_defP z ds) (ZArmsD.zkillD_def (amallocD RESV) afreeD z ds).
  Proof. exact (ZArmsA.HKd_A RESV PhiP PhiPA RXA RXA_perm CL_A (HF_A RESV)). Qed.
  Lemma HKi_inst : forall z st, RSDA RESV (ZArmsD.zkillD_infP z st) (ZArmsD.zkillD_inf (amallocD RESV) afreeD z st).
  Proof. exact (ZArmsA.HKi_A RESV PhiP PhiPA RXA RXA_perm CL_A (HF_A RESV)). Qed.
End ZArmsAInst.
