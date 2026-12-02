(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzCallA DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_ser_callS.

Section SlotxSA.
  Context {rc : runConstT}.

  Theorem lr_slotx_lawSA_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_ser_callS.LR_SLOTX_lawSA gz_defrepA gz_infrepA gz_rhinvA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).
  Proof.
    intros sd si tr tf gd gi gr m d ps LA LBL [HA [_ [[_ SL] _]]].
    split.
    - intros i g Hi Hg.
      assert (Hi' : (N.to_nat i < 16)%nat) by lia.
      specialize (SL (N.to_nat i) Hi').
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth in Hg.
      rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth.
      destruct SL as [_ [_ SL]]. rewrite Hg in SL. destruct SL as [SL _]. exact SL.
    - intros i fd Hi Hf.
      assert (Hi' : (N.to_nat i < 16)%nat) by lia.
      specialize (SL (N.to_nat i) Hi').
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth in Hf.
      rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth.
      destruct SL as [_ [_ SL]]. rewrite Hf in SL. destruct SL as [E1 [E2 _]]. exact (conj E1 E2).
  Qed.
End SlotxSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_ser_callS.
Open Scope Z_scope.

Section KindsSA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z) -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z) -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.mem -> (N -> option (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.

  Theorem LR_KINDS_lawSA_ok :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_ser_callS.LR_KINDS_lawSA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
  Proof.
    intros m d ps LA LBL LR e He.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.lr_kindsA_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA
             m d ps LA LBL e LR He).
  Qed.
End KindsSA.
