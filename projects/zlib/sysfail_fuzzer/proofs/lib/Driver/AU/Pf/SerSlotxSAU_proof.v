(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzCallAU DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.

Section SlotxSAU.
  Context {rc : runConstT}.

  Theorem lr_slotx_lawSAU_ok : forall srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.LR_SLOTX_lawSAU gz_defrepA gz_infrepA gz_rhinvA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).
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
End SlotxSAU.
