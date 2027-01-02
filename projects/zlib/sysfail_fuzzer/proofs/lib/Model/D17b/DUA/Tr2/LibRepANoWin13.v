(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require LibRepA ATopKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD.    
Open Scope Z_scope.

Section NoWin13A.
  Context {rc : runConstT}.

  Lemma lr_ser_nowin13_A : forall m d ps LA LBL i z ds,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.LibRepFullA.librepFullA m d ps LA LBL ->
    h_p (DslBytes.nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false.
  Proof.
    intros m d ps LA LBL i z ds (HA & (_ & (_ & SR) & _ & _ & _ & _ & LH & _)) E.
    rewrite nthN_nth in E.
    destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hi|Hi].
    - specialize (SR (N.to_nat i) Hi).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.LibRepA.slot_repA in SR. destruct SR as (_ & _ & SR).
      rewrite E in SR. destruct SR as (_ & SD).
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdNoGuardU.rdi_win13_false ds z
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ATopKitA.srep_defA_rdiA _ _ _ _ _ _ SD)).
    - rewrite nth_overflow in E by lia. discriminate E.
  Qed.
End NoWin13A.
