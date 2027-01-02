(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingLawsA.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA PendingStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS RuntimeInsertionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Section Laws.
  Context {rc : runConstT}.
  Lemma laws kit killD killI killG AI close_depth resv o pv n nb : 0 < pv < 2^64 ->
    (forall F d i victim, RuntimeInsertionA.kill_at kit killD killI killG hpA AI close_depth resv
       (DriverAstrStreamLawsAU.pending o pv n nb) victim F i d) ->
    RuntimeInsertionA.pend_lawsA kit killD killI killG DriverAstrRepAU.rep hpA AI close_depth resv
      (DriverAstrStreamLawsAU.pending o pv n nb) (kind_ofA (Some o)) o pv n.
  Proof.
    intros PV kill. constructor.
    - exact PV.
    - exact (DriverAstrStreamLawsAU.pending_frame o pv n nb).
    - exact (DriverAstrStreamLawsAU.pending_vm o pv n nb).
    - intros m d ps LA LBL e [(NL & LBL0 & bl0 & HA & _ & _ & _ & LR & _) _] Hin.
      exact (ll_kindsA _ _ (LibRepFullA.lib_lawsAH_full HA) m (sd_blocks d bl0) ps LA LBL0 e LR Hin).
    - intros m d ps LA LBL i old [(NL & LBL0 & bl0 & HA & _ & _ & _ & LR & _) _] Hi HS HO.
      exact (ll_zstrmA _ _ (LibRepFullA.lib_lawsAH_full HA) m (sd_blocks d bl0) ps LA LBL0 i old LR Hi HS HO).
    - intros m d ps LA LBL i [rep valid] empty. split; [|exact valid].
      exact (PendingLawsA.clear o pv n nb _ _ _ _ _ _ rep empty).
    - exact kill.
    - intros m d ps LA LBL i [rep valid] bound empty. split; [|exact valid].
      exact (PendingLawsA.file o pv n nb _ _ _ _ _ _ rep bound empty).
  Qed.
End Laws.
