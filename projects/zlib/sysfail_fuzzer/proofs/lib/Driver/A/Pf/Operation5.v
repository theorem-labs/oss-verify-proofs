(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A05_proof CoreCallsA TuneCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA DriverOperationsA DriverRuntimeKitA DriverDispatchA.

Theorem operation_5_from_want_def {rc : runConstT} resv :
  SA_A05_proof_4.want_def05_at_call resv LibRepFullA.librepFullA
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AInstanceFSA.AI_SA ->
  OperationBindA.operation resv 5%N.
Proof.
  intro W. assert (With : SA_A05_proof_4.want_def_with resv LibRepFullA.librepFullA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AInstanceFSA.AI_SA (fun m => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m /\ LocPin0InstSA.exit_kitSA0 m)).
  { unfold SA_A05_proof_4.want_def_with. intros. eapply W; first [eassumption|match goal with H : _ /\ _ |- _ => exact (proj1 H) end]. }
  unfold OperationBindA.operation. apply SA_A05_proof.SA_A05_proof;
    first [operation_frame |exact With |exact tune_call |exact note_call |reflexivity
          |intros m [(_ & _ & L) _]; exact L].
Qed.

Theorem operation_5_with_runtime {rc : runConstT} resv :
  SA_A05_proof_4.want_def_with resv LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AInstanceFSA.AI_SA
    (fun m => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.LOCALE_OK_SA m /\ DriverRuntimeKitA.kit m) ->
  DriverOperationsA.operation resv 5%N.
Proof.
  intro W. unfold DriverOperationsA.operation. apply SA_A05_proof.SA_A05_proof;
    first [exact W |exact DriverDispatchA.exit_kit_keep |operation_frame |exact tune_call |exact note_call |reflexivity
          |intros m [((_ & _ & L) & _) _]; exact L].
Qed.
