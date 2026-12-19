(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Spec Asan.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverOperationsA DriverRuntimeKitA LibRepA LibLawsGlueA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require StringOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfDriverA GzipPrintfDriverNoteA GzipPrintfErrorA GzipPrintfInvokeA GzipPrintfSiteA.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Open Scope Z_scope.

Theorem operation_fixed {rc : runConstT} resv :
  GzipPrint.Spec.contract (GzipPrint.Asan.image resv GzipPrintfInvokeA.image_string) ->
  DriverOperationsA.operation resv 48%N.
Proof.
  intro callee.
  pose proof (GzipPrintfSiteA.site_fixed resv
    (GzipPrint.Asan.lower resv GzipPrintfInvokeA.image_string callee)) as printf.
  unfold DriverOperationsA.operation.
  eapply GzipPrintfDriverA.SA_A48_proof.
  all: try solve [reflexivity | operation_frame | operation_cell | exact printf
                | exact (StringOperationA.call resv) | exact (GzipPrintfDriverNoteA.driver_note resv)].
  - exact (LibLawsGlueA.LR_FRAME_S_lawA_of LR HP LibRepFullA.lib_lawsA_full).
  - unfold GzipPrintfDriverA.error_call.
    intros F FB R d s m c lo mid sv slot hn pv r g ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
      s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc (OK & SP & BK & LS & _) ST DI FRM SL HANDLE HPW PW PV RC.
    eapply (GzipPrintfErrorA.driver_error F FB R d s m c lo mid sv slot hn pv r g);
      first [eassumption|exact (proj1 PV)].
Qed.

Definition operation {rc : runConstT} resv (callee : GzipPrintfInvokeA.native resv) :=
  operation_fixed resv (GzipPrint.Asan.lift resv GzipPrintfInvokeA.image_string
    (GzipPrintfInvokeA.restrict_native resv callee)).
