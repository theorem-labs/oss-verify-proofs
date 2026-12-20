(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfInvokeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPublic Require Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PublicWriteCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPutc Require Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require WriteAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FlushOperationA ItemOperationA PutsOperationA GzipPrintfCallerA GzipPrintfNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SyncOperationA.
From Stdlib Require Import NArith ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipSettingsReadyA GzipParamsDeflateNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateCopyOperationA InflateBackOperationA DeflateCopyOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateDictionaryOperationA HeaderNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require OperationRegistry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverStackOperationA DriverOperationsA GzipErrorGrantedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DictionaryOperation7A DictionaryOperation17A
  Operation0 Operation26 EndOperationA DeflateNewOperationA DeflateTuneOperationA DeflatePrimeOperationA DeflateQueryOperationA DeflateResetOperationA InflateNewOperationA InflateResetOperationA InflateDictionaryOperationA InflatePrimeOperationA
  InflateQueryOperationA SystemOperationsA FileOperationA FileReadOperationA StatOperationA
  FdOpenOperationA FdOperationsA GzipOpenPathCallerA DescriptorModeCallerA BufferCallA SeekOperationA RewindOperationA GzReadOperationsA
  OffsetOperationA ClearOperationA ErrorOperationA CloseOperationA WriteOperationA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharOperationA CharFallbackA WriterBindingA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CompressOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require UncompressOperationA.
Import ListNotations.
Section Driver.
Context {rc:runConstT}.
Variable resv : list (Z*Z).
Variable compress : CloseAsan.compress resv.
Variable initialize : CloseAsan.initialize resv.
Let close := CloseAsan.close resv compress initialize.
Local Notation op := (DriverStackOperationA.at_dispatch resv).
Local Definition native {k} (proof:DriverOperationsA.operation resv k) : OperationRegistry.entry op :=
  @existT N op k (DriverStackOperationA.at_dispatch_of resv k proof).
Local Definition original {k} (proof:OperationBindA.operation resv k) := native (DriverOperationsA.from_original resv k proof).

Local Lemma sync : op 22%N.
Proof.
  unfold DriverStackOperationA.at_dispatch, ArmStmtSA.arm_stmtSAx_for. intros.
  match goal with H : DriverRuntimeKitA.kit _ /\ _ |- _ => destruct H as (kit & chain & slot & caller) end.
  eapply (SyncOperationA.operation_22 resv close); eassumption.
Qed.

Definition checked : list (OperationRegistry.entry op) :=
  [ original (Operation0.operation_0 resv);
    @existT N op 1%N (CompressOperationA.operation resv close);
    @existT N op 2%N (UncompressOperationA.operation resv close);
    native (DeflateNewOperationA.operation_3 resv close);
    native (DeflateTuneOperationA.operation_5 resv close);
    native (DeflateDictionaryOperationA.operation_6 resv close);
    native (DictionaryOperation7A.operation_7 resv close);
    native (DeflatePrimeOperationA.operation_9 resv close);
    native (DeflateQueryOperationA.operation_11 resv close);
    native (DeflateCopyOperationA.operation_12 resv close);
    native (DeflateResetOperationA.operation_13 resv close);
    native (InflateNewOperationA.operation_14 resv close);
    native (InflateResetOperationA.operation_15 resv close);
    native (InflateDictionaryOperationA.operation_16 resv close);
    native (DictionaryOperation17A.operation_17 resv close);
    native (HeaderNativeA.operation_18 resv close);
    native (InflatePrimeOperationA.operation_19 resv close);
    native (InflateQueryOperationA.operation_21 resv close);
    @existT N op 22%N sync;
    native (InflateCopyOperationA.operation_23 resv close);
    native (InflateBackOperationA.operation resv);
    native (EndOperationA.operation_25 resv);
    original (Operation26.operation_26 resv);
    original (SystemOperationsA.sysplan_operation resv);
    original (FileOperationA.file_set resv);
    native (FileReadOperationA.file_get resv close);
    original (SystemOperationsA.unlink_operation resv);
    original (StatOperationA.stat_operation resv);
    native (FdOpenOperationA.fd_open resv close);
    original (FdOperationsA.close_fd resv);
    @existT N op 35%N (GzipOpenPathCallerA.operation resv);
    @existT N op 36%N (DescriptorModeCallerA.operation resv close);
    original (BufferCallA.buffer_operation resv);
    native (GzipSettingsReadyA.operation resv compress initialize GzipParamsDeflateNativeA.checked);
    native (WriteOperationA.write resv (GzipPublic.Asan.lift resv
      (PublicWriteCallA.call resv (WriteAsan.verified resv compress initialize)
        (GzipErrorGrantedA.no_previous_message resv))));
    native (ItemOperationA.write resv compress initialize (GzipErrorGrantedA.no_previous_message resv));
    native (CharOperationA.putc resv (GzipPutc.Asan.lift resv (CharFallbackA.native resv (WriteAsan.verified resv compress initialize)
      (WriterBindingA.zero_from resv compress initialize))));
    native (PutsOperationA.operation resv compress initialize);
    native (GzipPrintfCallerA.operation_fixed resv
      (GzipPrint.Asan.lift resv GzipPrintfInvokeA.image_string (GzipPrintfNativeA.native resv compress initialize)));
    native (FlushOperationA.flush resv compress initialize);
    original (SeekOperationA.seek resv);
    original (RewindOperationA.rewind_operation resv);
    original (GzReadOperationsA.tell_operation resv);
    original (OffsetOperationA.offset_operation resv);
    original (GzReadOperationsA.eof_operation resv);
    original (ClearOperationA.clear_operation resv);
    original (ErrorOperationA.error_operation resv);
    native (CloseOperationA.gz_close resv compress initialize) ].
Definition remaining := OperationRegistry.remaining op checked.
Theorem complete : remaining -> forall k, (k < 59)%N -> op k.
Proof. exact (OperationRegistry.complete op checked). Qed.
End Driver.
