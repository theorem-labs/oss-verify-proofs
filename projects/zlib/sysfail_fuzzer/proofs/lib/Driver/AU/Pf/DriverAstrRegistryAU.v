(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPublic Require Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSettingsSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPutc Require Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require WriteCombined.
From Stdlib Require Import NArith ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require OperationRegistry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitializeAU GzipInitNativeA GzipErrorGrantedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU
  DriverAstrSystemAU DriverAstrPrintfAU DriverAstrQueryAU DriverAstrOffsetAU DriverAstrRewindAU DriverAstrClearAU DriverAstrErrorAU DriverAstrSeekAU
  DriverAstrEndAU DriverAstrFdCloseAU DriverAstrBufferAU DriverAstrSettingsOperationAU DriverAstrGzipCloseAU DriverAstrTuneOperationAU DriverAstrResetOperationAU DriverAstrInflateQueryOperationAU DriverAstrDeflateQueryOperationAU DriverAstrInflateResetOperationAU
  DriverAstrDeflateNewOperationAU DriverAstrInflateNewOperationAU DriverAstrDeflatePrimeOperationAU DriverAstrInflatePrimeOperationAU
  DriverAstrDeflateDictionaryOperationAU DriverAstrInflateDictionaryOperationAU DriverAstrDictionaryOperation7AU DriverAstrDictionaryOperation17AU
  DriverAstrDeflateCopyOperationAU DriverAstrSyncOperationAU DriverAstrInflateCopyOperationAU
  DriverAstrInflateBackOperationAU
  DriverAstrInflateHeaderDriverAU
  DriverAstrCompressOperationAU DriverAstrUncompressOperationAU
  DriverAstrFileOperationAU DriverAstrFileReadOperationAU DriverAstrFdOpenOperationAU
  DriverAstrPathCallerAU DescriptorModeCallerAU
  DriverAstrWriteOperationAU DriverAstrItemOperationAU DriverAstrCharOperationAU DriverAstrPutsOperationAU DriverAstrFlushOperationAU
  CharFallbackAU WriterBindingAU
  GzipSettingsReadyAU GzipParamsDeflateNativeAU GzipWriterCompressionAU GzipPrintfSiteAU GzipPrintfCalleeAU.
Import ListNotations.

Section Operations.
Context {rc:runConstT}.
Variable resv : list (Z*Z).
Local Definition compress := GzipWriterCompressionAU.remaining resv.
Local Definition initialize := GzipInitializeAU.initialize resv
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzipInitNativeA.initialize resv).
Local Definition close := CloseCombined.close resv compress initialize.
Local Notation op := (DriverAstrOperationsAU.at_dispatch resv).
Local Definition entry {k} (proof : DriverAstrOperationsAU.operation resv k) : OperationRegistry.entry op :=
  @existT N op k (DriverAstrOperationsAU.at_dispatch_of resv k proof).

Definition checked : list (OperationRegistry.entry op) :=
  [entry (DriverAstrOperationsAU.compress_bound resv);
   @existT N op 1%N (DriverAstrCompressOperationAU.operation resv close);
   @existT N op 2%N (DriverAstrUncompressOperationAU.operation resv close);
   entry (DriverAstrDeflateNewOperationAU.operation_3 resv close);
   entry (DriverAstrTuneOperationAU.operation_5 resv close);
   entry (DriverAstrDeflateDictionaryOperationAU.operation_6 resv close);
   entry (DriverAstrDictionaryOperation7AU.operation_7 resv close);
   entry (DriverAstrDeflatePrimeOperationAU.operation_9 resv close);
   entry (DriverAstrDeflateQueryOperationAU.operation_11 resv close);
   entry (DriverAstrDeflateCopyOperationAU.operation_12 resv close);
   entry (DriverAstrResetOperationAU.operation_13 resv close);
   entry (DriverAstrInflateNewOperationAU.operation_14 resv close);
   entry (DriverAstrInflateResetOperationAU.operation_15 resv close);
   entry (DriverAstrInflateDictionaryOperationAU.operation_16 resv close);
   entry (DriverAstrDictionaryOperation17AU.operation_17 resv close);
   entry (DriverAstrInflateHeaderDriverAU.operation_18 resv close);
   entry (DriverAstrInflatePrimeOperationAU.operation_19 resv close);
   entry (DriverAstrInflateQueryOperationAU.operation_21 resv close);
   entry (DriverAstrSyncOperationAU.operation_22 resv close);
   entry (DriverAstrInflateCopyOperationAU.operation_23 resv close);
   entry (DriverAstrInflateBackOperationAU.operation resv);
   entry (DriverAstrEndAU.operation_25 resv);
   entry (DriverAstrOperationsAU.checksum resv);
   entry (DriverAstrSystemAU.sysplan resv);
   entry (DriverAstrFileOperationAU.file_set resv);
   entry (DriverAstrFileReadOperationAU.file_get resv close);
   entry (DriverAstrSystemAU.unlink resv);
   entry (DriverAstrOperationsAU.stat resv);
   entry (DriverAstrFdOpenOperationAU.fd_open resv close);
   entry (DriverAstrFdCloseAU.close_fd resv);
   @existT N op 35%N (DriverAstrPathCallerAU.operation resv);
   @existT N op 36%N (DescriptorModeCallerAU.operation resv close);
   entry (DriverAstrBufferAU.buffer_operation resv);
   entry (DriverAstrSettingsOperationAU.operation resv
     (DriverAstrSettingsSiteAU.link resv (GzipSettingsReadyAU.native resv compress initialize GzipParamsDeflateNativeAU.checked)));
   entry (DriverAstrWriteOperationAU.write resv (GzipPublic.Combined.lift resv
      (PublicWriteCallAU.call resv (WriteCombined.verified resv compress initialize)
        (GzipErrorGrantedAU.no_previous_message resv))));
   entry (DriverAstrItemOperationAU.write resv compress initialize (GzipErrorGrantedAU.no_previous_message resv));
   entry (DriverAstrCharOperationAU.putc resv (GzipPutc.Combined.lift resv (CharFallbackAU.native resv (WriteCombined.verified resv compress initialize)
      (WriterBindingAU.zero_from resv compress initialize))));
   entry (DriverAstrPutsOperationAU.operation resv compress initialize);
   entry (DriverAstrPrintfAU.operation resv (GzipPrintfSiteAU.native resv (GzipPrintfCalleeAU.driver resv)));
   entry (DriverAstrFlushOperationAU.flush resv compress initialize);
   entry (DriverAstrSeekAU.seek_operation resv);
   entry (DriverAstrRewindAU.rewind_operation resv);
   entry (DriverAstrQueryAU.tell resv);
   entry (DriverAstrOffsetAU.offset_operation resv);
   entry (DriverAstrQueryAU.eof resv);
   entry (DriverAstrClearAU.clear_operation resv);
   entry (DriverAstrErrorAU.error_operation resv);
   entry (DriverAstrGzipCloseAU.gz_close resv compress initialize)].

Definition remaining := OperationRegistry.remaining op checked.
Lemma complete : remaining -> forall k, (k<59)%N -> op k.
Proof. exact (OperationRegistry.complete op checked). Qed.
End Operations.
