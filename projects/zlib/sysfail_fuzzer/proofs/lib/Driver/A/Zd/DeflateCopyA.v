(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dcInstC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqCopy14U ZdRdiCopy14U.
Definition run {rc:runConstT} := @A_dcInstC.deflateCopy_AI rc AsanCalleeR6a.asan_memcpy_run6aR_ok ZdDeqCopy14U.deqs_flip_dcpy14 ZdRdiCopy14U.rdi_dcpy14 ZdDeqCopy14U.ph_of_deqs_flip.
