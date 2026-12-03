(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateGetDictionaryAU DriverAstrInflateGetDictionaryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdGetDictA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require IgdwClosedSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateGetDictionary_siteOSAU deflateGetDictionary_siteOSAU_proof
  inflateGetDictionary_siteOSAU inflateGetDictionary_siteOSAU_proof.

Local Ltac frame := first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full | solve [intros; reflexivity]
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell].

Theorem deflate {rc:runConstT} : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateGetDictionary_siteOSAU.deflateGetDictionary_siteOSAU_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Proof. apply DriverAstrDeflateGetDictionaryAU.deflateGetDictionary_siteOSAU_proof; first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdGetDictA2.deflateGetDictionary_stmtA_ok | frame]. Qed.

Theorem inflate {rc:runConstT} : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.inflateGetDictionary_siteOSAU.inflateGetDictionary_siteOSAU_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Proof. apply DriverAstrInflateGetDictionaryAU.inflateGetDictionary_siteOSAU_proof; first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.IgdwClosedSAU.igdw_closedSAU | frame]. Qed.
