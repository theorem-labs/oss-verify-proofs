(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateDictionaryCallAU DriverAstrDeflateDictionaryRunAU DriverAstrDeflateDictionaryWantAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateDictionaryBodyA DeflateDictionarySitesA DeflateDictionaryWantA DeflateDictionaryRunA DeflateDictionaryCallA DeflateDictionaryRefileA DeflateDictionaryCallSiteA StageCallAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverOperationsA LibLawsStateA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdSetDictA15.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
Theorem native {rc:runConstT} : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateDictionaryCallSiteA.deflateSetDictionary_siteSA_body DriverAstrRepAU.rep HP AI.
Proof.
  eapply DriverAstrDeflateDictionaryCallAU.deflateSetDictionary_siteSA_ok;
    first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdSetDictA15.deflateSetDictionary_stmtA_okA
           |solve [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateDictionaryRefileA.close;exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.rep_lawsA_full]
           |apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_BLKS_lawA_ok|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_ZTINV_lawA_ok
           |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroCellsAS.got_std_lawA_ok|exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroCellsAS.stdc_lawA_ok|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell
           |solve [rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_aci; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.covb_ok;vm_compute;reflexivity]].
Qed.
Theorem operation_6 {rc:runConstT} resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv -> DriverAstrOperationsAU.operation resv 6%N.
Proof.
  intro close. unfold DriverAstrOperationsAU.operation. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateDictionaryBodyA.SAU_A06_proof.
  - reflexivity.
  - exact (DriverAstrDeflateDictionaryWantAU.acquire resv close).
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateDictionarySitesA.STAGE6_of, DriverAstrCallsAU.stage.
  - apply DriverAstrDeflateDictionaryRunAU.run, native.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateDictionarySitesA.NOTE6_of, DriverAstrCallsAU.note.
Qed.
