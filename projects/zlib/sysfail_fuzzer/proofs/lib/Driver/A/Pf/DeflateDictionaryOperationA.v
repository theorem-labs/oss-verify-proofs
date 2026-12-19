(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateSetDictionary Require StoreDictionaryAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import QueryContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateDictionaryBodyA DeflateDictionarySitesA DeflateDictionaryWantA DeflateDictionaryRunA DeflateDictionaryCallA DeflateDictionaryRefileA DeflateDictionaryCallSiteA StageCallA CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseSiteA DriverOperationsA LibLawsStateA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
Theorem native {rc:runConstT} : DeflateDictionaryCallSiteA.deflateSetDictionary_siteSA_body LR HP AI.
Proof.
  eapply DeflateDictionaryCallA.deflateSetDictionary_siteSA_ok;
    first [exact StoreDictionaryAsan.lower
           |solve [eapply DeflateDictionaryRefileA.close;exact LibRepFullA.rep_lawsA_full]
           |apply LibLawsStateA.LR_BLKS_lawA_ok|apply LibLawsStateA.LR_ZTINV_lawA_ok
           |exact LibRepFullA.lib_lawsA_full|CoreCallsA.operation_runtime|CoreCallsA.operation_cell
           |solve [rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok;vm_compute;reflexivity]].
Qed.
Theorem operation_6 {rc:runConstT} resv : DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 6%N.
Proof.
  intro close. unfold DriverOperationsA.operation. apply DeflateDictionaryBodyA.SA_A06_proof.
  - reflexivity.
  - exact (DeflateDictionaryWantA.acquire resv close).
  - apply DeflateDictionarySitesA.STAGE6_of, StageCallA.stage_call.
  - apply DeflateDictionaryRunA.run, native.
  - apply DeflateDictionarySitesA.NOTE6_of, CoreCallsA.note_call.
Qed.
