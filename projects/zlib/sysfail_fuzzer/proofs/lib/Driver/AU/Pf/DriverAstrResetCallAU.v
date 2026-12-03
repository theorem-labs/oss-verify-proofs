(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrResetSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdReset2A4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA_proof ResetCallSpecA.
Local Open Scope Z_scope.
Theorem reset {rc:runConstT} : ResetCallSpecA.reset_call DriverAstrRepAU.rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AInstanceFSAU.AI_SA.
Proof.
  apply DriverAstrResetSiteAU.deflateReset_siteSA_proof;
    first [apply ZdReset2A4.deflateReset_stmtA_ok;[exact ZdRows14U.deq_reset14_core|exact ZdRdiRkU.rdi_reset]
      |exact LibRepFullA.lib_lawsA_full |exact LibRepFullA.rep_lawsA_full |solve [intros;reflexivity]
      |DriverAstrCallsAU.operation_frame |CoreCallsAU.note_laws |idtac].
  all: lazymatch goal with |- exists iv, In iv _ /\ fst iv <= ?lo /\ ?hi <= snd iv =>
    destruct (GlobalShadowAU.covb_ok AciLocaleSAU.drv_img_rangesL lo hi ltac:(vm_compute;reflexivity)) as (iv & entry & low & high);
    exists iv;split;[rewrite AInstanceFSAU.AI_SA_aci;apply in_or_app;left;exact entry|exact (conj low high)] end.
Qed.
