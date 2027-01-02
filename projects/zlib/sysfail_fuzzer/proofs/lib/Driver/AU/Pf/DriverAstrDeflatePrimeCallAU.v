(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflatePrimeSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GlobalShadowAU DeflatePrimeNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflatePrime_siteSA_proof deflatePrime_siteSA.
Local Open Scope Z_scope.
Theorem prime {rc:runConstT} : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflatePrime_siteSA.deflatePrime_siteSA_stmt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Proof.
  apply DriverAstrDeflatePrimeSiteAU.deflatePrime_siteSA_proof;
    first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeNativeA.prime
      |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.rep_lawsA_full |solve [intros;reflexivity]
      |OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame |OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.note_laws |idtac].
  all: lazymatch goal with |- exists iv, In iv _ /\ fst iv <= ?lo /\ ?hi <= snd iv =>
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.covb_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.drv_img_rangesL lo hi ltac:(vm_compute;reflexivity)) as (iv & entry & low & high);
    exists iv;split;[rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_aci;apply in_or_app;left;exact entry|exact (conj low high)] end.
Qed.
