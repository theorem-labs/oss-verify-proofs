(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA AciRowsSA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdReset2A4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateReset_siteSA_proof ResetCallSpecA.
Local Open Scope Z_scope.
Theorem reset {rc:runConstT} : ResetCallSpecA.reset_call LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA.
Proof.
  apply deflateReset_siteSA_proof.deflateReset_siteSA_proof;
    first [apply ZdReset2A4.deflateReset_stmtA_ok;[exact ZdRows14U.deq_reset14_core|exact ZdRdiRkU.rdi_reset]
      |exact LibRepFullA.lib_lawsA_full |exact LibRepFullA.rep_lawsA_full |solve [intros;reflexivity]
      |CoreCallsA.operation_frame |CoreCallsA.operation_runtime |idtac].
  all: lazymatch goal with |- exists iv, In iv _ /\ fst iv <= ?lo /\ ?hi <= snd iv =>
    destruct (AciRowsSA.covb_ok AciLocaleSA.drv_img_rangesL lo hi ltac:(vm_compute;reflexivity)) as (iv & entry & low & high);
    exists iv;split;[rewrite AInstanceFSA.AI_SA_aci;apply in_or_app;left;exact entry|exact (conj low high)] end.
Qed.
