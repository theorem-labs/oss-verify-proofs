(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdPendingA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflatePending_siteSA deflatePending_siteSA_proof.
Theorem pending {rc:runConstT} :
  deflatePending_siteSA.deflatePending_siteSA_stmt LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA.
Proof.
  apply deflatePending_siteSA_proof.deflatePending_siteSA_proof;
    first [exact ZdPendingA2.deflatePending_stmtA_ok|exact LibRepFullA.lib_lawsA_full
          |solve [intros;reflexivity]|CoreCallsA.operation_frame|CoreCallsA.operation_runtime].
Qed.
