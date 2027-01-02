(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzBmapLawsInstP GzGrantLaws.

Section GrantInst.
  Context {rc : runConstT}.

  Lemma gz_grant_unkeptP :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzGrantLaws.GZ_GRANT_UNKEPT
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap.
  Proof.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzGrantLaws.gz_grant_unkept_of _
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.rheap_nodup_P).
  Qed.

  Lemma gz_grant_unkeptU :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzGrantLaws.GZ_GRANT_UNKEPT
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap.
  Proof.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzGrantLaws.gz_grant_unkept_of _
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsInstP.rheap_nodup_U).
  Qed.
End GrantInst.
