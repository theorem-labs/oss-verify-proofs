(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzAheapFakeApartA.
Open Scope Z_scope.

Section GzAheapFakeApartInstSA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Theorem gza_aheap_fake_apart_AI_SA :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzAheapFakeApartA.GZA_AHEAP_FAKE_APART
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzAheapFakeApartA.GZA_AHEAP_FAKE_APART.
    intros L RNG st LB m p A n H Hin.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA_E in H.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AHI_hb_fake L RNG st LB m p A n H Hin).
  Qed.
End GzAheapFakeApartInstSA.
