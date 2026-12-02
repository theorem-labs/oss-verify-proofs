(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AFake_iface AHeapP AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzBufAsanKeepInstA.
Open Scope Z_scope.

Section FakeAl64SA.
  Context {rc : runConstT}.

  Lemma fake_al64_AI_SA :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzBufAsanKeepInstA.GZA_AHEAP_FAKE_AL64
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzBufAsanKeepInstA.GZA_AHEAP_FAKE_AL64.
    intros L RNG s LBs m c F n H Hin.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA_E in H.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AHeapP.AHEAP_P in H.
    destruct H as (_ & _ & _ & HF).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.afake_lb L LBs m c F n HF Hin)
      as (Hc & Hn & _ & HFa & _).
    split; [exact HFa |].
    rewrite Hn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize.
    rewrite Z.pow_add_r by lia. change (2 ^ 6) with 64. rewrite Z.mul_comm. apply Z.mod_mul. lia.
  Qed.
End FakeAl64SA.
