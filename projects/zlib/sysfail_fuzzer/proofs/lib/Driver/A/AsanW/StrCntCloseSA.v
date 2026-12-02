(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA GzStrCntA GzStrCntInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AciLocaleSA AInstanceMSA AInstanceFSA ACntKeepSA.
Open Scope Z_scope.

Section StrCntCloseSA.
  Context {rc : runConstT}.

   
  Lemma AI_SA_cnt_nclient : forall a, ABase.ATP + 16 <= a < ABase.ATP + 20 ->
    ~ ABase.in_ranges (AMalloc_iface.aci OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA) a.
  Proof.
    intros a Ha (iv & Hiv & Hr). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA_aci in Hiv.
    assert (H : forallb (fun iv => orb (Z.leb (ABase.ATP + 20) (fst iv)) (Z.leb (snd iv) (ABase.ATP + 16)))
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AciLocaleSA.drv_img_rangesL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceMSA.strerr_rows) = true)
      by (vm_compute; reflexivity).
    rewrite forallb_forall in H. specialize (H iv Hiv). apply orb_true_iff in H. rewrite !Z.leb_le in H. lia.
  Qed.

   
  Theorem gzc_strcnt_keep_AI_SA :
    GzStrCntA.GZA_STRCNT_KEEP GzCallInstSA.gzc_psegsA (GzCallInstSA.gzc_AHEAPA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA)
      (GzCallInstSA.gzc_apresA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA
      GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA.
  Proof.
    eapply GzStrCntInstSA.gzc_strcnt_keepA.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA_tp16.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ACntKeepSA.AI_SA_cnt_keep.
    - exact AI_SA_cnt_nclient.
  Qed.
End StrCntCloseSA.
