(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzStrCntAU GzStrCntInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AciLocaleSAU AInstanceMSAU AInstanceFSAU ACntKeepSAU.
Open Scope Z_scope.

Section StrCntCloseSAU.
  Context {rc : runConstT}.

   
  Lemma AI_SA_cnt_nclient : forall a, ABase.ATP + 16 <= a < ABase.ATP + 20 ->
    ~ ABase.in_ranges (AMalloc_iface.aci OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA) a.
  Proof.
    intros a Ha (iv & Hiv & Hr). rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_aci in Hiv.
    assert (H : forallb (fun iv => orb (Z.leb (ABase.ATP + 20) (fst iv)) (Z.leb (snd iv) (ABase.ATP + 16)))
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.drv_img_rangesL ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceMSAU.strerr_rows ++ [(AddrAUS.d_stdout__buf - 48,AddrAUS.d_stdout__buf + 1040)]) = true)
      by (vm_compute; reflexivity).
    rewrite forallb_forall in H. specialize (H iv Hiv). apply orb_true_iff in H. rewrite !Z.leb_le in H. lia.
  Qed.

   
  Theorem gzc_strcnt_keep_AI_SA :
    GzStrCntAU.GZA_STRCNT_KEEP GzCallInstSAU.gzc_psegsA (GzCallInstSAU.gzc_AHEAPA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA)
      (GzCallInstSAU.gzc_apresA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA
      GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA.
  Proof.
    eapply GzStrCntInstSAU.gzc_strcnt_keepA.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ACntKeepSAU.AI_SA_tp16.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ACntKeepSAU.AI_SA_cnt_keep.
    - exact AI_SA_cnt_nclient.
  Qed.
End StrCntCloseSAU.
