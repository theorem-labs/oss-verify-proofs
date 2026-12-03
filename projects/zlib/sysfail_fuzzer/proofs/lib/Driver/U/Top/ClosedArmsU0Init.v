(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require ClosedArmsU27.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunNoWf GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillPendCS ZKillPendGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdKillP ZiKillP AmKillGzXU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require deflateInit2_siteOSU_proof inflateInit2_siteOSU_proof inflateInit__siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitClosedUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInit2UE ZiInitUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmGzCloseU AsmArmsU_03 AsmArmsU_14.

Ltac init_destructor rc := first [
  repkit | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof | exact (@AsmGzCloseU.gzclose_U rc)
  | exact GzCompRunNoWf.gz_comp_run_L_nowf | exact GzCompRunNoWf.gz_comp_run_bufs_nowf
  | exact GzCompRunNoWf.gz_zero_run_fine_nowf ].

Ltac init_premise rc := first [
  exact (@ClosedArmsU27.def_kill_U rc) | exact (@ClosedArmsU27.inf_kill_U rc) | repkit | exact (ZdInitClosedUE.init2_closedUE rc)
  | exact (ZiInit2UE.init2_U_e_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof) | exact ZiInitUE.init__U_e_ok
  | exact ZKillPendCS.zkillD_def_pend_okT | exact ZKillPendCS.zkillD_inf_pend_okT
  | exact (fun nb => ZKillPendGzS.zkillD_gz_pend_okT_on nb GzCloseRunNoWfPf.gzclose_run_nowf_pf)
  | solve [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdKillP.kill_def_P_ok; init_destructor rc]
  | solve [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZiKillP.kill_inf_P_ok; init_destructor rc]
  | solve [eapply AmKillGzXU.am_kill_gzxU; init_destructor rc] ].

Lemma dinit_U {rc : runConstT} : @AsmArmsU_03.P_03_DINIT2 rc.
Proof. eapply deflateInit2_siteOSU_proof.deflateInit2_siteOSU_proof; init_premise rc. Qed.

Lemma iinit2_U {rc : runConstT} : @AsmArmsU_14.P_14_INIT2 rc.
Proof. eapply inflateInit2_siteOSU_proof.inflateInit2_siteOSU_proof; init_premise rc. Qed.

Lemma iinit_U {rc : runConstT} : @AsmArmsU_14.P_14_INIT_ rc.
Proof. eapply inflateInit__siteOSU_proof.inflateInit__siteOSU_proof; init_premise rc. Qed.
