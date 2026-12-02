(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_hputLBSHU ZtRepArenaBackU ZCurBridgeU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require deflate_push_siteO_r2_proofSU note_counters_siteASU_proof
  keep_cur_defOSU_P LibRepCurDef_r2_proofH zalloc_siteA_r2_proof hput_siteSUK_proof minvc_reframe_hSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU ClosedArmsU0Init ClosedArmsU005.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_10 AsmGzCloseU ClosedArmsU003 ClosedArmsU004 ClosedArmsU009.

Section Arm.
Context {rc : runConstT}.
Lemma push_U : @AsmArmsU_10.P_10_DPUSH rc.
Proof. eapply deflate_push_siteO_r2_proofSU.deflate_push_siteO_r2_proofSU; low_rep rc. Qed.

Local Ltac fixed_rep := first [repkit | exact ZCurBridgeU.SDC | exact ZCurBridgeU.SDCF | exact ZtRepArenaBackU.trep_arena_back_ok].
Local Ltac fixed_law := first [
    exact asm_hp_none | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_hp_some_ok
  | solve [hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lrH_frame; first [eassumption | fixed_rep]]
  | solve [hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lrH_vm; eassumption]
  | solve [hnf; intros; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lrH_arena; first [eassumption | fixed_rep]] ].

Lemma keep_cur_def_U : @AsmArmsU_10.P_10_KEEP rc.
Proof.
  eapply keep_cur_defOSU_P.keep_cur_defOSU_P; first [fixed_rep | intro HA].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2_proofH.LibRepCur_def_cells_r2_okH; fixed_rep.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2_proofH.LibRepCur_def_frame_r2_okH; fixed_rep.
  - eapply (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepPH SDEF SINF TREP TFP HA) HPU);
      first [fixed_law | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof].
  - intros m d ps LA LBL s LB blk m' LX HP H0 H16.
    exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_fresh SDEF SINF TREP TFP ltac:(repkit) ltac:(repkit)
      m d ps LA LBL HA s LB blk m' LX HP H0 H16)).
  - eapply hput_siteSUK_proof.hput_siteSUK_gen;
      first [fixed_law | eapply minvc_reframe_hSU_proof.minvc_reframe_hSU_proof].
  - eapply (A_hputLBSHU.pend_laws_keep_viewSHU SDEF SINF TREP TFP HA);
      first [fixed_rep | init_premise rc].
Qed.
Definition closed_arm_10_U := @AsmArmsU_10.arm_10_U rc ClosedArmsU004.dset_U ClosedArmsU004.dmsg_U
  ClosedArmsU004.cells_U ClosedArmsU004.cur_frame_U ClosedArmsU009.cnt_U AsmGzCloseU.kill_U
  ClosedArmsU003.want_def_U push_U note_counters_siteASU_proof.note_counters_siteASU_proof keep_cur_def_U.
End Arm.
