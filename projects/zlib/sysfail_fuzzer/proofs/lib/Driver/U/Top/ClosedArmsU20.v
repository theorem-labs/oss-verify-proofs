(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsHAU ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU report_ihdr_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_noteGOU A_reportGOU ZtHrepU HReadTPU TSyncTPU SyncZsTPU ZtRepArenaBackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiLawsU ZiInflCloseUE ZiInflFaPfUE ZiLib2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepRih_r2_proof LibRepCurInf_r2_proof inflate_sitePSU_proof
  note_counters_siteASU_proof keep_cur_infOSU_P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_20 ClosedArmsU20Head
  ClosedArmsU20Held ClosedArmsU21 ClosedArmsU22 ClosedArmsU27.

Section InflateArm.
Context {rc : runConstT}.
Local Ltac cur_frame :=
  intros m m1 L hmap pv z st Hrep keep cells;
  eapply ZiLawsU.srep_inf_cur_frame_ok; [exact Hrep | | exact cells];
  intros a [[stream outside] | blocks]; apply keep; [left; split; [exact stream|] | right; exact blocks];
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCur_r2_proof.cur_ivlP, ZdLawsU.cur_ivl in *; lia.
Local Ltac cur_law := first [repkit | exact ZiLawsU.srep_inf_cur_ok
  | exact ZiLawsU.srep_inf_cur_frame_ok | exact ZiLawsU.srep_inf_zs_ok
  | exact ZtRepArenaBackU.trep_arena_back_ok | exact ClosedArmsU27.def_kill_U
  | exact ClosedArmsU27.inf_kill_U | exact ClosedArmsU27.gz_kill_U | solve [cur_frame]].

Lemma cur_count_U : @AsmArmsU_20.P_20_CUR_CNT rc.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2_proof.LibRepCur_inf_cnt_r2_ok; cur_law. Qed.

Lemma inf_site_U : @AsmArmsU_20.P_20_INFL rc.
Proof.
  eapply inflate_sitePSU_proof.inflate_sitePSU_proof;
    first [ exact (ZiInflCloseUE.inflate_stmtU_e_top ZiLib2U.cb_c_ok
                     ZiInflFaPfUE.zalloc_hook_granted_gE_fa_closed ZiInflFaPfUE.zalloc_hook_denied_gE_fa_closed)
          | exact cur_count_U | exact HReadTPU.hread_tU_ok
          | exact (TSyncTPU.tsync_tU_ok ZtHrepU.hrep ClosedArmsU20Head.asm_hrep_head_rep_ex)
          | solve [eapply SyncZsTPU.lr_slotsync_zs_okU; first [repkit | exact ZdLawsHAU.srep_def_HA_ok | exact asm_srep_inf_mono]] | repkit ].
Qed.

Lemma keep_cur_inf_U : @AsmArmsU_20.P_20_KEEPC rc.
Proof.
  eapply keep_cur_infOSU_P.keep_cur_infOSU_P;
    first [ cur_law | intro ha; first
      [ solve [eapply ClosedArmsU20Held.CUR_CELLS_ok; cur_law]
      | solve [eapply ClosedArmsU20Held.CUR_FRAME_ok; cur_law]
      | solve [eapply ClosedArmsU20Held.ZB_ok; cur_law]
      | solve [eapply ClosedArmsU20Held.SLOTW_ok; cur_law]
      | solve [eapply ClosedArmsU20Held.HPUTK_ok; cur_law]
      | solve [eapply ClosedArmsU20Held.FILE_ok; cur_law] ] ].
Qed.

Lemma arm_20_U : ArmStmtSU.arm_stmtSUxB ZS KD KI KG SD SI SG SF LIBU HPU 20%N.
Proof.
  apply AsmArmsU_20.arm_20_U.
  - exact ClosedArmsU21.slot_inf_U.
  - exact ClosedArmsU22.inf_msg_U.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepRih_r2_proof.LR_RIH_ok; first [repkit | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepRih_r2_proof.rih_cells_of_trep].
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2_proof.LibRepCur_inf4_cells_r2_ok; cur_law.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2_proof.LibRepCur_inf4_frame_r2_ok; cur_law.
  - exact cur_count_U.
  - exact ClosedArmsU27.kill_U.
  - exact ClosedArmsU21.want_inf_U.
  - exact inf_site_U.
  - exact note_counters_siteASU_proof.note_counters_siteASU_proof.
  - exact (report_ihdr_siteSU_proof.report_ihdr_siteSU_proof
             A_noteGOU.note_siteGSU_proof A_reportGOU.report_siteGPSU_proof).
  - exact keep_cur_inf_U.
Qed.
End InflateArm.
