(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateInit Require StartInflateUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require InflateUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require BitsUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsHAU.
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillPendCS ZKillPendGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU LibRepP RF_mallocE RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtTfpSU A_noteGOU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require inflateInit2_siteOSU_proof
  want_inf_tail_stmtOSU_proof want_inf_site_stmtOSU_proof inflateMark_siteOSU_proof
  icopy_call_siteSU_proof zalloc_siteA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_20 AsmArmsU_21 AsmArmsU_23
  ClosedArmsU27 ClosedArmsU2File.

Section InflateArms.
Context {rc : runConstT}.

Local Ltac pending :=
  first [ repkit | exact ClosedArmsU27.def_kill_U | exact ClosedArmsU27.inf_kill_U
        | exact ClosedArmsU27.gz_kill_U
        | exact ZKillPendCS.zkillD_def_pend_okT | exact ZKillPendCS.zkillD_inf_pend_okT
        | exact (fun nb => ZKillPendGzS.zkillD_gz_pend_okT_on nb GzCloseRunNoWfPf.gzclose_run_nowf_pf) ].

Lemma want_inf_U : @AsmArmsU_21.P_21_WI rc.
Proof.
  eapply want_inf_site_stmtOSU_proof.want_inf_site_stmtOSU_proof;
    first [ exact asm_frame | exact asm_vm | exact ClosedArmsU2File.arena_U
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof
          | exact asm_kinds
          | eapply want_inf_tail_stmtOSU_proof.want_inf_tail_stmtOSU_proof;
            first [ exact A_noteGOU.note_siteGSU_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof
                  | eapply inflateInit2_siteOSU_proof.inflateInit2_siteOSU_proof;
                    first [ pending | exact StartInflateUbsan.window ] ] ].
Qed.

Lemma slot_inf_U : @AsmArmsU_20.P_20_LR_SLOT_INF rc.
Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_slot_inf_ok; first [repkit | exact ZdLawsHAU.srep_def_HA_ok | exact asm_srep_inf_mono]. Qed.

Lemma mark_U : @AsmArmsU_21.P_21_IMK rc.
Proof.
  eapply inflateMark_siteOSU_proof.inflateMark_siteOSU_proof
    with (srep_inf := SINF) (trep := TREP) (tfp := TFP) (hfp := ZtTfpSU.hfp);
    first [ exact asm_frame_s | exact asm_vm | exact slot_inf_U
          | exact BitsUbsan.mark_e | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_zstrm_ok; repkit ].
Qed.

Definition arm_21_U := @AsmArmsU_21.arm_21_U rc ClosedArmsU27.kill_U want_inf_U mark_U.

Lemma zalloc_U : @AsmArmsU_23.P_23_ZA rc.
Proof.
  exact (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof LIBU HPU asm_frame asm_vm
           ClosedArmsU2File.arena_U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_vfprintf.towrite_proof).
Qed.

Lemma icopy_U : @AsmArmsU_23.P_23_IC rc.
Proof.
  eapply icopy_call_siteSU_proof.icopy_call_siteSU_proof;
    first [ pending | exact (InflateUbsan.copy OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e) ].
Qed.

Definition arm_23_U := @AsmArmsU_23.arm_23_U rc ClosedArmsU27.kill_U want_inf_U zalloc_U icopy_U.
End InflateArms.
