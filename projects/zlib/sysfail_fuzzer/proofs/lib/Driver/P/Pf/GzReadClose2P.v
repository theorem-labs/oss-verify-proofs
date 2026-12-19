(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDecompress Require Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipStage Require Spec Plain.
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzReadPW2 GzReadPW2C GzRocDS AddrPS GzWriteDS
  RF_mallocE RF_freeE F_tramp_sys_read GzDcC GzDcT GzDcTC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiInflZcPEQ ZiInflZcPEQWM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHookAgreeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP GzReadCloseP GzErrorSpecDP GzFetchInstP GzAvailInstP.
Open Scope Z_scope.

Section Close2.
  Context {rc : runConstT}.

   
  Hypothesis H_LOOK : GzipStage.Plain.stages GzipStage.Spec.Inspect.

   
  Lemma avail_hyp_P :
    GzReadPW2C.gz_avail_stmtPW2 (rc:=rc) GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B
      GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep
      GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_avail
      GzRocDS.GZAVAIL_DEPTH_P.
  Proof using. exact (@GzAvailInstP.gz_avail_instP rc). Qed.

   
  Local Ltac gzerr_dc :=
    exact (@GzErrorSpecDP.gz_error_spec_s_stmtD_P rc strlen_spec_r2_proof.strlen_spec_r2 (@RF_mallocE.rmalloc_spec_e rc)
             SnprintfDynSL_proof.snprintf_dyn_proofSL (@RF_freeE.rfree_spec_e rc) (fun _ _ => True)
             GzWriteDS.GZERROR_DEPTH_P ltac:(apply Z.leb_le; vm_compute; reflexivity)).
  Local Ltac depth := first [ split; apply Z.leb_le; vm_compute; reflexivity | apply Z.leb_le; vm_compute; reflexivity ].
   
  Local Ltac inflrun := unfold GzDcC.INFLRUN_stmt; exact (ZHookAgreeS.inflrun _).

   
  Lemma dout_hyp_P_machine :
    @GzReadPW2C.gz_decomp_out_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gz_decomp GzRocDS.GZDECOMP_DEPTH_P.
  Proof using.
    eapply (@GzDcTC.gz_decomp_out_topP rc GzRocDS.GZDECOMP_DEPTH_P GzWriteDS.GZERROR_DEPTH_P GzRocDS.GZAVAIL_DEPTH_P).
    all: first [ exact avail_hyp_P | exact ZiInflZcPEQ.dinf0_zcPEQ | inflrun | gzerr_dc | depth ].
  Qed.

  Definition dout_hyp_P_contract := GzipDecompress.Plain.lift_buffer dout_hyp_P_machine.
  Definition dout_hyp_P := GzipDecompress.Plain.lower_buffer dout_hyp_P_contract.

   
  Lemma decu_hyp_P_machine : GzReadLoopInvP.DECU_HYP (rc:=rc).
  Proof using.
    unfold GzReadLoopInvP.DECU_HYP.
    eapply (@GzDcT.gz_decomp_user_topP rc GzRocDS.GZDECOMP_DEPTH_P GzWriteDS.GZERROR_DEPTH_P GzRocDS.GZAVAIL_DEPTH_P).
    all: first [ exact avail_hyp_P | exact ZiInflZcPEQWM.dinf0_zcPEQW | inflrun | gzerr_dc | depth ].
  Qed.

  Definition decu_hyp_P_contract := GzipDecompress.Plain.lift_caller decu_hyp_P_machine.
  Definition decu_hyp_P := GzipDecompress.Plain.lower_caller decu_hyp_P_contract.

   
  Lemma fetch_hyp_P : GzReadLoopInvP.FETCH_HYP (rc:=rc).
  Proof using H_LOOK.
    exact (GzFetchInstP.gz_fetch_instP H_LOOK dout_hyp_P F_tramp_sys_read.tramp_sys_read_spec).
  Qed.

  Theorem gz_read_PH :
    @GzReadPW2.gz_read_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
      GzRepsC.gz_infrepC AddrPS.f_gz_read GzRocDS.GZREAD_DEPTH_P.
  Proof using H_LOOK.
    exact (GzReadCloseP.gz_read_PG fetch_hyp_P decu_hyp_P).
  Qed.
End Close2.
