(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPutRun GzPutRunPf GzCompRunPf GzWritePf GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require KeepGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS LibRepP GzRepsC GzCallConcP GzPutStmtPS GzWriteDS GzqStmtPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepLawsP ZtTfpS A_noteGO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require hget0_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_vfprintf GzqLeafPf S_A46_proof.
Open Scope Z_scope.

 
#[local] Ltac repkit := first
  [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLawsP.srep_def_HA_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_map_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiLawsP.srep_inf_HA_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_frame_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_fp_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_arena_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_cells_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_begin_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepLawsP.trep_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.tfp_t_ok
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtTfpS.hfp_tfp_ok ].
 
#[local] Ltac law1 X := first [ exact X | (hnf; intros; eapply X; first [eassumption | repkit])
                              | (eapply X; first [eassumption | repkit]) ].

 
Lemma asm_d46_le : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzPutStmtPS.GZPUTC_STACK_S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.ARM_STACK_S.
Proof. split; vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.

Section ArmsP46.
  Context {rc : runConstT}.
   
  Hypothesis H_GZPUTC : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzPutStmtPS.gzputc_stmtPS rc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P.

   
  Lemma arm_46_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 46%N.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A46_proof.S_A46_proof rc ZS KD KI KG SD SI SG SF LIBP HPP)
      with (GZERROR_STACK_S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZERROR_DEPTH_P).
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_gz_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
    - reflexivity.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.bud_keep_gzS SCP SD SI SG SF 46%N eq_refl).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzS.blk_keep_gzS SCP SD SI SG SF 46%N eq_refl).
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hget0_siteS_proof.hget0_siteS_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzerror_stmtPS_proof.
    - exact H_GZPUTC.
    - exact asm_d46_le.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPutRunPf.gzputc_run
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine_pb
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.gz_write_run_pb
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRunPf.gz_write_lfr).
  Qed.
End ArmsP46.
