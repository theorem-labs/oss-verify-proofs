(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsGenS48 KeepGzMiscS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP GzRepsC GzCallConcP GzPrintfSw GzRocDS GzReadFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepLawsP ZtTfpS A_noteGO GzRclientSplitP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require hget0_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzPrintfSwPf GzVprintfTopP GzCompInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A48_proof.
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

Section ArmsP48.
  Context {rc : runConstT}.

   
  Lemma gzprintf_instP : forall F LA,
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzPrintfSw.gzprintf_stmtS rc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_psegs
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_SYS_B
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_str_out F LA)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZERROR_STACK_INST_P.
  Proof.
    intros F LA.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzPrintfSwPf.gzprintf_proofS.
    all: first
      [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_frame
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rheap_below
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_stk
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_frame
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_frame
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_below
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro_frame
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompInstP.inst_tls_below
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzRpresLawsP.gz_tls_belowP
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_trans
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_weaken
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres_client
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient_above
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rclient_mono
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzRclientSplitP.gz_rclient_splitP
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_defrepC_heap_frame
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_infrepC_heap_frame
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadFrameP.gz_rhinvC_frame
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVprintfTopP.gzvprintf_stmtP_top F LA) ].
  Qed.

   
  Lemma arm48_stmt_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_A48.S_A48_stmt ZS KD KI KG SD SI SG SF LIBP HPP.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A48_proof.S_A48_proof rc ZS KD KI KG SD SI SG SF LIBP HPP).
    all: first
      [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS48.z_stepS_fin_48 SCP)
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzMiscS.bud_keep_gz48S SCP SD SI SG SF)
      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzMiscS.blk_keep_gz48S SCP SD SI SG SF)
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hget0_siteS_proof.hget0_siteS_proof
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof
      | exact gzprintf_instP
      | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok
      | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_s_ok
      | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok
      | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok
      | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok
      | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok
      | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_gz_ok
      | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok
      | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok
      | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_arena_ok
      | reflexivity ].
  Qed.
End ArmsP48.
