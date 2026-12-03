(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require KeepGzWrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS LibRepP GzRepsC DPSImg AddrPS SchedRepS GzWriteSc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface RMallocTree RMallocRep stage_siteS_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepLawsP ZtTfpS PSpPres A_noteGO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_vfprintf GzqLeafPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require hget0_siteS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A44_proof.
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

Section ArmsP44.
  Context {rc : runConstT}.
   
  Hypothesis GZW : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteSc.gzwrite_stmtPc rc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr DR IR RH.

  Lemma arm_44_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 44%N.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.S_A44_proof.S_A44_proof_lemma rc ZS KD KI KG SD SI SG SF DR IR RH
              LIBP HPP).
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_nz_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_some_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_refile_gz_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_ztinv_ok.
    - law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.A_noteGO.note_siteGS_proof.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.hget0_siteS_proof.hget0_siteS_proof.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.stage_siteS_io_proof.stage_siteS_io_gen;
        [ law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_frame_s_ok
        | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_vm_ok
        | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_bytes_ok
        | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_kinds_ok
        | law1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_hp_none_ok ].
    - reflexivity.
    - exact GZW.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzqLeafPf.gzerror_stmtPS_proof.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzWrS.bud_keep_44S SCP SD SI SG SF).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.KeepGzWrS.blk_keep_44S SCP SD SI SG SF).
  Qed.
End ArmsP44.
