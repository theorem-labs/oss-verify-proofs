(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzCalleeFS GzBmapHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RMalloc_iface GzCallP GzDpostSeqP GzCallConcP GzRepsC
  GzOpenSB GzDopenS GzRheapSsp GzRheapApartP GzBmapLawsInstP GzCstoreP GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP GzRclientSplitP GzGrantInst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_snprintf GzCalleeFP GzDopenPfP.
Open Scope Z_scope.

 
Definition GZDOPEN_STACK_P : Z := 8304.

Section GzDopenConc.
  Context {rc : runConstT}.
   
  Hypothesis HOPEN : forall so : Z -> Z -> Prop,
    @GzOpenSB.gz_open_spec_s_stmtB rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok so GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient AddrPS.f_gz_open
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC 8272.

  Theorem gzdopen_spec_s_P : forall F LA,
    @GzDopenS.gzdopen_spec_s_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzdopen
      GZDOPEN_STACK_P.
  Proof using HOPEN.
    intros F LA.
    eapply GzDopenPfP.gzdopen_walkP.
    all: try first
      [ exact GzCallConcP.gzc_rheap_frame | exact GzCallConcP.gzc_rheap_below | exact GzCallConcP.gzc_rauxv_frame
      | exact GzCallConcP.gzc_sched_frame | exact GzCallConcP.gzc_sched_below | exact GzCallConcP.gzc_rpres_stk
      | exact LibBlkMap.bmap_In | exact GzCallConcP.gzc_prelro_frame | exact GzRpresLawsP.gz_tls_belowP
      | exact GzCallConcP.gzc_rpres_client | exact GzCallConcP.gzc_rclient_above | exact GzCallConcP.gzc_rpres_trans
      | exact GzCallConcP.gzc_rpres_weaken | exact GzCallConcP.gzc_rheap_hstore | exact GzCallConcP.gzc_rauxv_hstore
      | exact GzCallConcP.gzc_rpres_x | exact GzCallConcP.gzc_heap_apart_xsys | exact GzCallConcP.gzc_tsys_below
      | exact GzCalleeFP.malloc_spec_zSPF | exact GzCalleeFP.free_spec_zSPF | exact HOPEN
      | exact GzRheapSsp.gz_rheap_sspP | exact GzRheapApartP.gz_rheap_imgP | exact GzCallConcP.gzc_rheap_pos
      | exact GzCallConcP.gzc_rheap_disj | exact GzRpresLawsP.gz_rheap_tls_P | exact GzBmapLawsInstP.rheap_nodup_P
      | exact GzCallConcP.gzc_prelro_rpres | exact GzCallConcP.gzc_tls_client | exact GzCallConcP.gzc_rclient_mono
      | exact GzRclientSplitP.gz_rclient_splitP | exact GzCstoreP.gz_rclient_blkP | exact GzCallConcP.gzc_rpres_list
      | exact GzRpresFreshP.gz_rpres_restrictP | exact GzRpresFreshP.gz_rclient_freshP | exact GzCallConcP.gzc_bmap_keep
      | exact GzBmapHead.gz_bmap_head_bmap | exact GzGrantInst.gz_grant_unkeptP ].
    all: cbv [GZDOPEN_STACK_P OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RMALLOC_STACK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RFREE_STACK
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_snprintf.SNP_DEPTH]; lia.
  Qed.
End GzDopenConc.
