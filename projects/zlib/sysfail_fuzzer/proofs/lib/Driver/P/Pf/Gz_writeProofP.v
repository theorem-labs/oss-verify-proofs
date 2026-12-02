(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallConcP GzRepsC GzWriteDS GzWriteSc GzOpenS GzCompAtCP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Gz_writeIfaceP Gz_writeHeadP Gz_writeBufP Gz_writeDirP GzwriteProofP.
Open Scope Z_scope.

Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Section Gz_writeProofP.
  Context {rc : runConstT}.
  Hypothesis HINIT : @GzWriteDS.gz_init_stmtD rc CC.gzc_psegs CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Hypothesis HZERO : @GzWriteDS.gz_zero_stmtD rc CC.gzc_psegs CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Hypothesis HCOMP : @GzCompAtCP.zcomp_at5_c rc GzWriteDS.GZCOMP_DEPTH_P GzWriteDS.GZCOMP_TICKS_D.

   
  Theorem gz_write_proofP :
    @GzWriteSc.gz_write_stmtPc rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC.
  Proof using HINIT HZERO HCOMP.
    exact (Gz_writeHeadP.gz_write_headP HINIT HZERO (Gz_writeBufP.gz_write_bufP HCOMP) (Gz_writeDirP.gz_write_dirP HCOMP)).
  Qed.

  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZE : @GzOpenS.gz_error_spec_s_stmtD rc CC.gzc_psegs CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                     CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok str_out CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient
                     AddrPS.f_gz_error CC.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P.

   
  Theorem gzwrite_proofPc :
    @GzWriteSc.gzwrite_stmtPc rc CC.gzc_psegs CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap
      CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.
  Proof using HINIT HZERO HCOMP str_out GZ_STR_OUT_RO GZE.
    exact (GzwriteProofP.gzwrite_proofP str_out GZ_STR_OUT_RO GZE gz_write_proofP).
  Qed.
End Gz_writeProofP.
