(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallConcP GzRepsC GzOpenWrapSB GzRheapApartP GzRocDS RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sys_open F_tramp_sys_fcntl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRheapAl16P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCalleeFP GzOpenWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
Open Scope Z_scope.

Section GzOpenTop.
  Context {rc : runConstT}.

   
  Theorem gzopen_spec_s_Ptop : forall (F : actxS) (LA : list block),
      @GzOpenWrapSB.gzopen_spec_s_stmtB rc GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
        GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
        (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
        GzCallConcP.gzc_bmap OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC GzRocDS.GZOPEN_DEPTH_P.
  Proof.
    intros F LA.
    assert (HD : Z.le 8272 GzRocDS.GZOPEN_DEPTH_P).
    { change (Z.le (Z.add GzRocDS.GZOPEN_FRAME_P RMalloc_iface.RMALLOC_STACK) GzRocDS.GZOPEN_DEPTH_P).
      exact (proj1 (proj2 GzRocDS.gz_open_depth_instP)). }
    exact (@GzOpenWrapSB.gzopen_of_gz_openB rc GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
             GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
             (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
             GzCallConcP.gzc_bmap OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC GzRocDS.GZOPEN_DEPTH_P
             (@GzOpenWalkP.gz_open_walkP_conc rc (GzCallConcP.gzc_str_out F LA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
                GzRocDS.GZOPEN_DEPTH_P HD GzCalleeFP.malloc_spec_zSPF GzCalleeFP.free_spec_zSPF GzRheapAl16P.gz_rheap_al16P
                GzRheapApartP.gz_rheap_imgP F_tramp_sys_open.tramp_sys_open_spec F_tramp_sys_fcntl.tramp_sys_fcntl_spec)).
  Qed.
End GzOpenTop.
