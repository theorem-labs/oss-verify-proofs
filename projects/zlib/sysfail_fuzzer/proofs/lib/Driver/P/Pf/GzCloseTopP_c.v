(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCloseS GzCallConcP GzRepsC GzWriteDS GzZrPrem GzZrPremF
  F_tramp_sys_close.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseTopP_d3 GzCloseWInstP_d1 GzCompAtPBind GzCompBridgeP.
Open Scope Z_scope.

Section GzCloseTopC.
  Context {rc : runConstT}.

  Lemma gzc_init_depth_c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_DEPTH_P = 16400.
  Proof. vm_compute. reflexivity. Qed.

  Lemma gzc_init_ticks_c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_TICKS_D = 8.
  Proof. vm_compute. reflexivity. Qed.

  Lemma gzc_stack_c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S = 20480.
  Proof. vm_compute. reflexivity. Qed.

  Lemma gzc_ticks_c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S = 15.
  Proof. vm_compute. reflexivity. Qed.

   
  Theorem gzclose_top_c :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt rc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_psegs
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_SYS_B
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC.
  Proof.
    pose proof gzc_init_depth_c as DI. pose proof gzc_init_ticks_c as TI.
    pose proof gzc_stack_c as DS. pose proof gzc_ticks_c as TS.
    exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseTopP_d3.gzclose_top_d3 rc 16576 8 16576 1
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_DEPTH_P
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_TICKS_D 20448 15
             (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompAtPBind.zcomp_at5_P_ge rc 16576 8 ltac:(lia) ltac:(lia))
             (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompBridgeP.zcomp_at5_bufs_ok rc 16576 1 ltac:(lia) ltac:(lia))
             (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompAtPBind.zinit_at5_P_closed rc)
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzZrPremF.f2g8
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzZrPrem.want8
             ltac:(rewrite DI, TI; lia) ltac:(rewrite DS, TS; lia) ltac:(rewrite DS, TS; lia)).
  Qed.

   
  Theorem gzclose_w_inst_c :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_w_spec_s_stmt rc
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_psegs
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_SYS_B
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose_w
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_lbl_rel
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_rep
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_sched_fp
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_rauxv_ok
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_RATP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_prelro0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.gzc_bmap
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC.
  Proof.
    pose proof gzc_init_depth_c as DI. pose proof gzc_init_ticks_c as TI.
    pose proof gzc_stack_c as DS. pose proof gzc_ticks_c as TS.
    exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCloseWInstP_d1.gzclose_w_inst_d1 rc
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.F_tramp_sys_close.tramp_sys_close_spec 16576 8 16576 1
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_DEPTH_P
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_TICKS_D 20448 15
             (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompAtPBind.zcomp_at5_P_ge rc 16576 8 ltac:(lia) ltac:(lia))
             (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompBridgeP.zcomp_at5_bufs_ok rc 16576 1 ltac:(lia) ltac:(lia))
             (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompAtPBind.zinit_at5_P_closed rc)
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzZrPremF.f2g8
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzZrPrem.want8
             ltac:(rewrite DI, TI; lia) ltac:(rewrite DS, TS; lia) ltac:(rewrite DS, TS; lia)).
  Qed.
End GzCloseTopC.
