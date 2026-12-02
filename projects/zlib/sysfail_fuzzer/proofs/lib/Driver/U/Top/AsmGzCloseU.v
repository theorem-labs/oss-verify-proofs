(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflInitCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzWriteDS GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg AddrUS kill_stmtSU LibRepP GzCallConcU GzOpenSU GzWriteDSU GzWriteAtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDeflCallSU RMallocE F_tramp_sys_close RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU KillSU KillSUI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2 strlen_spec_r2_proof SnprintfDynSUL SnprintfDynSUL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCloseTopWU GzCompGenU GzCompAtU GzDeflInstU GzDinitBridgeSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorSpecDSU Gz_initAt5SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0fU GzF2G8DrainU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCloseSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCloseRInstU GzCloseWInstU GzCloseDispU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
Open Scope Z_scope.

Definition str_roU (a n : Z) : Prop :=
  forall x, a <= x < a + n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.ro_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.psegsUS (Z_to_bv 64 x) = true.

#[local] Ltac numz := first [ lia | (apply Z.leb_le; vm_compute; reflexivity) ].
#[local] Ltac numconj := repeat split; numz.

 
#[local] Ltac d6lib := lazymatch goal with
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2.strlen_spec_r2_stmt] =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.strlen_spec_r2_proof.strlen_spec_r2
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rmalloc_stmt_e] =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_mallocE.rmalloc_spec_e
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.SnprintfDynSUL.SNPRINTF_DYNUL] =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.SnprintfDynSUL_proof.snprintf_dyn_proofSUL
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rfree_stmt_e] =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_freeE.rfree_spec_e
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflCallSU.gz_deflateReset_stmtU] =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzDeflInstU.inst_h_drstU
  | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzDeflCallSU.gz_deflate_stmtU] =>
      exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzDeflInstU.inst_h_deflU
  | |- _ /\ _ => numconj
  | |- _ <= _ => numz
  | |- _ < _ => numz
  end.

Section GzClose.
  Context {rc : runConstT}.

   
  Lemma d6_init : forall Di Ti, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzWriteDSU.GZINIT_DEPTH_U <= Di ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_TICKS_D <= Ti ->
      @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr.GzZrC0fU.ZINITU rc Di Ti.
  Proof.
    intros Di Ti H1 H2.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Gz_initAt5SU.zinit_at5U_ok with (str_out := str_roU).
    all: lazymatch goal with
      | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzOpenSU.gz_error_spec_sU_stmtD] =>
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzErrorSpecDSU.gz_error_spec_sU_stmtD_U; d6lib
      | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDeflInitCalleeS.dinit_gz_spec_zS_stmt] =>
          exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzDinitBridgeSU.dinit_gz_spec_zSU
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzWriteDSU.GZINIT_DEPTH_U <= _ => exact H1
      | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteDS.GZINIT_TICKS_D <= _ => exact H2
      | |- forall _ _, _ => intros ? ? _ X; exact X
      end.
  Qed.

   
  Lemma d6_comp : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr.GzZrC0fU.ZCOMPU rc 20000 8.
  Proof.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzCompGenU.zcomp_at5_generalU
      with (Di := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzWriteDSU.GZINIT_DEPTH_U) (Ti := 8) (Db := 20000) (Tb := 1).
    all: lazymatch goal with
      | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr.GzZrC0fU.ZINITU] => apply d6_init; numz
      | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzCompGenU.zcomp_body_at5U] =>
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzCompAtU.zcomp_body_at5U_inst; d6lib
      | |- _ => d6lib
      end.
  Qed.

   
  Lemma d6_zero : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr.GzZrC0fU.ZZEROU rc 20448 15.
  Proof.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr.GzF2G8DrainU.gz_zero_at5U_c'
      with (Dc := 20000) (Tc := 8) (Di := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzWriteDSU.GZINIT_DEPTH_U) (Ti := 8).
    all: lazymatch goal with
      | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr.GzZrC0fU.ZCOMPU] => exact d6_comp
      | |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr.GzZrC0fU.ZINITU] => apply d6_init; numz
      | |- _ => d6lib
      end.
  Qed.

  Lemma gzclose_read_U :
    @GzCloseSU.gzclose_r_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose_r
      GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU
      GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Proof. exact (GzCloseRInstU.gzclose_r_instU F_tramp_sys_close.tramp_sys_closeSU_spec). Qed.

  Lemma gzclose_write_U :
    @GzCloseSU.gzclose_w_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose_w GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Proof.
    eapply (GzCloseWInstU.gzclose_w_instU F_tramp_sys_close.tramp_sys_closeSU_spec 20448 15 20000 8 7).
    - numconj.
    - exact d6_zero.
    - exact d6_comp.
    - eapply GzCompAtU.zcomp_at5U_bufs_c; d6lib.
  Qed.

  Lemma gzclose_U :
    @GzCloseSU.gzclose_spec_sU_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Proof. exact (GzCloseDispU.gzclose_dispU gzclose_read_U gzclose_write_U). Qed.

  Lemma kill_U : kill_stmtSU.KILL_SU_stmt KD KI KG LIBU HPU 20480.
  Proof. exact (KillSUI.KILL_SU_PI gzclose_U). Qed.
End GzClose.
