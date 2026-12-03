(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sys_lseek ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU RewindSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzLocpinXsysTopAU GzCloseRInstAU RewindNativeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.

Import ListNotations.
Local Open Scope Z_scope.

Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCloseCallee2SAU GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzFreeInstAU GzErrNullAU RewindMachineAU.
Section Clear.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA AciLocaleSAU.LOCP_SAU RtCellsA.rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  Lemma error T : 0<=T ->
    (@GzCloseCallee2SAU.gz_error_null_at_zSAU_stmt rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L=>AMalloc_iface.aresv_ok L resv) resv (80+ABase.AFREE_STACK) T).
  Proof.
    intros HT.
    assert (ROW:forall L, ArmStmtSAU.atraces_okA L -> In [ABase.AFREE_PC;AddrAUS.f_gz_error+0x90] (ABase.al_U L)).
    { intros L ok. apply (ArmStmtSAU.atraces_inA L _ ok); unfold ArmStmtSAU.ATRACES_A; repeat first [left;reflexivity | right]. }
    pose proof (@GzFreeInstAU.gz_free_spec_instA rc AI resv ArmStmtSAU.atraces_okA
      (fun L=>AMalloc_iface.aresv_ok L resv) ltac:(RewindMachineAU.law) ltac:(RewindMachineAU.law)
      ltac:(RewindMachineAU.law) ltac:(RewindMachineAU.law) ltac:(RewindMachineAU.law)) as HFREE.
    exact (@GzErrNullAU.gz_error_null_at_zSAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
                GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
                GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA
                GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA
                GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) resv ABase.AFREE_STACK (80 + ABase.AFREE_STACK)
                ltac:(eapply GzCallInstSAU.gzc_pre_frameA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_sys_pre_lawA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_errno_cell_lawA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_aheap_below_lawA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_aheap_fp_lawA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_rt_shbase_lawA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_aheap_wrA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_rauxv_wrA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_sched_wrA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_sys_wrA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_errno_wrA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_rt_wrA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_glob_wrA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_stksh_wrA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_apres_wr_lawA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_apres_transA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_apres_monoA; RewindMachineAU.law)
                ROW HFREE ltac:(lia) (GzCallInstSAU.gzc_aclientA AI)
                ltac:(eapply GzCallInstSAU.gzc_sys_pushA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_errno_pushA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_apres_clientA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_aclient_aboveA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_xsys_belowA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_aclient_heapA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_aheap_off_xsysA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_aclient_stkshA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_xsys_off_stkshA; RewindMachineAU.law)
                ltac:(eapply GzCallInstSAU.gzc_aheap_off_shadowA; RewindMachineAU.law)
                ltac:(intros L L' RNG RNG' s s' LBs LBs' m m' k x H1 H2 I1 I2 Hx; destruct k as [[p A] n];
                      exact (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG s LBs m L' RNG' s' LBs' m' p A n x H1 H2 I1 I2 Hx))
                ltac:(vm_compute;reflexivity)
                ltac:(apply (GzCallInstSAU.gzc_aheap_posA AI AciLocaleSAU.LOCP_SAU);vm_compute;split;discriminate) T HT).
  Qed.
End Clear.
