(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReport Require Combined.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceIshzSAU AInstanceFSAU AciLocaleSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCaseStmtSAU GzErrorCaseABSAU GlobalShadowAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Frame PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU DAUSImg AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCaseFreeSAU GzErrorNullKitSAU.
Local Open Scope Z_scope.

Section Error.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation native f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv) (GzCallInstSAU.gzc_aclientA AI) resv (fun _ _ => True)
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzStackDepthsSA.GZERROR_STACK_SA AciLocaleSAU.LOCP_SAU).
  Local Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac runtime := first [exact AInstanceIshzSAU.AI_SA_free_ishz |exact GlobalShadowAU.gs_frame_AI_SA |solve [region] |solve [split; region]].

  Local Ltac law :=
    first [exact GzRepsCKeepAU.gz_defrepCA_keepA |exact GzRepsCKeepAU.gz_infrepCA_keepA
      |exact (GzCallInstSAU.gzc_apres_of_presA AI)
      |solve [intros layout ok; apply (ArmStmtSAU.atraces_inA layout _ ok); unfold ArmStmtSAU.ATRACES_A; repeat first [left; reflexivity | right]]
      |solve [apply Z.leb_le; reflexivity]
      |lazymatch goal with
       | |- context [GzCallAU.GZA_AHEAP_BELOW] => eapply GzCallInstSAU.gzc_aheap_below_lawA; try runtime
       | |- context [GzCallAU.GZA_AHEAP_FP] => eapply GzCallInstSAU.gzc_aheap_fp_lawA; try runtime
       | |- context [GzCallAU.GZA_AHEAP_WR] => eapply GzCallInstSAU.gzc_aheap_wrA; try runtime
       | |- context [GzCallAU.GZA_APRES_DROP] => eapply GzCallInstSAU.gzc_apres_dropA; try runtime
       | |- context [GzCallAU.GZA_APRES_MONO] => eapply GzCallInstSAU.gzc_apres_monoA; try runtime
       | |- context [GzCallAU.GZA_APRES_TRANS] => eapply GzCallInstSAU.gzc_apres_transA; try runtime
       | |- context [GzCallAU.GZA_APRES_WR] => eapply GzCallInstSAU.gzc_apres_wr_lawA; try runtime
       | |- context [GzCallAU.GZA_ERRNO_CELL] => eapply GzCallInstSAU.gzc_errno_cell_lawA; try runtime
       | |- context [GzCallAU.GZA_ERRNO_KEEP] => eapply GzCallInstSAU.gzc_errno_keepA; try runtime
       | |- context [GzCallAU.GZA_ERRNO_WR] => eapply GzCallInstSAU.gzc_errno_wrA; try runtime
       | |- context [GzCallAU.GZA_GLOB_KEEP] => eapply GzCallInstSAU.gzc_glob_keepA; try runtime
       | |- context [GzCallAU.GZA_GLOB_WR] => eapply GzCallInstSAU.gzc_glob_wrA; try runtime
       | |- context [GzCallAU.GZA_RAUXV_KEEP] => eapply GzCallInstSAU.gzc_rauxv_keepA; try runtime
       | |- context [GzCallAU.GZA_RAUXV_WR] => eapply GzCallInstSAU.gzc_rauxv_wrA; try runtime
       | |- context [GzCallAU.GZA_RT_HEAP] => eapply GzCallInstSAU.gzc_rt_heapA; try runtime
       | |- context [GzCallAU.GZA_RT_SHBASE] => eapply GzCallInstSAU.gzc_rt_shbase_lawA; try runtime
       | |- context [GzCallAU.GZA_RT_WR] => eapply GzCallInstSAU.gzc_rt_wrA; try runtime
       | |- context [GzCallAU.GZA_SCHED_BLOCKS] => eapply GzCallInstSAU.gzc_sched_blocksA; try runtime
       | |- context [GzCallAU.GZA_SCHED_KEEP] => eapply GzCallInstSAU.gzc_sched_keepA; try runtime
       | |- context [GzCallAU.GZA_SCHED_WR] => eapply GzCallInstSAU.gzc_sched_wrA; try runtime
       | |- context [GzCallAU.GZA_STKSH_KEEP] => eapply GzCallInstSAU.gzc_stksh_keepA; try runtime
       | |- context [GzCallAU.GZA_STKSH_WR] => eapply GzCallInstSAU.gzc_stksh_wrA; try runtime
       | |- context [GzCallAU.GZA_SYS_KEEP] => eapply GzCallInstSAU.gzc_sys_keepA; try runtime
       | |- context [GzCallAU.GZA_SYS_PRE] => eapply GzCallInstSAU.gzc_sys_pre_lawA; try runtime
       | |- context [GzCallAU.GZA_SYS_WR] => eapply GzCallInstSAU.gzc_sys_wrA; try runtime
       end].

  Local Lemma without_message : native (@GzErrorCaseStmtSAU.gzerr_caseA_stmtA rc).
  Proof. apply GzErrorCaseABSAU.gzerr_caseA_pfA; law. Qed.
  Local Lemma with_message : native (@GzErrorCaseStmtSAU.gzerr_caseB_stmtA rc).
  Proof. apply GzErrorCaseABSAU.gzerr_caseB_pfA; law. Qed.

  Lemma clear_machine : native (@GzErrorCaseStmtSAU.gzerr_case_stmtA rc)
    (fun _ err msg _ => err = ZIface.Z_MEM_ERROR \/ msg = None).
  Proof.
    intros until B. intros clear. destruct (GzStateS.gz_msg g) as [|b sm] eqn:old.
    - apply without_message. exact (conj old clear).
    - apply with_message. split; [exists b,sm;exact old |exact clear].
  Qed.

  Definition clear_contract :=
    GzipReport.Combined.lift resv (fun _ err msg _ => err = ZIface.Z_MEM_ERROR \/ msg = None) clear_machine.
  Lemma clear_or_memory_error : native (@GzErrorCaseStmtSAU.gzerr_case_stmtA rc)
    (fun _ err msg _ => err = ZIface.Z_MEM_ERROR \/ msg = None).
  Proof.
    exact (GzipReport.Combined.lower resv _ clear_contract).
  Qed.

  Theorem error : native (@GzErrorCaseStmtSAU.gzerr_case_stmtA rc) (fun _ err _ _ => err = ZIface.Z_MEM_ERROR).
  Proof. intros until B. intro oom. apply clear_or_memory_error. now left. Qed.

  Theorem no_message : native (@GzErrorCaseStmtSAU.gzerr_case_stmtA rc) (fun _ _ msg _ => msg = None).
  Proof. intros until B. intro empty. apply clear_or_memory_error. now right. Qed.
  #[local] Abbreviation cpre := (@GzOpenSAU.cpreA rc (AMalloc_iface.AHEAP AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
  GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).

  Definition released sp tp fc L RNG LB LBL FK lo B p g m d b :=
    GzErrorCaseFreeSAU.release_effects AI (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA
      GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
      GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
      GzStackDepthsSA.GZERROR_STACK_SA sp tp fc L RNG LB LBL FK lo B p g m d b.
  Lemma release_at_join
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      F fc L RNG m st d LB LBL FK p g actual lo B b :
    gz_msg_freed g = Some b -> bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = actual -> bv_unsigned text <= ATOP ->
    GzOpenSAU.repA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
    cpre GzStackDepthsSA.GZERROR_STACK_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    ImplA.implMDA RNG (GzOpenSAU.gz_error_zA resv g (gz_err g) None d) st
      (GzErrorCaseFreeSAU.cleared_at_join ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 text F fc lo p actual
        (fun r st' R m' => r = (GzErrorNullKitSAU.gzerr_nullA g (gz_err g), DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))
          /\ released sp tp fc L RNG LB LBL FK lo B p g m d b (fst r) st' R m'))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom DAUSImg.psegsAUS)).
  Proof.
    intros old a0p positive a1e pointer rep owned pre.
    assert (range : gz_s32 (gz_err g)).
    { pose proof rep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & p1 & p2 & z1 & z2 &
        _ & _ & _ & _ & _ & _ & ranges & _). unfold gz_ranges in ranges. tauto. }
    eapply GzErrorCaseFreeSAU.gecf_until with (cut:=true) (actual:=actual) (AI:=AI);
      first [eassumption|exact I|left; reflexivity|reflexivity|law].
  Qed.
End Error.
