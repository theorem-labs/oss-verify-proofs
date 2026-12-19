(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReport Require Asan.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallA GzCallInstSA GzStackDepthsSA GzRepsCA GzRepsCKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AciLocaleSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseStmtSA GzErrorCaseABSA GlobalShadowA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Frame PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA DASImg AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorCaseFreeSA GzErrorNullKitSA.
Local Open Scope Z_scope.

Section Error.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation native f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv) (GzCallInstSA.gzc_aclientA AI) resv (fun _ _ => True)
    GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzStackDepthsSA.GZERROR_STACK_SA AciLocaleSA.LOCP_SA).
  Local Ltac region := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac runtime := first [exact AInstanceFSA.AI_SA_tp16 |exact GlobalShadowA.gs_frame_AI_SA |solve [region] |solve [split; region]].

  Local Ltac law :=
    first [exact GzRepsCKeepA.gz_defrepCA_keepA |exact GzRepsCKeepA.gz_infrepCA_keepA
      |exact (GzCallInstSA.gzc_apres_of_presA AI)
      |solve [intros layout ok; apply (ArmStmtSA.atraces_inA layout _ ok); unfold ArmStmtSA.ATRACES_A; repeat first [left; reflexivity | right]]
      |solve [apply Z.leb_le; reflexivity]
      |lazymatch goal with
       | |- context [GzCallA.GZA_AHEAP_BELOW] => eapply GzCallInstSA.gzc_aheap_below_lawA; try runtime
       | |- context [GzCallA.GZA_AHEAP_FP] => eapply GzCallInstSA.gzc_aheap_fp_lawA; try runtime
       | |- context [GzCallA.GZA_AHEAP_WR] => eapply GzCallInstSA.gzc_aheap_wrA; try runtime
       | |- context [GzCallA.GZA_APRES_DROP] => eapply GzCallInstSA.gzc_apres_dropA; try runtime
       | |- context [GzCallA.GZA_APRES_MONO] => eapply GzCallInstSA.gzc_apres_monoA; try runtime
       | |- context [GzCallA.GZA_APRES_TRANS] => eapply GzCallInstSA.gzc_apres_transA; try runtime
       | |- context [GzCallA.GZA_APRES_WR] => eapply GzCallInstSA.gzc_apres_wr_lawA; try runtime
       | |- context [GzCallA.GZA_ERRNO_CELL] => eapply GzCallInstSA.gzc_errno_cell_lawA; try runtime
       | |- context [GzCallA.GZA_ERRNO_KEEP] => eapply GzCallInstSA.gzc_errno_keepA; try runtime
       | |- context [GzCallA.GZA_ERRNO_WR] => eapply GzCallInstSA.gzc_errno_wrA; try runtime
       | |- context [GzCallA.GZA_GLOB_KEEP] => eapply GzCallInstSA.gzc_glob_keepA; try runtime
       | |- context [GzCallA.GZA_GLOB_WR] => eapply GzCallInstSA.gzc_glob_wrA; try runtime
       | |- context [GzCallA.GZA_RAUXV_KEEP] => eapply GzCallInstSA.gzc_rauxv_keepA; try runtime
       | |- context [GzCallA.GZA_RAUXV_WR] => eapply GzCallInstSA.gzc_rauxv_wrA; try runtime
       | |- context [GzCallA.GZA_RT_HEAP] => eapply GzCallInstSA.gzc_rt_heapA; try runtime
       | |- context [GzCallA.GZA_RT_SHBASE] => eapply GzCallInstSA.gzc_rt_shbase_lawA; try runtime
       | |- context [GzCallA.GZA_RT_WR] => eapply GzCallInstSA.gzc_rt_wrA; try runtime
       | |- context [GzCallA.GZA_SCHED_BLOCKS] => eapply GzCallInstSA.gzc_sched_blocksA; try runtime
       | |- context [GzCallA.GZA_SCHED_KEEP] => eapply GzCallInstSA.gzc_sched_keepA; try runtime
       | |- context [GzCallA.GZA_SCHED_WR] => eapply GzCallInstSA.gzc_sched_wrA; try runtime
       | |- context [GzCallA.GZA_STKSH_KEEP] => eapply GzCallInstSA.gzc_stksh_keepA; try runtime
       | |- context [GzCallA.GZA_STKSH_WR] => eapply GzCallInstSA.gzc_stksh_wrA; try runtime
       | |- context [GzCallA.GZA_SYS_KEEP] => eapply GzCallInstSA.gzc_sys_keepA; try runtime
       | |- context [GzCallA.GZA_SYS_PRE] => eapply GzCallInstSA.gzc_sys_pre_lawA; try runtime
       | |- context [GzCallA.GZA_SYS_WR] => eapply GzCallInstSA.gzc_sys_wrA; try runtime
       end].

  Local Lemma without_message : native (@GzErrorCaseStmtSA.gzerr_caseA_stmtA rc).
  Proof. apply GzErrorCaseABSA.gzerr_caseA_pfA; law. Qed.
  Local Lemma with_message : native (@GzErrorCaseStmtSA.gzerr_caseB_stmtA rc).
  Proof. apply GzErrorCaseABSA.gzerr_caseB_pfA; law. Qed.

  Lemma clear_machine : native (@GzErrorCaseStmtSA.gzerr_case_stmtA rc)
    (fun _ err msg _ => err = ZIface.Z_MEM_ERROR \/ msg = None).
  Proof.
    intros until B. intros clear. destruct (GzStateS.gz_msg g) as [|b sm] eqn:old.
    - apply without_message. exact (conj old clear).
    - apply with_message. split; [exists b,sm;exact old |exact clear].
  Qed.

  Definition clear_contract :=
    GzipReport.Asan.lift resv (fun _ err msg _ => err = ZIface.Z_MEM_ERROR \/ msg = None) clear_machine.
  Lemma clear_or_memory_error : native (@GzErrorCaseStmtSA.gzerr_case_stmtA rc)
    (fun _ err msg _ => err = ZIface.Z_MEM_ERROR \/ msg = None).
  Proof.
    exact (GzipReport.Asan.lower resv _ clear_contract).
  Qed.

  Theorem error : native (@GzErrorCaseStmtSA.gzerr_case_stmtA rc) (fun _ err _ _ => err = ZIface.Z_MEM_ERROR).
  Proof. intros until B. intro oom. apply clear_or_memory_error. now left. Qed.

  Theorem no_message : native (@GzErrorCaseStmtSA.gzerr_case_stmtA rc) (fun _ _ msg _ => msg = None).
  Proof. intros until B. intro empty. apply clear_or_memory_error. now right. Qed.
  #[local] Abbreviation cpre := (@GzOpenSA.cpreA rc (AMalloc_iface.AHEAP AI)
  GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
  GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).

  Definition released sp tp fc L RNG LB LBL FK lo B p g m d b :=
    GzErrorCaseFreeSA.release_effects AI (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA
      GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA
      GzStackDepthsSA.GZERROR_STACK_SA sp tp fc L RNG LB LBL FK lo B p g m d b.
  Lemma release_at_join
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      F fc L RNG m st d LB LBL FK p g actual lo B b :
    gz_msg_freed g = Some b -> bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = actual -> bv_unsigned text <= ATOP ->
    GzOpenSA.repA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
    cpre GzStackDepthsSA.GZERROR_STACK_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    ImplA.implMDA RNG (GzOpenSA.gz_error_zA resv g (gz_err g) None d) st
      (GzErrorCaseFreeSA.cleared_at_join ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 text F fc lo p actual
        (fun r st' R m' => r = (GzErrorNullKitSA.gzerr_nullA g (gz_err g), DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))
          /\ released sp tp fc L RNG LB LBL FK lo B p g m d b (fst r) st' R m'))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 text a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_gz_error) fc None m (seg_rom DASImg.psegsAS)).
  Proof.
    intros old a0p positive a1e pointer rep owned pre.
    assert (range : gz_s32 (gz_err g)).
    { pose proof rep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & p1 & p2 & z1 & z2 &
        _ & _ & _ & _ & _ & _ & ranges & _). unfold gz_ranges in ranges. tauto. }
    eapply GzErrorCaseFreeSA.gecf_until with (cut:=true) (actual:=actual) (AI:=AI);
      first [eassumption|exact I|left; reflexivity|reflexivity|law].
  Qed.
End Error.
