(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzErrorS GzReadFuel StrError LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzRepsCAU
  GzCallAU GzLeafStateAU GzLeafKeepAU GzRepsCKeepAU GzRdOpsKSAU GzReadNrKSAU GzReadSAUW2 GzRdOpsSAU AddrAUS DAUSImg ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsKNrPfAU GzRdOpsNrPfAU GzipGetsGuardAU.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Read := GzRdOpsKNrPfAU.
Local Notation AI := AInstanceFSAU.AI_SA.

Ltac frame_law := lazymatch goal with
  | |- _ <= _ => assumption
  | |- context[GzCallAU.GZA_PRE_FRAME] => apply C.gzc_pre_frameA
  | |- context[GzCallAU.GZA_SYS_PRE] => apply C.gzc_sys_pre_lawA
  | |- context[GzCallAU.GZA_ERRNO_CELL] => apply C.gzc_errno_cell_lawA
  | |- context[GzCallAU.GZA_AHEAP_BELOW] => apply C.gzc_aheap_below_lawA
  | |- context[GzCallAU.GZA_AHEAP_FP] => apply C.gzc_aheap_fp_lawA
  | |- context[GzCallAU.GZA_APRES_STK] => apply C.gzc_apres_stk_lawA
  | |- context[GzCallAU.GZA_RT_SHBASE] => apply C.gzc_rt_shbase_lawA
  | |- context[GzLeafStateAU.GZA_DEFREP_HEAP_FRAME] =>
      apply GzLeafKeepAU.gz_defrep_frame_of_keepA; exact GzRepsCKeepAU.gz_defrepCA_keepA
  | |- context[GzLeafStateAU.GZA_INFREP_HEAP_FRAME] =>
      apply GzLeafKeepAU.gz_infrep_frame_of_keepA; exact GzRepsCKeepAU.gz_infrepCA_keepA
  end.

Section ReadMode.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation contract f :=
    (f (C.gzc_AHEAPA AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
      (fun L => AMalloc_iface.aresv_ok L resv)).
  Theorem read depth : 80 <= depth ->
    contract (@GzReadNrKSAU.gzread_nr_siteSA_stmt rc) (C.gzc_aclientA AI) resv
      GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA depth.
  Proof. intro fit. apply Read.gzread_nr_specSAK;frame_law. Qed.

  Theorem fread depth : 64 <= depth ->
    contract (@GzRdOpsKSAU.gzfread_nr_stmtK_SA rc) resv
      GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA depth.
  Proof. intro fit. apply Read.gzfread_nr_specSAK;frame_law. Qed.

  Theorem ungetc depth : 64 <= depth ->
    contract (@GzRdOpsKSAU.gzungetc_nr_stmtK_SA rc) resv
      GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA depth.
  Proof. intro fit. apply Read.gzungetc_nr_specSAK;frame_law. Qed.
  Theorem gets depth p g buf len skip_fuel fetch_fuel inflate_fuel :
    144 <= depth ->
    contract (@GzReadSAUW2.rdo_contractBKA rc) (C.gzc_aclientA AI) resv
      GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA depth 0 AddrAUS.f_gzgets
      (fun hk => GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h)
        (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m inflate_fuel)
        hk skip_fuel fetch_fuel len g)
      (fun result => match fst result with None => 0 | Some _ => buf end) p g
      (fun a0 a1 a2 _ => bv_unsigned a0 = p /\ bv_unsigned a1 = buf /\ bv_signed a2 = len)
      (fun state => len <= 0 \/ gz_mode state <> GZ_READ)
      (fun _ _ _ => True) GzReadP.no_buf
      (GzRdOpsSAU.rdo_nrpostA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA (None,g) snd p g).
  Proof.
    intros fits L RNG d st LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B (file & buffer & length) pre rep owned reject _ _ _.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD RNG _ ZHooksD.G0 _ (None,g) d st).
    { unfold GzGetsM.gzgets_m. destruct (Z.ltb_spec len 1); [reflexivity|].
      destruct reject as [short|mode]; [lia|].
      rewrite (proj2 (Z.eqb_neq _ _) mode). reflexivity. }
    destruct (GzRdOpsNrPfAU.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA
      C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)
      GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
      ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA)
      ltac:(apply C.gzc_aheap_fp_lawA) ltac:(apply C.gzc_rt_shbase_lawA)
      depth 0 144 L RNG m st d LB LBL FK ra sp tp fc lo B p g ltac:(lia) pre rep owned)
      as (MI & ST & GEO & FP & APART & shadow & (lower & upper) & floor & room & heap).
    eapply ExecF.evtF_mono with (P:=GzipGetsGuardAU.returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      F fc a2 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo).
    { destruct (Z.eq_dec p 0) as [null|live]; [apply GzipGetsGuardAU.invalid_args; first [assumption|lia]|].
         destruct (Z.eq_dec buf 0) as [null|present]; [apply GzipGetsGuardAU.invalid_args; first [assumption|lia]|].
         destruct (Z_le_gt_dec len 0) as [short|positive]; [apply GzipGetsGuardAU.invalid_args; first [assumption|lia]|].
         destruct reject as [short|mode]; [lia|]. destruct shadow as [none|(base & area)]; [contradiction|].
         eapply GzipGetsGuardAU.wrong_mode; first [eassumption|lia]. }
    intros ms (b1 & b3 & m' & -> & eqbytes & inv & stk' & writable).
    assert (changed : GzCallAU.gz_stk_chgA DAUSImg.psegsAUS lo (bv_unsigned sp) m m')
      by (split; [exact writable|intros x away; apply eqbytes; lia]).
    exists t0,t1,t2,b1,a2,b3,a4,a5,a6,a7,t3,t4,t5,t6,F,fc,m',LBL. split; [reflexivity|].
    split; [eapply GzRdOpsNrPfAU.nr_callpostA with (RNG:=RNG); first [eassumption|frame_law]|].
    split; [intros x e k _ _ found; exact (LibBlkMapA.bmapA_In _ _ _ _ found)|].
    unfold GzRdOpsSAU.rdo_nrpostA. split; [reflexivity|]. split; [reflexivity|].
    exact (GzRdOpsKNrPfAU.nr_reppost _ _ ltac:(frame_law) ltac:(frame_law)
      m m' _ p g (LB++LBL) lo (bv_unsigned sp) rep owned heap lower upper floor changed).
  Qed.
End ReadMode.
