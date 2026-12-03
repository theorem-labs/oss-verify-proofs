(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzDirectSAK GzReadSAW2C
  GzRepsCA GzRepsCKeepA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AciLocaleSA AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzDirectPfSAK GlobalShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
Module G := GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DirectSelectedA.
Section Direct.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Variable depth : Z.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation runtime f := (f (G.gzc_AHEAPA AI) (G.gzc_apresA AI)
    G.gzc_sched_repA G.gzc_sched_fpA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA
    G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_RATPA G.gzc_rt_cellsA
    G.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation handle f := (f AciLocaleSA.LOCP_SA resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA depth).
  Definition look := handle (runtime (@GzReadSAW2C.gz_look_stmtSAW2K rc) (G.gzc_aclientA AI)).
  Definition direct := handle (runtime (@GzDirectSAK.gzdirect_stmtSAK rc)).

  Local Ltac cover := rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac cells := first [exact GlobalShadowA.gs_frame_AI_SA | solve [cover] | solve [split; cover]
    | solve [split; apply Z.leb_le; reflexivity]].

  Definition for_handle (g:GzStateS.gzst) : Prop :=
    ltac:(let T:=eval hnf in direct in
      lazymatch T with forall L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p gx, @?rest L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p gx =>
        exact (forall L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p, rest L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g)
      end).

  Definition look_at := handle (runtime (@DirectSelectedA.look_at rc) (G.gzc_aclientA AI)).
  Lemma look_at_of p g d st : look -> look_at p g d st.
  Proof. intros full a1 a2 L RNG;exact (full p g a1 a2 L RNG d st). Qed.

  Definition for_state (p:Z) (g:GzStateS.gzst) (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
      (st:ModelA.PStateA) : Prop :=
    ltac:(let T:=eval hnf in (for_handle g) in
      lazymatch T with forall L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sx dx LB LBL FK ptr,
        @?rest L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sx dx LB LBL FK ptr =>
        exact (forall L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m LB LBL FK, rest L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p)
      end).

  Theorem selected_at p g d st : (0<depth)%Z ->
    (GzqS.gzdirect_looks g=true -> look_at p g d st) -> for_state p g d st.
  Proof.
    intros positive reads L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m LB LBL FK lo B arg nonnull rep inside inv extra pre.
    destruct (GzqS.gzdirect_looks g) eqn:choice.
    - refine (handle (runtime (@DirectSelectedA.route rc) (G.gzc_aclientA AI)) positive
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B (reads eq_refl) arg nonnull rep inside inv pre choice
        (extra (proj1 (GzDirectPfSAK.gzd_looks_factsA g choice)))).
      + apply G.gzc_pre_frameA; try cells.
      + apply G.gzc_sys_pre_lawA.
      + apply G.gzc_aheap_below_lawA.
      + apply G.gzc_aheap_fp_lawA.
      + apply G.gzc_rt_shbase_lawA.
      + apply GzStateKeepA.gz_defrep_frame_of_keepA. exact GzRepsCKeepA.gz_defrepCA_keepA.
      + apply GzStateKeepA.gz_infrep_frame_of_keepA. exact GzRepsCKeepA.gz_infrepCA_keepA.
      + apply G.gzc_sys_pushA.
      + apply G.gzc_errno_pushA.
      + apply G.gzc_locpin_frameA; cells.
      + apply G.gzc_apres_clientA.
      + apply G.gzc_aclient_aboveA.
      + apply G.gzc_xsys_belowA.
      + apply G.gzc_aheap_wrA; try cells.
      + apply G.gzc_apres_wr_lawA; try cells.
      + apply G.gzc_rauxv_wrA; try cells.
      + apply G.gzc_sched_wrA; try cells.
      + apply G.gzc_rt_wrA; try cells.
      + apply G.gzc_glob_wrA; try cells.
      + apply G.gzc_stksh_wrA.
      + apply G.gzc_sys_wrA; try cells.
      + apply G.gzc_errno_wrA; try cells.
      + apply G.gzc_apres_transA.
      + apply G.gzc_apres_shiftA.
      + apply G.gzc_aclient_stkshA.
      + apply G.gzc_xsys_off_stkshA; try cells.
      + apply G.gzc_aheap_off_shadowA; try cells.
    - eapply GzDirectPfSAK.gzdirect_nolook_routeA with (aclientS := G.gzc_aclientA AI); first [eassumption | apply G.gzc_pre_frameA; cells
        | apply G.gzc_sys_pre_lawA | apply G.gzc_errno_cell_lawA | apply G.gzc_aheap_below_lawA
        | apply G.gzc_aheap_fp_lawA | apply G.gzc_apres_stk_lawA | apply G.gzc_rt_shbase_lawA
        | apply GzStateKeepA.gz_defrep_frame_of_keepA; exact GzRepsCKeepA.gz_defrepCA_keepA
        | apply GzStateKeepA.gz_infrep_frame_of_keepA; exact GzRepsCKeepA.gz_infrepCA_keepA].
  Qed.

  Theorem selected g : (0 < depth)%Z -> (GzqS.gzdirect_looks g = true -> look) -> for_handle g.
  Proof.
    intros positive reads L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p.
    exact (selected_at p g d st positive (fun needed=>look_at_of p g d st (reads needed)) L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m LB LBL FK).
  Qed.

  Theorem direct_from_look : (0 < depth)%Z -> look -> direct.
  Proof.
    intros positive reads L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g.
    exact (selected g positive (fun _=>reads) L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p).
  Qed.
End Direct.
