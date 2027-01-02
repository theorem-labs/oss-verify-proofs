(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzDirectSAUK GzReadSAUW2C
  GzRepsCAU GzRepsCKeepAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DirectHandleAU GlobalShadowAU.

Module G := GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectPinnedHeadAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipLookPublicAU GzipLookAvailInvokeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
Local Open Scope Z_scope.
Section Direct.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Variable depth : Z.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation runtime f := (f (G.gzc_AHEAPA AI) (G.gzc_apresA AI)
    G.gzc_sched_repA G.gzc_sched_fpA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA
    G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_RATPA G.gzc_rt_cellsA
    G.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation handle f := (f AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA depth).
  Definition direct := handle (runtime (@GzDirectSAUK.gzdirect_stmtSAUK rc)).

  Local Ltac cover := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac cells := first [exact GlobalShadowAU.gs_frame_AI_SA | solve [cover] | solve [split; cover]
    | solve [split; apply Z.leb_le; reflexivity]].

  Definition for_handle (g:GzStateS.gzst) : Prop :=
    ltac:(let T:=eval hnf in direct in
      lazymatch T with forall L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p gx, @?rest L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p gx =>
        exact (forall L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p, rest L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g)
      end).

  Definition look_at := handle (runtime (@GzipDirectPinnedHeadAU.look_at rc) (G.gzc_aclientA AI)).
  Definition enough := GzipLookAvailInvokeAU.frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=depth.
  Lemma public_read p g d st : enough -> look_at p g d st.
  Proof.
    intros deep x1 x2 L R lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B args entry represented owned
      (positive & read & wq & ui & msg & wb & how & low & sum) file (_ & pinned) away client.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { eapply (GzipLookPublicAU.call resv (fun (_:word->option byte) (_:unit)=>True)
        ltac:(unfold LazyCallRegion.local_to;intros;exact I) tt depth p g x1 x2 deep);
        first [exact (conj read (conj wq (conj ui (conj msg (conj wb (conj how sum))))))|eassumption|split;[exact pinned|exact I]]. }
    intros [[v h] dx] sx Rx last (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fx & fcx & mx & libx &
      physical & post & keep & owns & files & represented_x & maps & reported & bounded & _).
    exists u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fx,fcx,mx,libx.
    exact (conj physical (conj post (conj keep (conj owns (conj files
      (conj represented_x (conj maps (conj reported bounded)))))))).
  Qed.

  Definition for_state (p:Z) (g:GzStateS.gzst) (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
      (st:ModelA.PStateA) : Prop :=
    ltac:(let T:=eval hnf in (for_handle g) in
      lazymatch T with forall L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sx dx LB LBL FK ptr,
        @?rest L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sx dx LB LBL FK ptr =>
        exact (forall L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m LB LBL FK, GzipRuntimePinAU.pin DAUSImg.psegsAUS AciLocaleSAU.LOCP_SAU m tp -> rest L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p)
      end).

  Theorem selected_at p g d st : (0<depth)%Z ->
    enough -> for_state p g d st.
  Proof.
    intros positive reads L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m LB LBL FK pinned lo B arg nonnull rep inside inv extra pre.
    destruct (GzqS.gzdirect_looks g) eqn:choice.
    - refine (handle (runtime (@GzipDirectPinnedHeadAU.route rc) (G.gzc_aclientA AI)) positive
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B (public_read p g d st reads) arg nonnull rep inside (fun mr=>proj1 (inv mr)) pre choice
        (ltac:(destruct (extra (proj1 (DirectHandleAU.gzd_looks_factsA g choice))) as (wq & ui & msg & wb & copy & low & sum & file & _);exact (conj wq (conj ui (conj msg (conj wb (conj copy (conj low (conj sum (conj file pinned))))))))))).
      + apply G.gzc_pre_frameA; try cells.
      + apply G.gzc_sys_pre_lawA.
      + apply G.gzc_aheap_below_lawA.
      + apply G.gzc_aheap_fp_lawA.
      + apply G.gzc_rt_shbase_lawA.
      + apply GzLeafKeepAU.gz_defrep_frame_of_keepA. exact GzRepsCKeepAU.gz_defrepCA_keepA.
      + apply GzLeafKeepAU.gz_infrep_frame_of_keepA. exact GzRepsCKeepAU.gz_infrepCA_keepA.
      + apply G.gzc_sys_pushA.
      + apply G.gzc_errno_pushA.
      + apply GzipRuntimePinAU.across_stack,LocPin0InstSAU.gzc_locpin0_frameA;cells.
      + apply G.gzc_errno_alignA.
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
      + apply (G.gzc_aheap_posA AI AciLocaleSAU.LOCP_SAU); cells.
    - pose proof (fun mr => proj1 (inv mr)) as read_inv.
      eapply DirectHandleAU.gzdirect_nolook_routeA with (aclientS := G.gzc_aclientA AI); first [eassumption | apply G.gzc_pre_frameA; cells
        | apply G.gzc_sys_pre_lawA | apply G.gzc_errno_cell_lawA | apply G.gzc_aheap_below_lawA
        | apply G.gzc_aheap_fp_lawA | apply G.gzc_apres_stk_lawA | apply G.gzc_rt_shbase_lawA
        | apply GzLeafKeepAU.gz_defrep_frame_of_keepA; exact GzRepsCKeepAU.gz_defrepCA_keepA
        | apply GzLeafKeepAU.gz_infrep_frame_of_keepA; exact GzRepsCKeepAU.gz_infrepCA_keepA].
  Qed.

End Direct.
