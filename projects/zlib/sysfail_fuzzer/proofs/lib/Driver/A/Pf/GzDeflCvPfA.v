(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA FrameA DeflPremA GlobShzA TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GlobShzTopSA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzDeflCallSA GzDeflCvSA GzDcfgLawA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation to_ablockS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.to_ablockS.
#[local] Abbreviation ab3_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr.
#[local] Abbreviation ab3_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size.

 
Lemma dcv_app_inA : forall (F1 F2 : list (Z * Z)) x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (F1 ++ F2) x ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges F1 x
  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges F2 x.
Proof.
  induction F1 as [|[l n] F1 IH]; intros F2 x H;
    cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in H |- *.
  - right. exact H.
  - destruct H as [H|H]; [left; left; exact H|].
    destruct (IH F2 x H) as [Q|Q]; [left; right; exact Q| right; exact Q].
Qed.

 
Lemma dcv_fm_inA : forall (BL : N -> option ablk3) (l : list N) x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
    (flat_map (fun b => match BL b with Some blk => [(ab3_addr blk, ab3_size blk)] | None => [] end) l) x ->
  exists b blk, In b l /\ BL b = Some blk /\ ab3_addr blk <= x < ab3_addr blk + ab3_size blk.
Proof.
  intros BL l. induction l as [|b l IH]; intros x H;
    cbn [flat_map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in H.
  - destruct H.
  - apply dcv_app_inA in H. destruct H as [H|H].
    + revert H. destruct (BL b) as [blk|] eqn:E; intro H;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in H.
      * destruct H as [H|[]]. exists b, blk. split; [left; reflexivity|]. split; [exact E| exact H].
      * destruct H.
    + destruct (IH x H) as (b' & blk & I & E & R). exists b', blk.
      split; [right; exact I|]. split; [exact E| exact R].
Qed.

 
Lemma dcv_strm_inA : forall (BL : N -> option ablk3) (pv : Z)
    (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCallSA.gzd_strm_rngsA BL pv ds) x ->
  (pv <= x < pv + 112)
  \/ exists b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) /\ BL b = Some blk
                   /\ ab3_addr blk <= x < ab3_addr blk + ab3_size blk.
Proof.
  intros BL pv ds x H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCallSA.gzd_strm_rngsA in H.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in H.
  destruct H as [H|H]; [left; exact H|]. right. exact (dcv_fm_inA BL _ x H).
Qed.

Section GzDeflCvPfA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  

  Definition dcv_safeA (sp a : Z) : Prop :=
    sp <= a \/ 0 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI
    \/ (exists a', ATOP <= a' < 2 ^ 47 /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad a')
    \/ (exists a', 0 <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI
                   /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad a').

   
  Lemma dcv_blk_outA : forall L RNG s LBs (m : mem) (sp : Z) (k : ablk3) (a : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG s LBs m ->
    In (to_ablockS k) LBs -> ATOP <= sp -> dcv_safeA sp a ->
    ~ (ab3_addr k <= a < ab3_addr k + ab3_size k).
  Proof.
    intros L RNG s LBs m sp k a H I AS SA.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_img_below rc) as IB.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_aheap_below_lawA AI _ _ _ _ _ _ H I)
      as (B0 & B1 & B2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_aheap_above_imgA AI _ _ _ _ _ _ H I) as AB.
    destruct k as [[p A] n].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.to_ablockS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size fst snd] in B0, B1, B2, AB.
    change (ab3_addr (p, A, n)) with A. change (ab3_size (p, A, n)) with n.
    unfold dcv_safeA in SA.
    destruct SA as [SA | [SA | [(a' & Ha' & E) | (a' & Ha' & E)]]].
    - lia.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in SA. lia.
    - subst a. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_shadow_of_shad.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_aheap_off_shadowA AI L RNG s LBs m (p, A, n) a'
               H I ltac:(lia)).
    - subst a. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_shadow_of_shad.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_aheap_off_shadowA AI L RNG s LBs m (p, A, n) a'
               H I ltac:(lia)).
  Qed.

   
  Lemma dcv_client_nilA : forall sp a, ATOP <= sp ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) [] sp a ->
    dcv_safeA sp a.
  Proof.
    intros sp a AS HC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr in HC.
    unfold dcv_safeA.
    destruct HC as [H1 | [(iv & Hiv & Hr) | [(b & Hb & _) | (a' & Ha' & Ea)]]].
    - left. lia.
    - right. left.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv). lia.
    - destruct Hb.
    - destruct Ha' as [X | [(iv & Hiv & Hr) | (cls & A & n & Hin & _)]].
      + right. right. left. exists a'. split; [exact X| exact Ea].
      + right. right. right. exists a'. split; [|exact Ea].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv). lia.
      + destruct Hin.
  Qed.

  

  Lemma dcv_client_anyA : forall LBs sp a, ATOP <= sp ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) LBs sp a ->
    dcv_safeA sp a
    \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_block LBs a
        \/ exists a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_fake LBs a' /\ a = shadow_of a').
  Proof.
    intros LBs sp a AS HC. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr in HC.
    destruct HC as [H1 | [(iv & Hiv & Hr) | [H3 | (a' & Ha' & Ea)]]].
    - left. unfold dcv_safeA. left. lia.
    - left. unfold dcv_safeA. right. left.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv). lia.
    - right. left. exact H3.
    - destruct Ha' as [X | [(iv & Hiv & Hr) | X]].
      + left. unfold dcv_safeA. right. right. left. exists a'. split; [exact X| exact Ea].
      + left. unfold dcv_safeA. right. right. right. exists a'. split; [|exact Ea].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv). lia.
      + right. right. exists a'. split; [exact X|].
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_shadow_of_shad. exact Ea.
  Qed.

  Variable atraces_okS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout -> Prop.
  Variable aresv_okS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout -> Prop.
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
   
  Variable GZ_DEFLATE_STACK_SA : Z.
  Hypothesis gzd_stack_nonnegA : 0 <= GZ_DEFLATE_STACK_SA.

   
  Hypothesis gzc_aci_rauxvA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.RAUXV_CELL
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis gzc_aci_schedA :
    (exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
       /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_BLOCK + 24 <= snd iv)
    /\ (exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
          /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT
          /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.PAEF_EXT + 4096 <= snd iv).
  Hypothesis gzc_aci_sysA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_fabsent
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_fabsent <= snd iv.
  Hypothesis gzc_aci_errnoA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_errno_addrA
                   (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_RATPA)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_errno_addrA
         (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_RATPA) + 4 <= snd iv.
  

  Hypothesis gzc_aci_strerrA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d__ZN14__interception13real_strerrorE
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d__ZN14__interception13real_strerrorE + 8 <= snd iv.
  Hypothesis gzc_aheap_tp16A : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP + 16)
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 0)].
  Hypothesis gzc_glob_keepH : forall m m' : mem, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m (wa (shadow_of a)) <> None ->
           wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m' (wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_glob_shzA m'.
   
  Hypothesis gza_aheap_fakeA :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.GZA_AHEAP_FAKE
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_AHEAPA AI).
   
  Hypothesis HDEFL :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCallSA.gz_deflate_stmtSA gz_defrep
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_AHEAPA AI)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_RATPA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.TreesApiF6a.trees_tab_shz GZ_DEFLATE_STACK_SA.

  Theorem gz_deflate_cv_ofA :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCvSA.gz_deflate_cv_stmtSA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_AHEAPA AI)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA AI)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sched_repA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sched_fpA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_rauxv_okA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sys_preA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_errno_preA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sys_cellsA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_errno_addrA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sys_fpA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_RATPA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_rt_cellsA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_glob_shzA
      atraces_okS aresv_okS gz_defrep GZ_DEFLATE_STACK_SA.
  Proof using gzd_stack_nonnegA gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA gzc_aci_errnoA gzc_aci_strerrA
              gzc_aheap_tp16A gzc_glob_keepH gza_aheap_fakeA HDEFL.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCvSA.gz_deflate_cv_stmtSA.
    intros L RNG st d LB LBL FK m FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 lo B TICKS pv flush inp outp out_cap inb z ds junk
      SM DI GH CP CU BA FB LI RW OC OP IN1 IN2 OUT1 IL1 OL1 ISP OSP IAP OAP IFK OFK ISL OSL OBK FL.
     
    set (BL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCvSA.cpreA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_call_preA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_dpreA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_xpreA in CP.
    destruct CP as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                    (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCvSA.gzd_cv_strmA in SM.
    destruct SM as (SR & SB & (k0 & Ik0 & K1 & K2)).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_errno_cell_lawA _ _ _ _ _ P7) as EC0.
    pose proof P15 as P15x. destruct P15x as (FS0 & FS1 & FI0 & FI1).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.GZA_PAGE in P9.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (AS : ATOP <= bv_unsigned sp) by lia.
     
    assert (INL : forall k : ablk3, In k (LB ++ LBL) ->
              In (to_ablockS k) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK)).
    { intros k Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA.
      apply in_or_app. left. apply in_map. exact Hk. }
    pose proof (INL k0 Ik0) as INk0.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_aheap_below_lawA AI _ _ _ _ _ _ P1 INk0)
      as (Bk0 & Bk1 & Bk2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_aheap_above_imgA AI _ _ _ _ _ _ P1 INk0) as Ak0.
    destruct k0 as [[p0 A0] n0].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.to_ablockS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size fst snd] in Bk0, Bk1, Bk2, Ak0.
    change (ab3_addr (p0, A0, n0)) with A0 in K1, K2. change (ab3_size (p0, A0, n0)) with n0 in K2.
     
    destruct (gza_aheap_fakeA _ _ _ _ _ P1) as (FK1 & FK2 & FK3).
    assert (TT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.TreesApiF6a.trees_tab_shz m).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.TreesApiF6a.trees_tab_shz.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.trees_tab_shz_bodyA m
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GlobShzTopSA.gs_tabTopSA m P12)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ m P1)). }
    assert (CK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21.Ck6aStmt.ck_tabs_shz0 m).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GlobShzTopSA.gs_tabTopSA m P12) as G.
      assert (R1 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_crc_table, 1024)
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.ASAN_GLOBALS_A)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.in_globals_of_checkA; vm_compute; reflexivity).
      assert (R2 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_crc_braid_table, 4096)
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.ASAN_GLOBALS_A)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.in_globals_of_checkA; vm_compute; reflexivity).
      assert (R3 : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_x2n_table, 128)
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.ASAN_GLOBALS_A)
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.in_globals_of_checkA; vm_compute; reflexivity).
      assert (N1 : ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_crc_table)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA; lia).
      assert (N2 : ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_crc_braid_table)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA; lia).
      assert (N3 : ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_x2n_table)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.relro_globA; lia).
      exact (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_shz0A m _ _ G R1 N1 eq_refl)
              (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_shz0A m _ _ G R2 N2 eq_refl)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.glob_shz0A m _ _ G R3 N3 eq_refl))). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDcfgLawA.gza_dcfg_okA AI _ _ _ _ m P1) as DC.
    assert (PVI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.img_hi <= pv) by lia.
    assert (PVL : pv + 112 <= lo) by lia.
    assert (BLK : forall b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) ->
              BL b = Some blk -> In (to_ablockS blk) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK)).
    { intros b blk Hb E. exact (INL blk (SB b blk Hb E)). }
    assert (ZS : exists p (A n : Z),
              In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A n)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK)
              /\ A <= pv /\ pv + 112 <= A + n).
    { exists p0, A0, n0. split; [exact INk0|]. split; lia. }
    assert (FST : Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCallSA.gzd_strm_rngsA BL pv ds)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCallSA.gzd_strm_rngsA.
      constructor; [cbn [fst snd]; left; lia|].
      apply Forall_forall. intros r Hr. apply in_flat_map in Hr. destruct Hr as (b & Hb & Hr). cbv beta in Hr.
      revert Hr. destruct (BL b) as [blk|] eqn:E; intro Hr; [|destruct Hr].
      destruct Hr as [Hr|[]]. subst r. cbn [fst snd]. left.
      pose proof (INL blk (SB b blk Hb E)) as INb.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_aheap_below_lawA AI _ _ _ _ _ _ P1 INb)
        as (Bb0 & Bb1 & Bb2).
      destruct blk as [[pb Ab] nb].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.to_ablockS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size fst snd] in Bb0, Bb1, Bb2.
      change (ab3_addr (pb, Ab, nb)) with Ab. change (ab3_size (pb, Ab, nb)) with nb. lia. }
    assert (OBK' : 0 < out_cap -> exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK)
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= outp
              /\ outp + out_cap <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                   + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b).
    { intros H. destruct (OBK H) as (k & Ik & Q1 & Q2). exists (to_ablockS k). split; [exact (INL k Ik)|].
      destruct k as [[pk Ak] nk].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.to_ablockS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size fst snd].
      change (ab3_addr (pk, Ak, nk)) with Ak in Q1, Q2. change (ab3_size (pk, Ak, nk)) with nk in Q2. split; lia. }
     
    pose proof (HDEFL L RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK) m BL FR fc
                  ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  lo pv flush inp outp out_cap inb z ds junk
                  SR DI GH BLK ZS P1 FK1 FK2 FK3 P10 (proj1 P11) ST0 P9 ltac:(lia) ltac:(lia) X2 P13 P14 X1 X3 X4 TT DC CK
                  PVI PVL FST CU BA FB LI RW OC OP IN1 IN2 OUT1 IL1 OL1 ISP OSP IAP OAP IFK OFK ISL OSL OBK'
                  FS0 FS1 FI0 FI1 FL) as K.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [exact K|].
    intros ms' Q. cbv beta in Q |- *. revert Q.
    match goal with |- context [match ?x with _ => _ end] => destruct x as [ds' zr] end.
    intros (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & junk'
            & EMS & FC' & RC & AO & FKO & MD & MI' & RT' & ST' & SZ' & HA' & TT' & DC' & CK' & SR' & GH' & CU' & RW'
            & CS & OL & FBO).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.wmono_grow
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m m' MD) as WM.
     
    assert (WOUT : forall a, dcv_safeA (bv_unsigned sp) a ->
              ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCallSA.gzd_strm_rngsA BL pv ds
                   ++ [(outp, out_cap); (bv_unsigned sp - GZ_DEFLATE_STACK_SA, GZ_DEFLATE_STACK_SA)]
                   ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out L) a).
    { intros a SA W. apply dcv_app_inA in W. destruct W as [W|W].
      - destruct (dcv_strm_inA BL pv ds a W) as [W1 | (b & blk & Ib & Eb & Rb)].
        + apply (dcv_blk_outA L RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK) m (bv_unsigned sp)
                   (p0, A0, n0) a P1 INk0 AS SA).
          change (ab3_addr (p0, A0, n0)) with A0. change (ab3_size (p0, A0, n0)) with n0. lia.
        + exact (dcv_blk_outA L RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK) m (bv_unsigned sp)
                   blk a P1 (INL blk (SB b blk Ib Eb)) AS SA Rb).
      - cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in W. destruct W as [W | [W | W]].
        + assert (OP0 : 0 < out_cap) by lia. destruct (OBK OP0) as (k & Ik & Q1 & Q2).
          exact (dcv_blk_outA L RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK) m (bv_unsigned sp)
                   k a P1 (INL k Ik) AS SA ltac:(lia)).
        + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_fk_win_out AI L RNG
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK) m lo (bv_unsigned sp)
                   (bv_unsigned sp - GZ_DEFLATE_STACK_SA) (bv_unsigned sp) a P1 P9 ltac:(lia)
                   ltac:(left; split; lia) SA). lia.
        + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameA.fake_out in W.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in W. destruct W as [W | [W | []]].
          * apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_fk_win_out AI L RNG
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK) m lo (bv_unsigned sp)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
                      + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ) a P1 P9 ltac:(lia)
                     ltac:(right; left; split; lia) SA). lia.
          * apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_fk_win_out AI L RNG
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK) m lo (bv_unsigned sp)
                     (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L))
                     (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L)
                      + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ / 8) a P1 P9 ltac:(lia)
                     ltac:(right; right; split; lia) SA). lia. }
     
    assert (APN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA AI [] (bv_unsigned sp)
                    (fun _ => False) m m').
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA. intros a Ha HC _.
      split; [|apply WM].
      apply AO. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
      exact (WOUT a (dcv_client_nilA (bv_unsigned sp) a AS HC)). }
     
    assert (APX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA AI
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_blocksA LB LBL FK) (bv_unsigned sp)
                    (fun a => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCvSA.gzd_cv_winA BL pv ds outp out_cap a
                              \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_xsysA
                                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sched_fpA
                                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_errno_addrA
                                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sys_fpA tp a) m m').
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA. intros a Ha HC NX.
      split; [|apply WM].
      destruct (dcv_client_anyA _ (bv_unsigned sp) a AS HC) as [SA | KC].
      - apply AO. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia. exact (WOUT a SA).
      - exact (FKO a Ha (fun Hw => NX (or_introl Hw)) KC). }
     
    assert (K_RAUXV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.GZA_RAUXV_KEEP
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA AI)
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_rauxv_okA)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_rauxv_keepA; eassumption).
    assert (K_SCHED : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.GZA_SCHED_KEEP
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA AI)
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sched_repA)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sched_keepA; eassumption).
    assert (K_SYS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.GZA_SYS_KEEP
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA AI)
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sys_cellsA)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_sys_keepA; eassumption).
    assert (K_ERRNO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.GZA_ERRNO_KEEP
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA AI)
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_errno_addrA
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_RATPA)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_errno_keepA; eassumption).
    assert (K_GLOB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.GZA_GLOB_KEEP
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA AI)
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_glob_shzA)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_glob_keepA; eassumption).
    assert (K_STKSH : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.GZA_STKSH_KEEP rc
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_apresA AI))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_stksh_keepA; eassumption).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', junk'.
    split; [exact EMS|]. split; [exact RC|]. split.
    -  
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzDeflCvSA.cpostA,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_call_postA,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_dpostA,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallA.gz_xpostA.
      split; [| split; [exact FC' | split; [exact P3 | exact X11]]].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl L RNG)|].
      split; [exact MI'|].
      split; [exact ST'|].
      split; [exact (K_RAUXV [] (bv_unsigned sp) m m' B P4 APN P5)|].
      split; [exact HA'|].
      split; [exact P2|].
      split; [exact APX|].
      split; [exact (K_SYS [] (bv_unsigned sp) m m' _ SC0 APN)|].
      split; [exact (K_ERRNO [] (bv_unsigned sp) m m' _ _ EC0 APN X1)|].
      split; [exact (K_SCHED [] (bv_unsigned sp) m m' d P8 APN)|].
      split; [intros k Hk; left; exact Hk|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzCallInstSA.gzc_rt_heapA AI gzc_aci_strerrA
                       gzc_aheap_tp16A _ _ _ _ _ _ _ _ _ _ _ _ P1 HA' APN P11)|].
      split; [exact (K_GLOB [] (bv_unsigned sp) m m' P12 APN)|].
      exact (K_STKSH [] (bv_unsigned sp) m m' (bv_unsigned sp) GZ_DEFLATE_STACK_SA P13 P14 APN ltac:(lia) S47).
    -  
      exact (conj SR' (conj GH' (conj CU' (conj RW' (conj CS (conj OL FBO)))))).
  Qed.
End GzDeflCvPfA.
