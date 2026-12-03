(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzStateS GzWrite_m DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg GzWriteAtSU RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC AddrUS GzReadFrameHU GzRheapRoU F_tramp_sys_write
  F_strerror RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2 SnprintfDynSUL strlen_spec_r2_proof
  SnprintfDynSUL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompDirU GzCompLawsU GzErrorSpecDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompDirAtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRclientSplitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompGenU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCompAtCU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDloopFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDeflCallSU GzRheapApartU GzDeflBridgeU GzDrstBridgeU
  GzRclientNotLblSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompFinU.
Import ListNotations.
Open Scope Z_scope.

 
Lemma wok_gpat0_c : forall g a, GzWrite_m.gz_wok g -> GzStateS.gz_next_in g = GzStateS.GpAt a ->
  0 < GzStateS.gz_avail_in g -> False.
Proof.
  intros g a W E H.
  destruct (Z.eq_dec (GzStateS.gz_size g) 0) as [S0|S0].
  - unfold GzWrite_m.gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & W9 & _).
    destruct (W9 S0) as (_ & _ & _ & A0). lia.
  - unfold GzWrite_m.gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
    specialize (W10 S0). decompose [and or ex] W10; try lia; congruence.
Qed.

Section GzCompAtU.
  Context {rc : runConstT}.
   
  Variables (D T : Z).
  

  Hypothesis HD : 16576 <= D.
  Hypothesis HT : GzOpenS.GZERROR_TICKS <= T.

   
  Definition comp_body_dir_c :=
    @GzCompDirU.comp_body_dir rc AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      D T ltac:(clear - HD; lia) HT
      GzCallConcU.gzc_rheap_belowU GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame
      GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
      GzCallConcU.gzc_rpres_stkU GzCallConcU.gzc_rpres_weakenU LibBlkMap.bmap_In GzCallConcU.gzc_prelro_frameU
      GzRpresLawsU.gz_tls_belowU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_listU GzCallConcU.gzc_rpres_clientU
      GzCallConcU.gzc_rclient_aboveU GzCallConcU.gzc_prelro_rpresU GzCallConcU.gzc_tls_clientU GzCallConcU.gzc_rpres_blkU
      GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rheap_disjU GzRpresLawsU.gz_rheap_tls_U GzCallConcU.gzc_rheap_tsysU
      GzCallConcU.gzc_rauxv_tsysU GzCallConcU.gzc_rpres_xU GzCallConcU.gzc_sched_apart_tsysU GzCallConcU.gzc_sched_dstateU
      GzCallConcU.gzc_tsys_belowU GzCallConcU.gzc_rheap_posU
      F_tramp_sys_write.tramp_sys_writeSU_spec F_strerror.strerrorSU_spec
      (fun _ _ => True) 8240 ltac:(clear - HD; lia) (fun _ _ _ _ => I)
      GzRheapRoU.gzc_rheap_not_roU GzCallConcU.gzc_bmap_keepU GzBmapLawsInstP.bmap_lookup_inst
      GzBmapLawsInstP.rheap_nodup_U
      (GzErrorSpecDSU.gz_error_spec_sU_stmtD_U strlen_spec_r2_proof.strlen_spec_r2 RF_mallocE.rmalloc_spec_e
         SnprintfDynSUL_proof.snprintf_dyn_proofSUL RF_freeE.rfree_spec_e (fun _ _ => True) 8240 ltac:(lia))
      GzCompLawsU.gz_rheap_align_U GzCompLawsU.gz_errno_nonnull_U' GzCompLawsU.gz_errno_align_U.

  #[local] Abbreviation DR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
  #[local] Abbreviation IR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  #[local] Abbreviation wz z := (Z_to_bv 64 z).
  Definition CPREx (D' T' : Z) := @GzCallP.gz_call_pre rc DUSImg.psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU
    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
    GzCallConcU.gzc_prelro0U D' T'.
  Definition CPRE := CPREx D T.

   
  Lemma cpre_mono : forall (D1 T1 D2 T2 : Z) m st d LB LBL ra sp tp fc lo B,
    D2 <= D1 -> T2 <= T1 -> CPREx D1 T1 m st d LB LBL ra sp tp fc lo B -> CPREx D2 T2 m st d LB LBL ra sp tp fc lo B.
  Proof.
    intros D1 T1 D2 T2 m st d LB LBL ra sp tp fc lo B HD12 HT12 [DP XP].
    unfold CPREx, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct DP as (HR & HL & HND & HAUX & HSPB & (SC & ST & LOD & MI & SAP & TPR) & (EC & EAP & ESY) & HSCH & HATOP & HBRK).
    destruct XP as (Etp & S16 & RA & FRM & B47 & PR & LOC & SCH & AN & AT & CFG & IDS).
    split.
    - refine (conj HR (conj HL (conj HND (conj HAUX (conj HSPB (conj _ (conj _ (conj HSCH (conj HATOP HBRK))))))))).
      + refine (conj SC (conj ST (conj _ (conj MI (conj _ TPR))))).
        * clear - LOD HD12. lia.
        * destruct SAP as [S|S]; [left; clear - S HD12; lia| right; exact S].
      + refine (conj EC (conj _ ESY)).
        destruct EAP as [S|S]; [left; clear - S HD12; lia| right; exact S].
    - refine (conj Etp (conj S16 (conj RA (conj FRM (conj B47 (conj PR (conj LOC (conj SCH (conj AN (conj _ (conj CFG IDS))))))))))).
      clear - AT HT12. lia.
  Qed.
  Definition CPOST5 := GzCompDirU.comp_c_post5 AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU DR IR.

   
  Definition GPAT (m : word -> option byte) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block)
      (sp tp : word) (p : Z) (g : GzStateS.gzst) (ext : list Z) : Prop :=
    forall a, GzStateS.gz_next_in g = GzStateS.GpAt a -> 0 < GzStateS.gz_avail_in g ->
      0 < a /\ GzStateS.gz_avail_in g < 2 ^ 31 /\ a + GzStateS.gz_avail_in g < 2 ^ 63
      /\ Mem.bytes_at DUSImg.psegsUS m a (GzStateP.zbytes (GzWrite_m.zfirst (GzStateS.gz_avail_in g) ext))
      /\ GzWrite_m.byte_list ext
      /\ GzStateS.gz_avail_in g <= Z.of_nat (length ext)
      /\ GzCallP.gz_str_kept AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU LB sp tp a
           (GzStateS.gz_avail_in g)
      /\ (forall x, a <= x < a + GzStateS.gz_avail_in g ->
            ~ GzStateP.gzfp (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL) p g x).

   
  Definition GPATm (m : word -> option byte) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block)
      (sp tp : word) (p : Z) (g : GzStateS.gzst) (ext : list Z) : Prop :=
    forall a, GzStateS.gz_next_in g = GzStateS.GpAt a -> 0 < GzStateS.gz_avail_in g ->
      0 < a /\ GzStateS.gz_avail_in g < 2 ^ 31 /\ a + GzStateS.gz_avail_in g < 2 ^ 63
      /\ Mem.bytes_at DUSImg.psegsUS m a (map (Z_to_bv 8) (GzWrite_m.zfirst (GzStateS.gz_avail_in g) ext))
      /\ GzWrite_m.byte_list ext
      /\ GzStateS.gz_avail_in g <= Z.of_nat (length ext)
      /\ GzCallP.gz_str_kept AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU LB sp tp a
           (GzStateS.gz_avail_in g)
      /\ (forall x, a <= x < a + GzStateS.gz_avail_in g ->
            ~ GzStateP.gzfp (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL) p g x).

  

  Definition CEG (LB : list block) (sp tp : word) (L : N -> option block) (p : Z) (g : GzStateS.gzst) : Prop :=
    forall a, GzStateS.gz_next_in g = GzStateS.GpAt a -> GzStateS.gz_avail_in g = 0 ->
      a = 0 \/ (exists n0, 0 < n0 /\ 0 < a /\ a + n0 < 2 ^ 63
                /\ GzCallP.gz_str_kept AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU LB sp tp a n0
                /\ (forall x, a <= x < a + n0 -> ~ GzStateP.gzfp L p g x)).

   
  Hypothesis H_DEFLU : @GzDeflCallSU.gz_deflate_stmtU rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
  Hypothesis H_DRSTU : @GzDeflCallSU.gz_deflateReset_stmtU rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.

  

  Lemma HDEFLF : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
      (F : bvmap 5 word) (fc : bv 32) (m m1 : word -> option byte) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (p : Z) (g : GzStateS.gzst)
      (flush : Z) (ext : list Z) (lo B : Z) (j : list byte),
    GzWriteS.gz_whandle_c DUSImg.psegsUS GzCallConcU.gzc_bmapU DR IR m d LBL p g ->
    CPREx (D - 96) T m st d LB LBL ra sp tp fc lo B ->
    GzCompDirU.comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
    GzStateS.gz_size g <> 0 -> GzStateS.gz_direct g = 0 -> 0 <= flush <= 5 -> bv_signed y18 = flush ->
    GPATm m d LB LBL sp tp p g ext ->
    ((forall a, GzStateS.gz_next_in g <> GzStateS.GpAt a) \/ GzStateS.gz_avail_in g = 0 -> ext = []) ->
    CEG LB sp tp (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL) p g ->
    (GzStateS.gz_finish g <> 0 -> lo <= bv_unsigned sp - 96 - (D - 96)) ->
    implM DUSImg.psegsUS (GzWriteS.gz_comp_z g ext flush d) st
      (CPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
          F (wz GzCompDirU.CU.CP_ec) fc None m1 (seg_rom DUSImg.psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
      F fc m m1 st d LB LBL p g flush ext lo B j WHC PRE HO SZ DN FL Y18 GA EX CE ROOM.
    eapply (@GzCompFinU.comp_body_defl rc AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
              GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
              GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
              DR IR (D - 96) T)
      with (str_out := fun _ _ => True) (GZERROR_STACK_S := 8240).
    all: first
      [ exact WHC | exact PRE | exact HO | exact SZ | exact DN | exact FL | exact Y18 | exact GA | exact EX | exact CE
      | exact ROOM | exact HT | exact H_DEFLU | exact H_DRSTU
      | exact GzCallConcU.gzc_rheap_belowU | exact GzReadFrameHU.gz_defrepC_heap_frame
      | exact GzReadFrameHU.gz_infrepC_heap_frame | exact GzCallConcU.gzc_rheap_frameU | exact GzCallConcU.gzc_rauxv_frameU
      | exact GzCallConcU.gzc_sched_frameU | exact GzCallConcU.gzc_sched_belowU | exact GzCallConcU.gzc_rpres_stkU
      | exact GzCallConcU.gzc_rpres_weakenU | exact LibBlkMap.bmap_In | exact GzCallConcU.gzc_prelro_frameU
      | exact GzRpresLawsU.gz_tls_belowU | exact GzCallConcU.gzc_rpres_transU | exact GzCallConcU.gzc_rpres_listU
      | exact GzCallConcU.gzc_rpres_clientU | exact GzCallConcU.gzc_rclient_aboveU | exact GzCallConcU.gzc_prelro_rpresU
      | exact GzCallConcU.gzc_tls_clientU | exact GzCallConcU.gzc_rpres_blkU | exact GzCallConcU.gzc_heap_apart_xsysU
      | exact GzCallConcU.gzc_rheap_disjU | exact GzRpresLawsU.gz_rheap_tls_U | exact GzCallConcU.gzc_rheap_tsysU
      | exact GzCallConcU.gzc_rauxv_tsysU | exact GzCallConcU.gzc_rpres_xU | exact GzCallConcU.gzc_sched_apart_tsysU
      | exact GzCallConcU.gzc_sched_dstateU | exact GzCallConcU.gzc_tsys_belowU | exact GzCallConcU.gzc_rheap_posU
      | exact F_tramp_sys_write.tramp_sys_writeSU_spec | exact F_strerror.strerrorSU_spec
      | exact (fun _ _ _ _ => I) | exact GzRheapRoU.gzc_rheap_not_roU | exact GzCallConcU.gzc_bmap_keepU
      | exact GzBmapLawsInstP.bmap_lookup_inst | exact GzBmapLawsInstP.rheap_nodup_U
      | exact (GzErrorSpecDSU.gz_error_spec_sU_stmtD_U strlen_spec_r2_proof.strlen_spec_r2 RF_mallocE.rmalloc_spec_e
                 SnprintfDynSUL_proof.snprintf_dyn_proofSUL RF_freeE.rfree_spec_e (fun _ _ => True) 8240 ltac:(lia))
      | exact GzCompLawsU.gz_rheap_align_U | exact GzCompLawsU.gz_errno_nonnull_U' | exact GzCompLawsU.gz_errno_align_U
      | exact GzRheapGapU.GZ_RHEAP_GAP_U | exact GzRheapApartU.gz_rheap_imgU | exact (fun _ H => H)
      | exact GzCallConcU.gzc_rclient_monoU | exact GzRclientSplitU.gz_rclient_splitU
      | exact GzRclientNotLblSU.gz_rclient_not_lbl_SU
      | exact GzDloopFuel.comp_fl_endsx_okx
      | exact GzDrstBridgeU.gzrep_drst_dU
      | exact GzDeflBridgeU.gzrep_dcall_pre_dU | exact GzDeflBridgeU.gzrep_dupd_dU | exact GzDeflBridgeU.gz_dwin_apart_dU
      | exact GzDeflBridgeU.gz_stk_apart_dU | exact GzDeflBridgeU.gz_outp_below_dU
      | (clear - HD; unfold ZdStmtDU.ZD_STACK_U; lia) | (clear - HD; lia) ].
  Qed.

  

  Lemma HDEFL : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
      (F : bvmap 5 word) (fc : bv 32) (m m1 : word -> option byte) (st : PState) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
      (LB LBL : list block) (p : Z) (g : GzStateS.gzst) (flush : Z) (lo B : Z) (j : list byte) (q : Z),
    GzWriteS.gz_whandle_c DUSImg.psegsUS GzCallConcU.gzc_bmapU DR IR m d LBL p g ->
    CPREx (D - 96) T m st d LB LBL ra sp tp fc lo B ->
    GzCompDirU.comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
    GzStateS.gz_size g <> 0 -> GzStateS.gz_direct g = 0 ->
    (GzStateS.gz_next_in g = GzStateS.GpBuf q \/
     (GzStateS.gz_next_in g = GzStateS.GpAt 0 /\ GzStateS.gz_avail_in g = 0 /\ q = 0)) ->
    0 <= flush <= 5 -> bv_signed y18 = flush ->
    (GzStateS.gz_finish g <> 0 -> lo <= bv_unsigned sp - 96 - (D - 96)) ->
    implM DUSImg.psegsUS (GzWriteS.gz_comp_z g [] flush d) st
      (CPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
          F (wz GzCompDirU.CU.CP_ec) fc None m1 (seg_rom DUSImg.psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 st d LB LBL p g flush lo B j q WHC PRE HO SZ D0 HQ Hfl HF ROOM.
    apply (HDEFLF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
             F fc m m1 st d LB LBL p g flush [] lo B j WHC PRE HO SZ D0 Hfl HF); [| intros _; reflexivity | | exact ROOM].
    - intros a NA AP. exfalso.
      destruct HQ as [NQ|(NQ & A0 & _)]; rewrite NA in NQ; [discriminate NQ|]. clear - A0 AP. lia.
    - intros a NA _. left.
      destruct HQ as [NQ|(NQ & _ & _)]; rewrite NA in NQ; [discriminate NQ| injection NQ as ->; reflexivity].
  Qed.

   
  Lemma wa_val : forall a, 0 <= a < 2^64 -> bv_unsigned (wa a) = a.
  Proof. intros a Ha. unfold wa. apply unsigned_lit. lia. Qed.

  Lemma state_bounds : forall m st d LB LBL ra sp tp fc lo B p g,
    GzWriteS.gz_whandle DUSImg.psegsUS GzCallConcU.gzc_bmapU DR IR m d LBL p g -> CPRE m st d LB LBL ra sp tp fc lo B ->
    0 < p /\ p + 248 <= ATOP.
  Proof.
    intros m st d LB LBL ra sp tp fc lo B p g HW PRE.
    pose proof HW as (_ & Hrep & _ & _ & HIH).
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (GzStateS.gz_self g) ltac:(unfold GzStateS.gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    pose proof PRE as [DP _]. destruct DP as (RH & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RH
                  ltac:(apply in_or_app; right; exact Ik')) as (A0 & _ & N0 & AT & _).
    clear - A0 N0 AT Eka Hks. lia.
  Qed.

   
  Lemma strict_nextin : forall m d LBL p g,
    GzWriteS.gz_whandle DUSImg.psegsUS GzCallConcU.gzc_bmapU DR IR m d LBL p g -> GzStateS.gz_size g <> 0 ->
    exists q, GzStateS.gz_next_in g = GzStateS.GpBuf q \/
              (GzStateS.gz_next_in g = GzStateS.GpAt 0 /\ GzStateS.gz_avail_in g = 0 /\ q = 0).
  Proof.
    intros m d LBL p g HW SZ.
    pose proof HW as (_ & _ & _ & (W & _) & _).
    pose proof (proj1 W) as W0. unfold GzWrite_m.gz_wok in W0.
    destruct W0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
    destruct (W10 SZ) as (_ & _ & NIC & _).
    destruct NIC as [(A0 & [E|(q & E & _)])|(q & E & _)].
    - exists 0. right. split; [exact E| split; [exact A0| reflexivity]].
    - exists q. left. exact E.
    - exists q. left. exact E.
  Qed.

  

  Lemma comp_body_c : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
      (F : bvmap 5 word) (fc : bv 32) (m m1 : word -> option byte) (st : PState) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
      (LB LBL : list block) (p : Z) (g : GzStateS.gzst) (flush : Z) (lo B : Z) (j : list byte),
    GzWriteS.gz_whandle DUSImg.psegsUS GzCallConcU.gzc_bmapU DR IR m d LBL p g ->
    CPRE m st d LB LBL ra sp tp fc lo B ->
    GzCompDirU.comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
    GzStateS.gz_size g <> 0 -> bv_signed y18 = flush -> 0 <= flush <= 5 ->
    implM DUSImg.psegsUS (GzWriteS.gz_comp_z g [] flush d) st
      (CPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
          F (wz GzCompDirU.CU.CP_58) fc None m1 (seg_rom DUSImg.psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 st d LB LBL p g flush lo B j WH PRE HO SZ HF Hfl.
    pose proof (GzWriteS.gz_whandle_whandle_c _ _ _ _ m d LBL p g WH) as WHC.
    pose proof (GzCompDirU.comp_strict_gpbuf _ _ _ m d LBL p g WH SZ) as HNQ.
    destruct (Z.eq_dec (GzStateS.gz_direct g) 0) as [D0|DN].
    - pose proof WH as (_ & REP & _).
      destruct (GzCompDirU.comp_fields _ _ m _ p g REP) as (_ & C64 & _ & _).
      rewrite D0 in C64.
      destruct (state_bounds m st d LB LBL ra sp tp fc lo B p g WH PRE) as (P0 & PAT).
      pose proof (@ATOP_hi rc) as AH.
      pose proof PRE as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & _ & _) & _ & _ & HATOP & _) & _).
      destruct HO as (MU & WM & MI & ST & FR).
      refine (implM_evt DUSImg.psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      apply (GzCompDirU.CU.cp_d0 _ p m1); [exact P0| clear - PAT AH; lia| |].
      + apply (GzStateP.rw_cells_agree DUSImg.psegsUS m m1 _ _ C64 WM).
        intros a Ha. change (Z.of_nat (cells_size [C4 (wz 0)])) with 4 in Ha.
        apply MU. cbn [Frame.outside]. rewrite (wa_val a) by (clear - Ha P0 PAT AH; lia).
        split; [clear - Ha PAT HATOP LOD HD; lia| exact I].
      + apply evt_done.
        destruct (strict_nextin m d LBL p g WH SZ) as (q & HQ).
        assert (ROOM : GzStateS.gz_finish g <> 0 -> lo <= bv_unsigned sp - 96 - (D - 96))
          by (intros _; clear - LOD; lia).
        exact (HDEFL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
                 F fc m m1 st d LB LBL p g flush lo B j q WHC
                 (cpre_mono D T (D - 96) T m st d LB LBL ra sp tp fc lo B ltac:(lia) ltac:(lia) PRE)
                 (conj MU (conj WM (conj MI (conj ST FR)))) SZ D0 HQ Hfl HF ROOM).
    - exact (comp_body_dir_c ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
               F fc m m1 st d LB LBL p g flush [] lo B j WHC PRE HO SZ DN HNQ).
  Qed.

   
  Lemma comp_at_bufs_c :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : PState)
           (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (p : Z) (g : GzStateS.gzst)
           (flush : Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 ->
      GzWriteS.gz_whandle DUSImg.psegsUS GzCallConcU.gzc_bmapU DR IR m d LBL p g -> GzStateS.gz_size g <> 0 ->
      CPRE m st d LB LBL ra sp tp fc lo B ->
      implM DUSImg.psegsUS (GzWriteS.gz_comp_z g [] flush d) st
        (CPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrUS.f_gz_comp) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g flush lo B HA0 HA1 Hfl WH SZ PRE.
    refine (implM_evt DUSImg.psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    apply (@GzCompDirU.comp_entry_prologue rc AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
             GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
             GzCallConcU.gzc_prelro0U DR IR D T ltac:(clear - HD; lia) GzCallConcU.gzc_rheap_belowU
             GzCallConcU.gzc_rheap_posU GzCompLawsU.gz_rheap_align_U _
             ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g lo B HA0 (GzWriteS.gz_whandle_whandle_c _ _ _ _ m d LBL p g WH) PRE SZ).
    intros m1 j HO.
    exact (comp_body_c ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             ra t0 t1 t2 s1 (wz (GzStateS.gz_size g)) a1 a2 a3 a4 a5 a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6
             F fc m m1 st d LB LBL p g flush lo B j WH PRE HO SZ HA1 Hfl).
  Qed.

   
  Lemma strict_ext_nil : forall m d LBL p g (ext : list Z),
    GzWriteS.gz_whandle DUSImg.psegsUS GzCallConcU.gzc_bmapU DR IR m d LBL p g ->
    (((forall a, GzStateS.gz_next_in g <> GzStateS.GpAt a) \/ GzStateS.gz_avail_in g = 0) -> ext = []) -> ext = [].
  Proof.
    intros m d LBL p g ext HW HE. apply HE.
    pose proof HW as (_ & (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      _ & _ & _ & _ & _ & _ & Hr & _) & _ & (W & _) & _).
    assert (AV0 : 0 <= GzStateS.gz_avail_in g)
      by (unfold GzStateS.gz_ranges, GzStateS.gz_u32 in Hr; clear - Hr; repeat match goal with H : _ /\ _ |- _ => destruct H end; lia).
    destruct (GzStateS.gz_next_in g) eqn:E.
    all: first [ left; intros a' Ea'; discriminate Ea'
               | right; destruct (Z.eq_dec (GzStateS.gz_avail_in g) 0) as [Z0|ZN]; [exact Z0|];
                 exfalso; apply (wok_gpat0_c g _ (proj1 W) E); clear - AV0 ZN; lia ].
  Qed.

   
   
   

  

  Lemma HDIRAT : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
      (F : bvmap 5 word) (fc : bv 32) (m m1 : word -> option byte) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (p : Z) (g : GzStateS.gzst)
      (flush : Z) (ext : list Z) (lo B : Z) (j : list byte) (a : Z),
    GzWriteS.gz_whandle_c DUSImg.psegsUS GzCallConcU.gzc_bmapU DR IR m d LBL p g ->
    CPRE m st d LB LBL ra sp tp fc lo B ->
    GzCompDirU.comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
    GzStateS.gz_size g <> 0 -> GzStateS.gz_direct g <> 0 ->
    GzStateS.gz_next_in g = GzStateS.GpAt a -> 0 < GzStateS.gz_avail_in g ->
    0 < a -> GzStateS.gz_avail_in g < 2 ^ 31 -> a + GzStateS.gz_avail_in g < 2 ^ 63 ->
    Mem.bytes_at DUSImg.psegsUS m a (GzStateP.zbytes (GzWrite_m.zfirst (GzStateS.gz_avail_in g) ext)) ->
    GzWrite_m.byte_list ext ->
    GzStateS.gz_avail_in g <= Z.of_nat (length ext) ->
    GzCallP.gz_str_kept AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU LB sp tp a
      (GzStateS.gz_avail_in g) ->
    (forall x, a <= x < a + GzStateS.gz_avail_in g ->
       ~ GzStateP.gzfp (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL) p g x) ->
    implM DUSImg.psegsUS (GzWriteS.gz_comp_z g ext flush d) st
      (CPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
          F (wz GzCompDirU.CU.CP_58) fc None m1 (seg_rom DUSImg.psegsUS)).
  Proof.
    exact (@GzCompDirAtU.comp_body_dirAt rc AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      D T ltac:(clear - HD; lia) HT
      GzCallConcU.gzc_rheap_belowU
      GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
      GzCallConcU.gzc_rpres_stkU GzCallConcU.gzc_rpres_weakenU LibBlkMap.bmap_In GzCallConcU.gzc_prelro_frameU
      GzRpresLawsU.gz_tls_belowU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_listU GzCallConcU.gzc_rpres_clientU
      GzCallConcU.gzc_rclient_aboveU GzCallConcU.gzc_prelro_rpresU GzCallConcU.gzc_tls_clientU GzCallConcU.gzc_rpres_blkU
      GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rheap_disjU GzRpresLawsU.gz_rheap_tls_U GzCallConcU.gzc_rheap_tsysU
      GzCallConcU.gzc_rauxv_tsysU GzCallConcU.gzc_rpres_xU GzCallConcU.gzc_sched_apart_tsysU GzCallConcU.gzc_sched_dstateU
      GzCallConcU.gzc_tsys_belowU GzCallConcU.gzc_rheap_posU
      F_tramp_sys_write.tramp_sys_writeSU_spec F_strerror.strerrorSU_spec
      (fun _ _ => True) 8240 ltac:(clear - HD; lia) (fun _ _ _ _ => I)
      GzRheapRoU.gzc_rheap_not_roU GzCallConcU.gzc_bmap_keepU GzBmapLawsInstP.bmap_lookup_inst
      GzBmapLawsInstP.rheap_nodup_U
      (GzErrorSpecDSU.gz_error_spec_sU_stmtD_U strlen_spec_r2_proof.strlen_spec_r2 RF_mallocE.rmalloc_spec_e
         SnprintfDynSUL_proof.snprintf_dyn_proofSUL RF_freeE.rfree_spec_e (fun _ _ => True) 8240 ltac:(lia))
      GzCompLawsU.gz_rheap_align_U GzCompLawsU.gz_errno_nonnull_U' GzCompLawsU.gz_errno_align_U
      GzRclientSplitU.gz_rclient_splitU).
  Qed.

   
  Lemma state_bounds_c : forall m st d LB LBL ra sp tp fc lo B p g,
    GzWriteS.gz_whandle_c DUSImg.psegsUS GzCallConcU.gzc_bmapU DR IR m d LBL p g -> CPRE m st d LB LBL ra sp tp fc lo B ->
    0 < p /\ p + 248 <= ATOP.
  Proof.
    intros m st d LB LBL ra sp tp fc lo B p g HW PRE.
    pose proof HW as (_ & Hrep & _ & _ & HIH).
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (GzStateS.gz_self g) ltac:(unfold GzStateS.gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    pose proof PRE as [DP _]. destruct DP as (RH & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RH
                  ltac:(apply in_or_app; right; exact Ik')) as (A0 & _ & N0 & AT & _).
    clear - A0 N0 AT Eka Hks. lia.
  Qed.

  

  Lemma comp_body_cc : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
      (F : bvmap 5 word) (fc : bv 32) (m m1 : word -> option byte) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (p : Z) (g : GzStateS.gzst)
      (flush : Z) (ext : list Z) (lo B : Z) (j : list byte),
    GzWriteS.gz_whandle_c DUSImg.psegsUS GzCallConcU.gzc_bmapU DR IR m d LBL p g ->
    CPRE m st d LB LBL ra sp tp fc lo B ->
    GzCompDirU.comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
    GzStateS.gz_size g <> 0 -> bv_signed y18 = flush -> 0 <= flush <= 5 ->
    GPAT m d LB LBL sp tp p g ext ->
    ((forall a, GzStateS.gz_next_in g <> GzStateS.GpAt a) \/ GzStateS.gz_avail_in g = 0 -> ext = []) ->
    (forall a, GzStateS.gz_next_in g = GzStateS.GpAt a -> GzStateS.gz_avail_in g = 0 -> a = 0) ->
    implM DUSImg.psegsUS (GzWriteS.gz_comp_z g ext flush d) st
      (CPOST5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
          F (wz GzCompDirU.CU.CP_58) fc None m1 (seg_rom DUSImg.psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 st d LB LBL p g flush ext lo B j WH PRE HO SZ HF Hfl HGA HE HEF.
    destruct (Z.eq_dec (GzStateS.gz_direct g) 0) as [D0|DN].
    - pose proof WH as (_ & REP & _).
      destruct (GzCompDirU.comp_fields _ _ m _ p g REP) as (_ & C64 & _ & _).
      rewrite D0 in C64.
      destruct (state_bounds_c m st d LB LBL ra sp tp fc lo B p g WH PRE) as (P0 & PAT).
      pose proof (@ATOP_hi rc) as AH.
      pose proof PRE as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & _ & _) & _ & _ & HATOP & _) & _).
      destruct HO as (MU & WM & MI & ST & FR).
      refine (implM_evt DUSImg.psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      apply (GzCompDirU.CU.cp_d0 _ p m1); [exact P0| clear - PAT AH; lia| |].
      + apply (GzStateP.rw_cells_agree DUSImg.psegsUS m m1 _ _ C64 WM).
        intros a Ha. change (Z.of_nat (cells_size [C4 (wz 0)])) with 4 in Ha.
        apply MU. cbn [Frame.outside]. rewrite (wa_val a) by (clear - Ha P0 PAT AH; lia).
        split; [clear - Ha PAT HATOP LOD HD; lia| exact I].
      + apply evt_done.
        assert (ROOM : GzStateS.gz_finish g <> 0 -> lo <= bv_unsigned sp - 96 - (D - 96))
          by (intros _; clear - LOD; lia).
        assert (CE : CEG LB sp tp (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL) p g)
          by (intros a NA A0; left; exact (HEF a NA A0)).
        exact (HDEFLF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
                 F fc m m1 st d LB LBL p g flush ext lo B j WH
                 (cpre_mono D T (D - 96) T m st d LB LBL ra sp tp fc lo B ltac:(lia) ltac:(lia) PRE)
                 (conj MU (conj WM (conj MI (conj ST FR)))) SZ D0 Hfl HF HGA HE CE ROOM).
    - pose proof WH as (_ & (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        _ & _ & _ & _ & _ & _ & Hr & _) & _).
      assert (AV0 : 0 <= GzStateS.gz_avail_in g)
        by (unfold GzStateS.gz_ranges, GzStateS.gz_u32 in Hr; clear - Hr;
            repeat match goal with H : _ /\ _ |- _ => destruct H end; lia).
      destruct (GzStateS.gz_next_in g) as [q|a] eqn:NI.
      + exact (comp_body_dir_c ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
                 F fc m m1 st d LB LBL p g flush ext lo B j WH PRE HO SZ DN (fun _ => ex_intro _ q NI)).
      + destruct (Z.eq_dec (GzStateS.gz_avail_in g) 0) as [A0|AN].
        * exact (comp_body_dir_c ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
                   F fc m m1 st d LB LBL p g flush ext lo B j WH PRE HO SZ DN (fun H => False_ind _ (H A0))).
        * assert (AP : 0 < GzStateS.gz_avail_in g) by (clear - AV0 AN; lia).
          destruct (HGA a NI AP) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
          exact (HDIRAT ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
                   F fc m m1 st d LB LBL p g flush ext lo B j a WH PRE HO SZ DN NI AP G1 G2 G3 G4 G5 G6 G7 G8).
  Qed.

   
  Theorem zcomp_at5U_bufs_c :
    @GzWriteAtSU.zcomp_at5U_bufs rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU DR IR D T.
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g flush ext lo B HA0 HA1 Hfl HW SZ _ HE PRE.
    pose proof (strict_ext_nil m d LBL p g ext HW HE) as ->.
    exact (comp_at_bufs_c ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g flush lo B HA0 HA1 Hfl HW SZ PRE).
  Qed.

  

  Theorem zcomp_body_at5U_inst :
    @GzCompGenU.zcomp_body_at5U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U DR IR D T.
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
      F fc m m1 j st d LB LBL p g flush ext lo B HF Hfl WH SZ HE PRE MU WM MI ST FR.
    subst ext.
    exact (comp_body_c ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
             F fc m m1 st d LB LBL p g flush lo B j WH PRE (conj MU (conj WM (conj MI (conj ST FR)))) SZ HF Hfl).
  Qed.

  

  Theorem zcomp_body_at5U_c_inst :
    @GzCompAtCU.zcomp_body_at5U_c rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU DR IR D T.
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
      F fc m m1 j st d LB LBL p g flush ext lo B HF Hfl WH SZ HGA HEu HE PRE MU WM MI ST FR.
    exact (comp_body_cc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
             F fc m m1 st d LB LBL p g flush ext lo B j WH PRE (conj MU (conj WM (conj MI (conj ST FR)))) SZ HF Hfl
             HGA HE HEu).
  Qed.
End GzCompAtU.
