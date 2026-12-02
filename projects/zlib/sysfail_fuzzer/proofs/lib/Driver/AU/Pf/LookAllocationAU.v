(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM GzErrorS GzReadLfrS GzReadRun SysState DslZlibS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzOpenSAU GzCallInstSAU GzCallAU GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU GzipOpenAllocateAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookFirstMallocAU LookSecondMallocAU LookMallocReturnAU GzCloseKitAU.
Import ListNotations.
Module Pure := GzLookAllocU.
Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Walk := GzLookWalkPfAU.
Module Alloc := GzipOpenAllocateAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Engine := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module EK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Allocations.

  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
  #[local] Abbreviation site := (AddrAUS.f_gz_look + 468).

  #[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
  #[local] Abbreviation lift f := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 f).
  #[local] Abbreviation rep := (GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  Local Lemma sequence {A B : Type} (f : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
      (k : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B) d R st Q ms :
    Pure.tot (f hk0) -> (forall a, Pure.tot (k a hk0)) -> (forall a, GzReadLfrS.lf (k a hk0)) ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    Engine.implMDA R (lift f d) st (fun r st1 R1 ms1 => Engine.implMDA R1 (lift (k (fst r)) (snd r)) st1 Q ms1) ms ->
    Engine.implMDA R (lift (fun hk => ZIface.sbind (f hk) (fun a => k a hk)) d) st Q ms.
  Proof.
    intros total rest framed wf machine.
    destruct (total (ZHooksS.gs0 d) wf) as (a & [tick sched cfg sys errno log] & run & S & C0 & wf1).
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs0] in S,C0. subst sched cfg.
    destruct (rest a (ZHooksS.mkGS tick (DState.d_sched32 d) (DState.d_cfg d) sys errno []) wf1)
      as (b & [tick2 sched2 cfg2 sys2 errno2 log2] & run2 & S2 & C2 & _).
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2,C2. subst sched2 cfg2.
    eapply (GzCloseKitAU.gzk_seqAU resv);[exact run| |exact machine].
    intro l. exact (framed _ _ _ _ run2 l).
  Qed.

  Lemma fresh D L R st d lb lbl fk lo B p g ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Q :
    112 + AB.AMALLOC_STACK <= D -> bv_unsigned a0=p -> gz_size g=0 ->
    pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
    rep m (LibBlkMapA.bmapA (DState.d_blocks d) lbl) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) lbl) g (lb++lbl) ->
    GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    (forall j ri i d1 lbl1 st1 R1 m1 ro d2 st2 R2 ms2 mx,
      post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc B R1 ->
      pre D 3 L R1 m1 st1 d1 lb lbl1 fk (wz site) sp tp fc lo B -> pin m1 tp ->
      GzCallAU.gz_bkeepA d d1 lbl (fun _=>False) -> GzCallAU.gz_lkeepA d d1 lbl lbl1 ->
      GzMallocCalleeSAU.malloc_resA (gz_want g) d lbl ri i d1 lbl1 m1 ->
      Walk.glk_st_preAU p m1 R1 (bv_unsigned sp) lo (Walk.glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
      rw_cells psegsAUS mx (p+48) [C8 (wz i)] -> munch [(p+48,p+56)] m1 mx ->
      Walk.glk_st_postAU m1 mx (bv_unsigned sp) lo (Walk.glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
      Alloc.outcome (2*gz_want g) (wz site) (wz (bv_unsigned sp-112)) gp tp (wz p) (wz (p+136))
        (wz (p+40)) (wz (p+48)) s4 (wz (p+44)) (wz SHB) (wz 0) (wz (shadow_of p+5)) (wz (shadow_of p+6)) s10 (wz (shadow_of p+5)) F fc L R1 mx d1 lb lbl1 fk lo B (ro,d2) st2 R2 ms2 ->
      Engine.implMDA R2 (lift (Pure.la_cases g ri ro) d2) st2 Q ms2) ->
    Engine.implMDA R (lift (fun hk => GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_gz_look) fc None m (seg_rom psegsAUS)).
  Proof.
    intros depth arg zero entry locale handle heap read msg wf continuation.
    pose proof (GzReadM.gz_rhinv_want g read) as [range _].
    assert (small : (2*gz_want g) mod 4294967296 = 2*gz_want g) by (apply Z.mod_small;lia).
    apply (GzCloseKitAU.gzk_run_eqAU resv R _
      (fun hk => ZIface.sbind (ZHooksS.gh_malloc hk (gz_want g)) (fun ri =>
        ZIface.sbind (ZHooksS.gh_malloc hk (2*gz_want g)) (fun ro => Pure.la_cases g ri ro hk)))).
    { rewrite <-small. apply Pure.la_split0;exact zero. }
    apply (sequence (fun hk => ZHooksS.gh_malloc hk (gz_want g))
      (fun ri hk => ZIface.sbind (ZHooksS.gh_malloc hk (2*gz_want g)) (fun ro => Pure.la_cases g ri ro hk))).
    - apply Pure.tot_malloc;lia.
    - intro ri. apply Pure.tot_bind;[apply Pure.tot_malloc;lia|intro ro;apply Pure.la_cases_tot;exact msg].
    - intro ri. apply GzReadLfrS.lf_bind;[apply GzReadLfrS.lf_malloc|intro ro;apply Pure.la_cases_lf].
    - exact wf.
    - eapply EK.implMDA_mono;[eapply (LookFirstMallocAU.allocate resv);eassumption|].
      intros [ri d1] st1 R1 ms1 (j & saved & changed & stacked & first).
      destruct first as (r5 & r6 & r7 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r28 & r29 & r30 & r31 &
        m1 & lbl1 & i & -> & returned & bk & lk & result).
      destruct (LookMallocReturnAU.resume resv D L R R1 st st1 d d1 lb lbl lbl1 fk ra sp tp fc fc lo B a0 p g m saved m1 (Walk.glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
        depth arg eq_refl entry handle heap read changed stacked returned) as (outer & support & wantcell & old & oldcell).
      destruct (LookSecondMallocAU.next resv D L R R1 st d st1 d1 lb lbl lbl1 fk ra sp tp fc fc lo B m m1 _ ri i
        ltac:(unfold AB.AMALLOC_STACK in depth;lia) entry locale outer result) as (ready & pin1).
      pose proof handle as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2
        & (self & lookup & address & capacity) & _).
      pose proof (LibBlkMapA.bmapA_In _ _ _ _ lookup) as listed.
      assert (member : In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl1 fk)).
      { apply in_or_app;left;apply in_map;apply in_or_app;right.
        destruct outer as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & keep & _) _].
        destruct (keep self listed) as [present|drop];[exact present|exfalso;apply (drop p);lia]. }
      assert (wf1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))).
      { destruct ri as [[b bytes]|];[destruct result as (_ & _ & _ & _ & fresh & contents & _ & _ & _ & -> & _)
          |destruct result as (_ & _ & ->)];exact wf. }
      cbn [fst snd]. apply (sequence (fun hk => ZHooksS.gh_malloc hk (2*gz_want g)) (fun ro hk => Pure.la_cases g ri ro hk)).
      + apply Pure.tot_malloc;lia.
      + intro ro;apply Pure.la_cases_tot;exact msg.
      + intro ro;apply Pure.la_cases_lf.
      + exact wf1.
      + eapply EK.implMDA_mono.
        * pose proof (LookSecondMallocAU.allocate resv D L R1 st1 d1 lb lbl1 fk ra sp gp tp fc lo B self p (gz_want g) i (wz old)
            (wz (p+40)) s3 s4 (wz 0) (wz (shadow_of p+5)) s9 s10 (wz (AddrAUS.f_gz_look+420)) r5 r6 r7 r11 r12 r13 r14 r15 r16 r17 r28 r29 r30 r31
            F m1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j depth range ready member address capacity support oldcell wantcell) as allocated.
          unfold Walk.glk_msAU in allocated.
          assert (even_pc : ret_pc (wz (AddrAUS.f_gz_look+420)) = wz (AddrAUS.f_gz_look+420)) by (apply bv_eq;reflexivity).
          rewrite even_pc. exact allocated.
        * intros [ro d2] st2 R2 ms2 (mx & pointer & changed2 & saved2 & second). cbn [fst snd].
          eapply continuation;eassumption.
  Qed.
End Allocations.
