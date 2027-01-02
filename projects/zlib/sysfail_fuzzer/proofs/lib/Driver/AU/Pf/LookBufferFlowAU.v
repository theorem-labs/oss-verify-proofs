(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM GzErrorS GzReadRun SysState DslZlibS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzOpenSAU GzCallInstSAU GzCallAU GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLookWalkPfAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LookAllocationAU LookBufferDecisionAU LookBufferReadyAU LookFieldMemoryAU LookBufferReleaseAU BufferContractAU.
Import ListNotations.
Module Pure := GzLookAllocU.
Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Walk := GzLookWalkPfAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Engine := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Flow.

  Context {rc : runConstT} (resv : list (Z * Z)).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => H.aresv_ok L resv)).
  #[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
  #[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
  #[local] Abbreviation site := (AddrAUS.f_gz_look + 468).

  #[local] Abbreviation lift f := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 f).
  #[local] Abbreviation rep := (GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

  Definition both {A B : Type} (i : option A) (o : option B) :=
    match i,o with Some _,Some _=>true |_,_=>false end.

   
  Definition destination (init : bool) p g i o (sp : word) gp tp s7 F fc m2 (state : machine_state) m3 : Prop :=
    let q := bv_unsigned sp-112 in
    if init then
      exists r0 r1 r2 v4 v5 v6 v7 r3 r4 r5 r6,
        state=Walk.glk_msAU AddrAUS.f_inflateInit2_ p (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44)) s7 (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) (wz (AddrAUS.f_gz_look+676)) gp tp r0 r1 r2
        (wz (p+136)) (wz 31) (wz AddrAUS.d_gzread____str__7) (wz 112) v4 v5 v6 v7 r3 r4 r5 r6 F fc m3 (bv_unsigned sp)
        /\ munch [(p+56,p+64);(p+40,p+44);(p+200,p+208);(p+208,p+216);(p+216,p+224);(p+144,p+148);(p+136,p+144)] m2 m3 /\ wmono psegsAUS m2 m3
        /\ rw_cells psegsAUS m3 (p+56) [C8 (wz o)] /\ rw_cells psegsAUS m3 (p+40) [C4 (wz (gz_want g))]
        /\ rw_cells psegsAUS m3 (p+144) [C4 (wz 0)] /\ rw_cells psegsAUS m3 (p+136) [C8 (wz 0)]
        /\ rw_cells psegsAUS m3 (p+200) [C8 (wz 0)] /\ rw_cells psegsAUS m3 (p+208) [C8 (wz 0)]
        /\ rw_cells psegsAUS m3 (p+216) [C8 (wz 0)]
    else
      exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
        state=Walk.glk_msAU AddrAUS.f___interceptor_trampoline_free p (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44)) s7 (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5))
        (wz (AddrAUS.f_gz_look+740)) gp tp t0 t1 t2 (wz o) (wz i) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m3 (bv_unsigned sp)
        /\ munch [(p+56,p+64)] m2 m3 /\ wmono psegsAUS m2 m3
        /\ rw_cells psegsAUS m3 (p+56) [C8 (wz o)] /\ rw_cells psegsAUS m3 (p+48) [C8 (wz i)].

  Lemma run D L R st d lb lbl fk lo B p g ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Q :
    112 + AB.AMALLOC_STACK <= D -> bv_unsigned a0=p -> gz_size g=0 ->
    pre D GzReadP.GZLOOK_TICKS_S L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
    rep m (LibBlkMapA.bmapA (DState.d_blocks d) lbl) p g ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) lbl) g (lb++lbl) ->
    GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    (forall j ri i d1 lbl1 st1 R1 m1 mx ro o d2 lbl2 st2 R2 m2 m3 state,
      GzMallocCalleeSAU.malloc_resA (gz_want g) d lbl ri i d1 lbl1 m1 ->
      GzMallocCalleeSAU.malloc_resA (2*gz_want g) d1 lbl1 ro o d2 lbl2 m2 ->
      post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m1 lbl1 fc B R1 ->
      munch [(p+48,p+56)] m1 mx -> wmono psegsAUS m1 mx ->
      post AB.AMALLOC_STACK (wz (bv_unsigned sp-112)) tp L R1 lb lbl1 fk (fun _=>False) lo mx st2 d2 m2 lbl2 fc B R2 ->
      post D sp tp L R lb lbl fk (fun a=>p<=a<p+248) lo m st2 d2 m3 lbl2 fc B R2 ->
      pre D 2 L R2 m3 st2 d2 lb lbl2 fk (wz site) sp tp fc lo B -> pin m3 tp ->
      Walk.glk_st_preAU p m3 R2 (bv_unsigned sp) lo (Walk.glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
      destination (both ri ro) p g i o sp gp tp (wz 0) F fc m2 state m3 ->
      Engine.implMDA R2 (lift (Pure.la_cases g ri ro) d2) st2 Q state) ->
    Engine.implMDA R (lift (fun hk => GzReadM.gz_look_alloc (@GzErrorS.gz_error_h) hk g) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz AddrAUS.f_gz_look) fc None m (seg_rom psegsAUS)).
  Proof.
    intros depth arg zero entry locale handle heap read msg wf continuation.
    eapply LookAllocationAU.fresh;[exact depth|exact arg|exact zero|exact entry|exact locale|exact handle|exact heap|exact read|exact msg|exact wf|].
    intros j ri i d1 lbl1 st1 R1 m1 ro d2 st2 R2 state mx first ready pin1 bk1 lk1 a1res raw ptr changed saved second.
    destruct second as (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & m2 & lbl2 & o & -> & inner & bk2 & lk2 & a2res).
    pose proof (GzReadM.gz_rhinv_want g read) as [range _].
    destruct (LookBufferReadyAU.advance resv D L R R1 R2 m m1 mx m2 st st1 st2 d d1 d2 lb lbl lbl1 lbl2 fk ra sp tp fc lo B p g
      (Walk.glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ri i ro o depth eq_refl range entry handle first ready pin1 raw a1res ptr changed saved inner a2res)
      as (cumulative & ready2 & pin2 & raw2 & ptr2 & fields & ib & ob & conditional_i & conditional_o).
    pose proof handle as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2
      & (self & lookup & addr & cap) & _).
    pose proof first as (_ & _ & nd1 & _). pose proof inner as (_ & _ & nd2 & _).
    pose proof (LookBufferReleaseAU.earlier _ _ _ _ _ _ _ _ _ _ lookup a1res nd1) as live1.
    pose proof (LookBufferReleaseAU.earlier _ _ _ _ _ _ _ _ _ _ live1 a2res nd2) as live2.
    assert (member : In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lbl2 fk)).
    { apply in_or_app;left;apply in_map;apply in_or_app;right;eapply LibBlkMapA.bmapA_In;exact live2. }
    assert (even : ret_pc (wz site)=wz site) by (apply bv_eq;reflexivity).
    rewrite even. apply BufferContractAU.implMDA_prefix37.
    pose proof saved as (_ & _ & _ & wm1).
    assert (dispatch : forall init, init=both ri ro ->
      evtF psegsAUS R2 (fun s=>exists m3,
        post D sp tp L R2 lb lbl2 fk (fun a=>p<=a<p+248) lo m2 st2 d2 m3 lbl2 fc B R2
        /\ pre D 2 L R2 m3 st2 d2 lb lbl2 fk (wz site) sp tp fc lo B /\ pin m3 tp
        /\ Walk.glk_st_preAU p m3 R2 (bv_unsigned sp) lo (Walk.glk_savedAU j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
        /\ destination init p g i o sp gp tp (wz 0) F fc m2 s m3) (Walk.glk_msAU (AddrAUS.f_gz_look+468) p (wz (p+40)) (wz (p+48)) s4 (wz (p+44)) (wz 0) (wz (shadow_of p+5)) (wz (shadow_of p+6)) s10 (wz (shadow_of p+5))
        (wz site) gp tp v0 v1 v2 (wz o) w1 w2 w3 w4 w5 w6 w7 v3 v4 v5 v6 F fc m2 (bv_unsigned sp)) ->
      evtF psegsAUS R2 (fun s=> Engine.implMDA R2 (lift (Pure.la_cases g ri ro) d2) st2 Q s) (Walk.glk_msAU (AddrAUS.f_gz_look+468) p (wz (p+40)) (wz (p+48)) s4 (wz (p+44)) (wz 0) (wz (shadow_of p+5)) (wz (shadow_of p+6)) s10 (wz (shadow_of p+5))
        (wz site) gp tp v0 v1 v2 (wz o) w1 w2 w3 w4 w5 w6 w7 v3 v4 v5 v6 F fc m2 (bv_unsigned sp))).
    { intros init -> path. eapply evtF_mono;[exact path|].
      intros s (m3 & step & ready3 & pin3 & raw3 & native).
      eapply continuation;[exact a1res|exact a2res|exact first|exact changed|exact wm1|exact inner| |exact ready3|exact pin3|exact raw3|exact native].
      eapply LookFieldMemoryAU.combine;[exact cumulative|exact step|tauto]. }
    destruct (both ri ro) eqn:choice.
    - assert (pos : 0<i /\ 0<o).
      { destruct ri,ro;cbn in choice,conditional_i,conditional_o;try discriminate;tauto. }
      apply (dispatch true);[reflexivity|].
      eapply evtF_mono.
      { pose proof (LookBufferDecisionAU.granted resv D 2 L R2 st2 d2 lb lbl2 fk (wz site) sp gp tp fc lo B self p g i o m2
          (wz site) (wz (p+40)) s4 (wz 0) s10 v0 v1 v2 w1 w2 w3 w4 w5 w6 w7 v3 v4 v5 v6 F
          ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j
          ltac:(unfold AB.AMALLOC_STACK in depth;lia) ready2 pin2 member addr cap raw2 ptr2 fields ltac:(lia) ltac:(lia) ltac:(lia)) as path.
        exact path. }
      intros s (r0 & r1 & r2 & c4 & c5 & c6 & c7 & r3 & r4 & r5 & r6 & m3 & here & step & next & loc & raw3 & writes).
      exists m3. split;[exact step|]. split;[exact next|]. split;[exact loc|]. split;[exact raw3|].
      exists r0,r1,r2,c4,c5,c6,c7,r3,r4,r5,r6. exact (conj here writes).
    - assert (null : i=0 \/ o=0).
      { destruct ri,ro;cbn in choice,conditional_i,conditional_o;try discriminate;tauto. }
      apply (dispatch false);[reflexivity|].
      eapply evtF_mono.
      { pose proof (LookBufferDecisionAU.failed resv D 2 L R2 st2 d2 lb lbl2 fk (wz site) sp gp tp fc lo B self p g i o m2
          (wz site) (wz (p+40)) s4 (wz 0) s10 v0 v1 v2 w1 w2 w3 w4 w5 w6 w7 v3 v4 v5 v6 F ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j
          ltac:(unfold AB.AMALLOC_STACK in depth;lia) ready2 pin2 member addr cap raw2 ptr2 fields ib ob null) as path. exact path. }
      intros s (m3 & here & step & next & loc & raw3 & writes).
      exists m3. split;[exact step|]. split;[exact next|]. split;[exact loc|]. split;[exact raw3|].
      exists v0,v1,v2,w2,w3,w4,w5,w6,w7,v3,v4,v5,v6. exact (conj here writes).
  Qed.
End Flow.
