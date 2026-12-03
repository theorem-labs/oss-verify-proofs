(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA GzOpenM GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU
  GzRepsCAU GzStateAU GzMallocCalleeSAU GzRclientInstSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA CalleeF6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenGrantedAU GzipOpenAfterAU GzipOpenFreeAU GzipModeStartAU GzipOpenStateAU
  GzipOpenReturnAU GzipOpenRejectedAU GzipOpenSecondAU GzipOpenStoreAU GzipOpenModeAU GzipModeStepAU GzipOpenDeniedAU GzipInitHeadAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module Grant := GzipOpenGrantedAU.
Module Second := GzipOpenSecondAU.
Module OpenMode := GzipOpenModeAU.
Module U := GzOpenWalkU.
Module Start := GzipModeStartAU.
Module Step := GzipModeStepAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Replay.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

#[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
#[local] Abbreviation result := (@GzOpenSAU.gz_open_post_atA rc (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Definition after_path (self : N) path fd gm (r : option (Prog.blk * (Z->Z))) :
  ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (option GzStateS.gzst) :=
  ltac:(let t:=type of (U.lf_k2 self path fd gm r) in lazymatch t with U.lf_ok ?f=>exact f end).

Definition positive D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m lb lbl fk lo B d
    fdw pathw mode self (path : list Z) (v : option (Prog.blk*(Z->Z))) d2 st2 R2 ms :=
  exists gm fresh p last j0 j28 j48 j68 j104 j124 j136 l0 R1 st1 d1,
    GzStateS.gz_mode_of mode=Some gm /\
    d1=DState.sd_alloc_n (DState.sd_t (DState.sd_blocks d ((self,(fst (fst fresh),248))::DState.d_blocks d))
        (GzMallocCalleeSAU.malloc_tA d (DslZlibS.zt_errno (DState.d_t d)))) (DslBytes.m32 (DState.d_alloc_n d+1)) /\
    LibBlkMapA.ab3_addr fresh=p /\ LibBlkMapA.ab3_size fresh=248 /\
    GzCallAU.gz_bkeepA d d1 lbl (fun _=>False) /\ GzCallAU.gz_lkeepA d d1 lbl (fresh::lbl) /\
    Second.returned D sp gp tp F fc fdw pathw gm last (Z.of_nat (length path)+1) p L R m lb lbl fk lo B R1 st1 d1 fresh
      (Step.state_fields gm j0 j28 j48 j68 j104 j124 j136) (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (v,d2) st2 R2 ms.

Lemma denied D T L R R1 R2 m st st1 st2 d d1 d2 lb lbl fk ra sp gp tp fc lo B s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    F b fresh p last fdw pathw gm n j0 j28 j48 j68 j104 j124 j136 l0 ms :
  176+ABase.AFREE_STACK<=D -> 2<=T -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  d1=DState.sd_alloc_n (DState.sd_t (DState.sd_blocks d ((b,(fst (fst fresh),248))::DState.d_blocks d))
        (GzMallocCalleeSAU.malloc_tA d (DslZlibS.zt_errno (DState.d_t d)))) (DslBytes.m32 (DState.d_alloc_n d+1)) ->
  LibBlkMapA.ab3_addr fresh=p -> LibBlkMapA.ab3_size fresh=248 ->
  Second.returned D sp gp tp F fc fdw pathw gm last n p L R m lb lbl fk lo B R1 st1 d1 fresh
    (Step.state_fields gm j0 j28 j48 j68 j104 j124 j136) (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (None,d2) st2 R2 ms ->
  ImplA.implMDA R2 (GzipOpenFreeAU.model resv b (@None GzStateS.gzst) d2) st2
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d) ms.
Proof.
  intros deep ticks entry locale state1 addr size (u0 & u1 & u2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6
    & m2 & lbl2 & va & mlen & -> & prior & child & cp & bk & lk & (-> & -> & state2) & block & fp & fields & frame).
  pose proof entry as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & _) (_ & _ & _ & _ & _ & _ & _ & t0 & tmax & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). set (q:=bv_unsigned sp-176) in *.
  pose proof cp as [(_ & inv & stack & _ & heap & _) _].
  assert (hb : In (GzCallAU.to_ablockS fresh) (GzCallAU.gz_blocksA lb (fresh::lbl) fk)).
  { apply in_or_app;left;apply in_map;apply in_or_app;right;now left. }
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap hb) as (small & _ & top).
  change (ABase.AIMG_HI<=LibBlkMapA.ab3_addr fresh) in small. change (LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh<=ATOP) in top.
  rewrite addr,size in top. rewrite addr in small. unfold ABase.AIMG_HI in small. unfold GzCallAU.GZA_PAGE in floor.
  pose proof (@ATOP_lo rc) as atop. destruct (GzipOpenReturnAU.ranges resv 176 D T L R R2 m st d lb lbl fk ra sp tp fc lo B
    ltac:(unfold ABase.AFREE_STACK in deep;lia) entry (proj1 (proj1 cp))) as (_ & upper & _ & _ & _).
  assert (tick1 : DState.d_alloc_n d1=DState.d_alloc_n d+1).
  { rewrite state1. cbn [DState.d_alloc_n DState.sd_alloc_n]. apply U.m32_small;lia. }
  assert (tick2 : DState.d_alloc_n d2=DState.d_alloc_n d1+1).
  { rewrite state2. cbn [DState.d_alloc_n DState.sd_alloc_n]. apply U.m32_small;lia. }
  apply GzipInitHeadAU.gziA_implMDA_prefix. eapply GzipOpenStoreAU.store; first [eassumption|solve [unfold q,ABase.AFREE_STACK,HIGHMEM_LO in *;lia]|idtac].
  - intros mx r returned regs unw writes writable invx.
    assert (stackx : stk psegsAUS mx lo (bv_unsigned sp)).
    { eapply stk_transport_disjoint; [exact stack|exact writes|exact writable|cbn [disjoint_from];lia]. }
    assert (postx : post D sp tp L R lb lbl fk (fun _=>False) lo m st2 d2 mx (fresh::lbl) fc B R2).
    { eapply GzipOpenAfterAU.written; [exact entry|exact cp|unfold ABase.AFREE_STACK in deep;lia|exact writes|exact writable|exact invx|exact stackx|].
      intros x off;rewrite addr,size in off;cbn [outside] in *;lia. }
    assert (framex : rw_cells psegsAUS mx q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { eapply rw_cells_transport;[exact frame|exact writes|exact writable|cbn [disjoint_from];unfold q,ABase.AFREE_STACK in *;lia]. }
    lazymatch type of framex with rw_cells _ _ _ ?cs => pose proof (rw_cells_merge _ _ _ [] (firstn 9 cs) (skipn 9 cs) framex) as saved end.
    apply evtF_done. eapply (GzipOpenRejectedAU.discard resv) with (fresh:=fresh) (p:=p); first [eassumption|
      solve [rewrite state2,state1;reflexivity]|lia].
Qed.

Lemma path D T L R m st d lb lbl fk lo B pid base capacity path fd mode self f
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc fdw pathw d1 st1 R1 ms Q :
  176+ABase.AMALLOC_STACK<=D -> 176+ABase.AFREE_STACK<=D -> 2<=T ->
  Z.of_nat (length path)<=65535 ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  In (ABase.HB pid base capacity) (GzCallAU.gz_blocksA lb lbl fk) ->
  base<=bv_unsigned pathw -> bv_unsigned pathw+Z.of_nat (length path)+1<=base+capacity ->
  bytes_at psegsAUS m (bv_unsigned pathw) (map (Z_to_bv 8) path++[Z_to_bv 8 0]) -> Forall (fun c=>0<c<256) path ->
  OpenMode.accepted D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d lb lbl fk lo B fdw pathw mode self d1 st1 R1 ms ->
  (forall v sx Rx final, result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d v sx Rx final ->
    Q v sx Rx final) ->
  (forall gm b d2 st2 R2 ms2, GzStateS.gz_mode_of mode=Some gm ->
    positive D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m lb lbl fk lo B d fdw pathw mode self path
      (Some (b,ZHooksD.G0 (DState.d_alloc_n d1))) d2 st2 R2 ms2 ->
    ImplA.implMDA R2 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (after_path self path fd gm (Some (b,ZHooksD.G0 (DState.d_alloc_n d1)))) d2) st2 Q ms2) ->
  ImplA.implMDA R1 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (Grant.after_state path fd mode (Some (self,f))) d1) st1 Q ms.
Proof.
  intros deep release ticks size entry pin0 live start end0 bytes chars
    (gm & fresh & p & mx & last & x1 & x2 & scratch & j0 & j28 & j48 & j68 & j104 & j124 & j136 & l0 & mode_ok
     & -> & cp & bk & lk & state1 & addr & cap & pos & top & block & fp & fields & frame) lift_final yes.
  pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & positive0 & limit & _)].
  assert (tick1 : DState.d_alloc_n d1=DState.d_alloc_n d+1).
  { rewrite state1. cbn [DState.d_alloc_n DState.sd_alloc_n]. apply U.m32_small;lia. }
  unfold Grant.after_state. rewrite mode_ok.
  set (n:=Z.of_nat (length path)+1).
  pose proof (Second.allocate resv D T L R R1 m mx st st1 d d1 lb lbl fk lo B fresh p pid base capacity (bv_unsigned pathw)
    path fdw gm last x1 x2 scratch ra sp gp tp F fc _ _ deep ticks ltac:(unfold ABase.AREQMAX;lia)
    entry pin0 cp ltac:(rewrite state1;reflexivity) ltac:(rewrite state1;reflexivity) tick1 addr cap live start ltac:(lia)
    bytes chars fields eq_refl frame eq_refl) as alloc.
  rewrite Z_to_bv_bv_unsigned in alloc.
  set (b:=Z.to_N (DState.d_alloc_n d1)). set (f2:=ZHooksD.G0 (DState.d_alloc_n d1)).
  set (next:=DslBytes.m32 (DState.d_alloc_n d1+1)).
  set (sy:=DslZlibS.zt_sys (DState.d_t d1)). set (er:=DslZlibS.zt_errno (DState.d_t d1)).
  destruct (GzipOpenDeniedAU.denied d1) eqn:hit.
  - destruct (U.lf_k2 self path fd gm None next (DState.d_sched32 d1) (DState.d_cfg d1) sy DslZlibS.ENOMEM)
      as (v & g & _ & run).
    eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R1 _ _ ZHooksD.G0
      (fun hk=>ZHooksS.gh_malloc hk n) (after_path self path fd gm) d1 None next sy DslZlibS.ENOMEM [ZHooksD.ZD (DState.d_alloc_n d1)]
      v (ZHooksS.gs_tick g) (ZHooksS.gs_sys g) (ZHooksS.gs_errno g) (ZHooksS.gs_log g) st1 _ Q).
    + eapply U.run_malloc_deny;exact hit.
    + exact run.
    + exact alloc.
    + intros d2 st2 R2 ms2 result2. eapply ImplAKit.implMDA_mono; [eapply denied;eassumption|exact lift_final].
  - destruct (U.lf_k2 self path fd gm (Some (b,f2)) next (DState.d_sched32 d1) (DState.d_cfg d1) sy er)
      as (v & g & _ & run).
    eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R1 _ _ ZHooksD.G0
      (fun hk=>ZHooksS.gh_malloc hk n) (after_path self path fd gm) d1 (Some (b,f2)) next sy er [ZHooksD.ZA b n]
      v (ZHooksS.gs_tick g) (ZHooksS.gs_sys g) (ZHooksS.gs_errno g) (ZHooksS.gs_log g) st1 _ Q).
    + eapply U.run_malloc_ok;exact hit.
    + exact run.
    + exact alloc.
    + intros d2 st2 R2 ms2 result2. eapply yes; [exact mode_ok|].
      exists gm,fresh,p,last,j0,j28,j48,j68,j104,j124,j136,l0,R1,st1,d1.
      repeat (split; [assumption|]);exact result2.
Qed.
End Replay.
