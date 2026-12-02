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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA CalleeF6a ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenGrantedAU GzipOpenAfterAU GzipOpenFreeAU GzipModeStartAU GzipOpenStateAU
  GzipOpenInitializeAU GzipOpenReturnAU GzipOpenStringAU GzipOpenRejectedAU GzipModeScanAU GzipModeStepAU GzipModeTableAU GzipModeFinishAU GzipOpenDeniedAU GzipInitHeadAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module Grant := GzipOpenGrantedAU.
Module Str := GzipOpenStringAU.
Module Start := GzipModeStartAU.
Module Step := GzipModeStepAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Mode.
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
Definition accepted D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d lb lbl fk lo B
    fd path mode b d1 st1 R1 ms :=
  let q := bv_unsigned sp-176 in
  exists gm fresh p m' last x1 x2 scratch j0 j28 j48 j68 j104 j124 j136 l0,
    GzStateS.gz_mode_of mode=Some gm /\
    ms=MS (GzipModeFinishAU.final_regs q gp tp p last fd path gm x1 x2 scratch)
      F (wz (AddrAUS.f_gz_open+0x3f0)) fc None m' (seg_rom psegsAUS) /\
    post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m' (fresh::lbl) fc B R1 /\
    GzCallAU.gz_bkeepA d d1 lbl (fun _=>False) /\ GzCallAU.gz_lkeepA d d1 lbl (fresh::lbl) /\
    d1=DState.sd_alloc_n (DState.sd_t (DState.sd_blocks d ((b,(fst (fst fresh),248))::DState.d_blocks d))
        (GzMallocCalleeSAU.malloc_tA d (DslZlibS.zt_errno (DState.d_t d)))) (DslBytes.m32 (DState.d_alloc_n d+1)) /\
    LibBlkMapA.ab3_addr fresh=p /\ LibBlkMapA.ab3_size fresh=248 /\ 0<p /\ p+248<=lo /\
    gz_blkA m' p /\ gz_fpA R1 p /\
    rw_cells psegsAUS m' p (Step.state_fields gm j0 j28 j48 j68 j104 j124 j136) /\
    rw_cells psegsAUS m' q (Start.loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

Lemma state D T L R m st d lb lbl fk lo B c base capacity path fd mode
    ra sp gp tp t0 t1 t2 s0 s1 pathw fdw modew a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc :
  let n := Z.of_nat (length (mode++[0])) in let b := Z.to_N (DState.d_alloc_n d) in
  let f := ZHooksD.G0 (DState.d_alloc_n d) in let q := bv_unsigned sp-176 in
  176+ABase.AMALLOC_STACK<=D -> 176+ABase.AFREE_STACK<=D -> 1<=T ->
  bv_unsigned pathw<>0 -> bv_unsigned modew<>0 -> bv_unsigned s0<>q+8 ->
  GzOpenSAU.gz_open_unwA L m sp s0 -> pre D T L R m st d lb lbl fk ra sp tp fc lo B -> pin m tp ->
  In (ABase.mkABlock (ABase.ABFake c) base capacity) fk ->
  (base+capacity) mod 8=0 -> base<=bv_unsigned modew -> bv_unsigned modew+n<=base+capacity ->
  bytes_at psegsAUS m (bv_unsigned modew) (map (Z_to_bv 8) (mode++[0])) -> Forall (fun x=>0<x<256) mode ->
  GzOpenSAU.str_shA R m (bv_unsigned modew) n n ->
  (forall d1 st1 R1 ms, accepted D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d lb lbl fk lo B
      fdw pathw mode b d1 st1 R1 ms ->
    ImplA.implMDA R1 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (Grant.after_state path fd mode (Some (b,f))) d1) st1
      (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d) ms) ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path fd mode d) st
    (result D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R lb lbl fk lo B m d)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 pathw fdw modew a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gz_open) fc None m (seg_rom psegsAUS)).
Proof.
  intros n b f q deep release ticks path_pos mode_pos separate unwind entry locale member aligned low high bytes body shade good.
  destruct (GzipOpenDeniedAU.denied d) eqn:deny; [eapply GzipOpenDeniedAU.state;eassumption|].
  eapply Grant.state; first [eassumption|idtac].
  intros d1 st1 R1 ms (fresh & p & m1 & v0 & v2 & v3 & v4 & v5 & v6 &
    j0 & j28 & j48 & j68 & j104 & j124 & j136 & l0 & l8 & l16 & l64 & -> &
    cp & bk & lk & d1eq & addr & size & pos & top & block & fp & fields & frame).
  assert (npos : 0<n) by (unfold n;rewrite length_app;cbn;lia).
  assert (bytes1 : bytes_at psegsAUS m1 (bv_unsigned modew) (map (Z_to_bv 8) (mode++[0]))).
  { eapply (Str.bytes resv) with (bk:=ABase.mkABlock (ABase.ABFake c) base capacity); [exact entry|exact cp|
      apply in_or_app;right;exact member|exact low|rewrite length_map;exact high|exact bytes]. }
  pose proof (Str.fake resv D T L R R1 m m1 st st1 d d1 lb lbl (fresh::lbl) fk ra sp tp fc fc lo B c base capacity (bv_unsigned modew) n entry cp member aligned low high npos shade) as shade1.
  destruct (Str.apart resv D T L R R1 m m1 st st1 d d1 lb lbl fk ra sp tp fc fc lo B c base capacity fresh (bv_unsigned modew) n ltac:(unfold ABase.AFREE_STACK in release;lia)
    entry cp member low high) as (below & apart). rewrite addr,size in apart.
  destruct (GzipOpenReturnAU.ranges resv 176 D T L R R1 m st d lb lbl fk ra sp tp fc lo B
    ltac:(unfold ABase.AFREE_STACK in release;lia) entry (proj1 (proj1 cp))) as (room & bound & image_lo & image & stack).
  pose proof entry as [(_ & _ & _ & _ & _ & _ & _ & _ & page & _) _].
  pose proof cp as [(_ & inv1 & stack1 & _) _]. unfold GzCallAU.GZA_PAGE in page.
  assert (high_stack : HIGHMEM_LO<=q) by (pose proof (@ATOP_lo rc);unfold q,HIGHMEM_LO;lia).
  assert (update : forall m2 cells, rw_cells psegsAUS m2 q cells -> Z.of_nat (cells_size cells)=176 ->
    munch [(p,p+248);(q,q+176)] m1 m2 -> wmono psegsAUS m1 m2 -> mem_inv psegsAUS m2 ->
    post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m2 (fresh::lbl) fc B R1).
  { intros m2 cells frame2 len writes writable inv2.
    eapply GzipOpenAfterAU.written; [exact entry|exact cp|unfold ABase.AFREE_STACK in release;lia|exact writes|exact writable|exact inv2| |].
    - eapply stk_merge with (mid:=q); [| |unfold q;lia].
      + eapply stk_transport_disjoint; [apply (proj1 (stk_split _ _ lo q _ stack1 ltac:(unfold q;lia)))|exact writes|exact writable|].
        cbn [disjoint_from];unfold q;lia.
      + replace (bv_unsigned sp) with (q+Z.of_nat (cells_size cells)) by (unfold q;lia).
        exact (stk_of_rw_cells _ _ _ _ frame2).
    - intros x off;cbn [outside] in *. rewrite addr,size in *;unfold q in *;lia. }
  assert (current_block : forall mx, munch [(p,p+248);(q,q+176)] m1 mx -> gz_blkA mx p).
  { intros mx stores. eapply gz_blkA_munch; [lia| |exact block|exact stores].
    intros x band. destruct block as (_ & _ & area);cbn [outside];unfold amem_rng in area;lia. }
  apply GzipInitHeadAU.gziA_implMDA_prefix.
  replace modew with (wz (bv_unsigned modew)) at 1 by apply Z_to_bv_bv_unsigned.
  eapply (GzipModeScanAU.scan R1 _ q p (bv_unsigned modew) gp tp fdw pathw (wz (AddrAUS.f_gz_open+100))
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra v0 (wz 0) v2 v3 v4 v5 v6 F fc m1 mode j0 j28 j48 j68 j104 j124 j136
    l0 l8 l16 l64); first [eassumption|solve [unfold q;lia]|idtac].
  - eapply rng_sub; [exact image|apply Z.leb_le;reflexivity|apply Z.leb_le;reflexivity].
  - intros gm m2 last x1 x2 scratch valid state2 frame2 writes writable inv2. apply evtF_done. apply good.
    exists gm,fresh,p,m2,last,x1,x2,scratch,j0,j28,j48,j68,j104,j124,j136,l0.
    repeat (split;[first [reflexivity|eassumption|exact (current_block _ writes)|exact (update _ _ frame2 eq_refl writes writable inv2)]|]).
    exact frame2.
  - intros m2 r refused regs unchain (raw & saves) writes writable inv2. apply evtF_done.
    eapply (GzipOpenRejectedAU.rejected resv) with (fresh:=fresh) (p:=p) (raw:=raw); first [eassumption|
      exact (update _ _ saves eq_refl writes writable inv2)].
Qed.
End Mode.
