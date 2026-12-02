(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA GzOpenM GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU
  GzStateAU GzMallocCalleeSAU GzRclientInstSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA CalleeF6a ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenFirstAU GzipOpenStateAU
  GzipOpenInitializeAU GzipOpenReturnAU GzipFormatPostAU GzErrPathBr2AU GzipOpenDeniedAU GzipInitHeadAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module Init := GzipOpenInitializeAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Granted.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Definition initialized D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d lb lbl fk lo B
    fd path mode b d1 st1 R1 ms :=
  let q := bv_unsigned sp-176 in
  exists fresh p m' t0 t2 t3 t4 t5 t6 j0 j28 j48 j68 j104 j124 j136 l0 l8 l16 l64,
    ms = MS (mkR (wz (AddrAUS.f_gz_open+100)) (wz q) gp tp t0 (wz 0) t2 (wz (shadow_of (p+24))) s1 (wz p) (wz 0) (wz (p+96)) (wz (p+100))
       (wz 0) (wz (shadow_of (p+64))) (wz (shadow_of (p+96))) (wz (shadow_of (p+100)))
       (wz (p+24)) fd path mode s6 (wz (p+64)) (wz SHB) s9 s10 s11 t3 t4 t5 t6)
       F (wz (AddrAUS.f_gz_open+0x14c)) fc None m' (seg_rom psegsAUS)
    /\ post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m' (fresh::lbl) fc B R1
    /\ GzCallAU.gz_bkeepA d d1 lbl (fun _=>False) /\ GzCallAU.gz_lkeepA d d1 lbl (fresh::lbl)
    /\ d1 = DState.sd_alloc_n (DState.sd_t
        (DState.sd_blocks d ((b,(fst (fst fresh),248)) :: DState.d_blocks d))
        (GzMallocCalleeSAU.malloc_tA d (DslZlibS.zt_errno (DState.d_t d)))) (DslBytes.m32 (DState.d_alloc_n d+1))
    /\ LibBlkMapA.ab3_addr fresh=p /\ LibBlkMapA.ab3_size fresh=248 /\ 0<p /\ p+248<=lo
    /\ gz_blkA m' p /\ gz_fpA R1 p
    /\ rw_cells psegsAUS m' p (Init.fields j0 j28 j48 j68 j104 j124 j136 0 (-1) 0 0)
    /\ rw_cells psegsAUS m' q (Init.frame p l0 l8 l16 l64 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

Lemma to_mode D T L R st d lb lbl fk lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fd path mode F fc m
    b f d1 st1 R1 ms :
  176+ABase.AMALLOC_STACK<=D -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  GzipOpenFirstAU.after 248 176 (AddrAUS.f_gz_open+100) (fun m1 => exists raw, rw_cells psegsAUS m1 (bv_unsigned sp-176)
      (GzipOpenStateAU.saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)) sp gp tp s0 s1 s2 fd path mode s6 s7
      (wz SHB) s9 s10 s11 F fc L R m d lb lbl fk lo B (Some (b,f),d1) st1 R1 ms ->
  evtF psegsAUS R1 (initialized D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d lb lbl fk lo B
    fd path mode b d1 st1 R1) ms.
Proof.
  intros deep entry (m1 & changed & mono & inv1 & stack1 & (raw & saved) & alloc).
  destruct alloc as (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & lbl2 & p & ->
    & cp & bk & lk & bid & gens & positive & aligned & fresh & junk & -> & address & size & state1 & bytes & clean).
  destruct (GzipOpenReturnAU.caller resv 176 D T L R R1 m m1 m2 st st1 d d1 lb lbl (fresh::lbl) fk ra sp tp fc fc lo B
    (GzipOpenStateAU.saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ltac:(lia) eq_refl deep eq_refl
    entry changed mono saved cp) as [saved2 parent].
  destruct (GzipOpenReturnAU.ranges resv 176 D T L R R1 m st d lb lbl fk ra sp tp fc lo B
    ltac:(unfold ABase.AMALLOC_STACK in deep;lia) entry (proj1 (proj1 cp))) as (room & bound & img & image & stack).
  pose proof entry as [(old & _ & _ & _ & spB & sys & _ & _ & floor & _ & _ & _ & _ & _ & _ & _)
    (thread & _ & _ & _ & _ & _)].
  pose proof parent as [(_ & inv2 & stack2 & _ & heap & _) flags].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & space).
  unfold GzCallAU.GZA_PAGE in floor. pose proof (@ATOP_lo rc) as high.
  assert (live : In (GzCallAU.to_ablockS fresh) (GzCallAU.gz_blocksA lb (fresh::lbl) fk)).
  { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. now left. }
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap live) as (_ & _ & below).
  change (LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh<=ATOP) in below. rewrite address,size in below.
  assert (hb : In (ABase.HB (fst (fst fresh)) p 248) (GzCallAU.gz_blocksA lb (fresh::lbl) fk)).
  { rewrite <- address, <- size. exact live. }
  destruct (H.AI_block AI _ _ _ _ _ _ _ _ heap hb) as (_ & _ & data_range & _).
  destruct (GzErrPathBr2AU.hblk_winA AI _ _ _ _ _ _ _ _ 248 heap hb ltac:(lia)) as [_ shbuf].
  assert (br : gz_blkA m2 p).
  { destruct clean as [sh legal]. refine (conj aligned (conj _ legal)).
    apply GlobShzA.shz0_of_shz8A; first [exact sh|lia]. }
  assert (fp : gz_fpA R1 p).
  { split; [exact data_range|]. rewrite nshz_248 by lia.
    unfold CalleeF6a.win_shad_rng in shbuf. eapply rng_sub; [exact shbuf| |].
    all: unfold shadow_of,AsanEmbed.shad,SHB,AsanEmbed.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia;
      change (2^3) with 8; cbn;Z.div_mod_to_equations;lia. }
  set (q := bv_unsigned sp-176).
  replace (ret_pc (wz (AddrAUS.f_gz_open+100))) with (wz (AddrAUS.f_gz_open+100)) by (apply bv_eq;vm_compute;reflexivity).
  eapply (Init.initialize R1 _ m2 q lo p raw junk); first [eassumption|solve [unfold q;lia]|idtac].
  { unfold HIGHMEM_LO. lia. }
  intros m3 j0 j28 j48 j68 j104 j124 j136 l0 l8 l16 l64 fields frame writes writable inv3.
  assert (whole : stk psegsAUS m3 lo (bv_unsigned sp)).
  { eapply stk_merge with (mid:=q); [| |unfold q;lia].
    - eapply stk_transport_disjoint; [apply (proj1 (stk_split _ _ lo q _ stack2 ltac:(unfold q;lia)))|exact writes|exact writable|].
      cbn [disjoint_from]. unfold q. lia.
    - replace (bv_unsigned sp) with (q+Z.of_nat (cells_size (Init.frame p l0 l8 l16 l64 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))) by (unfold q;cbn;lia).
      exact (stk_of_rw_cells _ _ _ _ frame). }
  assert (allwrites : munch [(lo,bv_unsigned sp);(p,p+248)] m2 m3).
  { eapply munch_weaken; [|exact writes]. intros x out. cbn [outside] in *. unfold q in *;lia. }
  assert (post3 : post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m3 (fresh::lbl) fc B R1).
  { eapply (GzipFormatPostAU.after_format AI _ _ _ _ _ _ _ _ _ (C.gzc_aclientA AI))
        with (stored:=m2) (fc:=fc) (st:=st).
    all: first [eassumption|exact (GzRclientInstSAU.gzc_apres_nonclientA AI)|exact (GzRclientInstSAU.gzc_aclient_freshA AI)
      |exact (C.gzc_aheap_wrA AI)|exact (C.gzc_rauxv_wrA AI)|exact (C.gzc_sched_wrA AI)|exact (C.gzc_sys_wrA AI)
      |exact (C.gzc_rt_wrA AI)|exact (C.gzc_glob_wrA AI)|exact (C.gzc_stksh_wrA AI)|exact (C.gzc_apres_wr_lawA AI)
      |exact (C.gzc_apres_transA AI)|solve [apply C.gzc_errno_wrA;first [apply Z.leb_le;reflexivity|split;apply Z.leb_le;reflexivity]]
      |exact (proj1 flags)|solve [rewrite address,size;exact allwrites]|unfold ABase.AMALLOC_STACK,GzCallAU.GZA_PAGE in *;lia]. }
  assert (br3 : gz_blkA m3 p).
  { eapply gz_blkA_munch; [lia| |exact br|exact writes].
    intros x band. cbn [outside]. destruct br as (_ & _ & legal). unfold amem_rng in legal. unfold q,HIGHMEM_LO in *. lia. }
  apply evtF_done. exists fresh,p,m3,v0,v2,v3,v4,v5,v6,j0,j28,j48,j68,j104,j124,j136,l0,l8,l16,l64.
  repeat (split; [first [reflexivity|assumption|lia]|]). exact frame.
Qed.
Definition after_state path fd mode (result : option (Prog.blk * (Z -> Z))) (hk : ZHooksS.gzhooks ZHooksS.zgS)
    : ZIface.SM ZHooksS.zgS (option GzStateS.gzst) :=
  ltac:(let op := eval unfold GzOpenM.gz_open_m in (GzOpenM.gz_open_m hk path fd mode) in
    lazymatch op with ZIface.sbind _ ?tail => exact (tail result) end).

Lemma state D T L R st d lb lbl fk lo B path fd mode ra sp gp tp t0 t1 t2 s0 s1 pathw fdw modew a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Q :
  let b := Z.to_N (DState.d_alloc_n d) in let f := ZHooksD.G0 (DState.d_alloc_n d) in
  176+ABase.AMALLOC_STACK<=D -> 1<=T -> GzipOpenDeniedAU.denied d=false ->
  bv_unsigned pathw<>0 -> bv_unsigned modew<>0 -> bv_unsigned s0<>bv_unsigned sp-176+8 ->
  GzOpenSAU.gz_open_unwA L m sp s0 -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  (forall d1 st1 R1 ms, initialized D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d lb lbl fk lo B
      fdw pathw modew b d1 st1 R1 ms ->
    ImplA.implMDA R1 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (after_state path fd mode (Some (b,f))) d1) st1 Q ms) ->
  ImplA.implMDA R (GzOpenSAU.gz_open_zA resv path fd mode d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 pathw fdw modew a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gz_open) fc None m (seg_rom psegsAUS)).
Proof.
  intros b f deep ticks allowed path_ok mode_ok separate unwind entry continue.
  set (tick := DslBytes.m32 (DState.d_alloc_n d+1)).
  destruct (GzOpenWalkU.lf_k1 path fd mode (Some (b,f)) tick (DState.d_sched32 d) (DState.d_cfg d)
    (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))) as (r & g & _ & run).
  unfold GzOpenSAU.gz_open_zA,GzOpenM.gz_open_m.
  eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
    (fun hk => ZHooksS.gh_malloc hk 248) (after_state path fd mode) d (Some (b,f)) tick
    (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZA b 248]
    r (ZHooksS.gs_tick g) (ZHooksS.gs_sys g) (ZHooksS.gs_errno g) (ZHooksS.gs_log g) st _ Q).
  - unfold b,f,tick,GzipOpenDeniedAU.denied in *. cbv beta iota zeta delta [ZHooksS.hooksS ZHooksS.gh_malloc
      ZHooksS.tramp_alloc ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg]. rewrite allowed. reflexivity.
  - exact run.
  - eapply GzipOpenFirstAU.state; eassumption.
  - intros d1 st1 R1 ms1 allocation. apply GzipInitHeadAU.gziA_implMDA_prefix. eapply evtF_mono.
    + eapply to_mode; eassumption.
    + apply continue.
Qed.
End Granted.
