(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDopenM GzDopenRunS GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU
  GzDpostSeqAU GzRclientInstSAU GzFreeStepSAU GzStateAU GzMallocCalleeSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6a ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDescriptorFormatAU GzipDescriptorWalkAU GzipOpenFirstAU
  GzipOpenReturnAU GzipPrintRuntimeAU GzipPrintShadowAU GzipFormatPostAU GzErrPathBr2AU GzipOpenDeniedAU GzipInitHeadAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Desc := GzipDescriptorWalkAU.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Granted.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation S := CalleeSnp6a.SNP6A_STK.

Definition formatted D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m d lb lbl fk lo B fd mode fdw b d1 st1 R1 ms :=
  exists fresh addr junk (m' : mem) (F' : bvmap 5 word) (fc' : bv 32) t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms = MS (mkR (wz Desc.PC_GZD_ORET) (wz (bv_unsigned sp-32)) gp tp t0 t1 t2 mode fdw (wz addr) fdw mode
         a3 a4 a5 a6 a7 (wz addr) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (wz AddrAUS.f_gz_open)
         fc' None m' (seg_rom psegsAUS)
    /\ post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m' (fresh::lbl) fc' B R1
    /\ GzCallAU.gz_bkeepA d d1 lbl (fun _=>False) /\ GzCallAU.gz_lkeepA d d1 lbl (fresh::lbl)
    /\ d1 = DState.sd_alloc_n (DState.sd_t
        (DState.sd_blocks d ((b,(fst (fst fresh),19)) :: DState.d_blocks d))
        (GzMallocCalleeSAU.malloc_tA d (DslZlibS.zt_errno (DState.d_t d)))) (DslBytes.m32 (DState.d_alloc_n d+1))
    /\ DState.d_blocks d1 = (b,(fst (fst fresh),19)) :: DState.d_blocks d
    /\ LibBlkMapA.ab3_addr fresh = addr /\ LibBlkMapA.ab3_size fresh = 19 /\ 0 < addr /\ addr mod 8 = 0
    /\ Desc.gzd_frame m' sp ra s0 s1 s2
    /\ (let path := GzDopenM.gzdopen_path fd in rw_cells psegsAUS m' addr
        [CB (length path) (F_fmt_fp_lib.zb path); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (18-zlength path)) junk])
    /\ GzStateAU.blk_shA m' addr 19
    /\ (forall k, bv_unsigned k<>10 -> LinuxProcessSemantics.Riscv.Sem.reg_get F' k = LinuxProcessSemantics.Riscv.Sem.reg_get F k).

Lemma to_open D T L R st d lb lbl fk lo B fd ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fdw mode F fc m
    b f d1 st1 R1 ms :
  32800 <= D -> GzStateS.gz_s32 fd -> bv_signed fdw = fd -> GzipPrintShadowAU.prefix_clean m ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  GzipOpenFirstAU.after 19 32 (AddrAUS.f_gzdopen+40) (fun m1 => Desc.gzd_frame m1 sp ra s0 s1 s2)
    sp gp tp mode fdw s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d lb lbl fk lo B (Some (b,f), d1) st1 R1 ms ->
  evtF psegsAUS R1 (formatted D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m d lb lbl fk lo B
    fd mode fdw b d1 st1 R1) ms.
Proof.
  intros deep small signed prefix entry (m1 & changed & mono & inv1 & stack1 & saved & alloc).
  destruct alloc as (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & lbl2 & addr & ->
    & cp & bk & lk & bid & gens & positive & aligned & fresh & garbage & -> & address & size & d1eq & dst & clean).
  destruct (GzipOpenReturnAU.caller resv 32 D T L R R1 m m1 m2 st st1 d d1 lb lbl (fresh::lbl) fk ra sp tp fc fc lo B
    [C8 s2;C8 s1;C8 s0;C8 ra] ltac:(lia) eq_refl ltac:(change ABase.AMALLOC_STACK with 4096;lia) eq_refl
    entry changed mono saved cp) as [saved2 parent].
  pose proof entry as [(old & _ & _ & _ & spB & sys & _ & _ & floor & _ & _ & _ & _ & _ & fp0 & _)
    (thread & _ & _ & _ & B47 & _ & _ & _ & _ & _ & _ & ceiling & _)].
  pose proof parent as [(fp & inv2 & _ & _ & heap & _ & kept & _ & _ & _ & _ & _ & globals & zero & wr) flags].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  unfold GzCallAU.GZA_PAGE in floor. pose proof (@ATOP_lo rc) as high.
  destruct (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L R R1 lo
    ltac:(apply Z.leb_le;reflexivity) ltac:(apply Z.leb_le;reflexivity) ltac:(lia) fp fp0) as
    (stackrange & stackshadow & image & imageshadow).
  set (q := bv_unsigned sp-32).
  assert (wordq : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q;lia).
  pose proof (proj1 (proj2 (proj2 (proj1 cp)))) as stack2. change (stk psegsAUS m2 lo (bv_unsigned (wz q))) in stack2. rewrite wordq in stack2.
  assert (live : In (GzCallAU.to_ablockS fresh) (GzCallAU.gz_blocksA lb (fresh::lbl) fk)).
  { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. now left. }
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap live) as (min_addr & _ & below).
  change (ABase.AIMG_HI<=LibBlkMapA.ab3_addr fresh) in min_addr.
  change (LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh<=ATOP) in below.
  rewrite address in min_addr. rewrite address,size in below.
  assert (hb : In (ABase.HB (fst (fst fresh)) addr 19) (GzCallAU.gz_blocksA lb (fresh::lbl) fk)).
  { rewrite <- address, <- size. exact live. }
  destruct (GzErrPathBr2AU.hblk_winA AI _ _ _ _ _ _ _ _ 19 heap hb ltac:(lia)) as [destwin shbuf].
  pose proof (H.AI_block AI _ _ _ _ _ _ _ _ heap hb) as (_ & _ & bufrange & _).
  destruct (GzipPrintRuntimeAU.runtime _ _ _ _ _ heap) as (env & canary & guard).
  destruct (GzipPrintRuntimeAU.stack _ _ _ _ _ q lo heap ltac:(lia) ltac:(unfold q;lia) ltac:(unfold q;lia) stackshadow)
    as [stackwin shstack].
  assert (pin : GzipPrintShadowAU.prefix_clean m2).
  { eapply GzipPrintShadowAU.prefix_apres; [exact prefix|exact kept|].
    intros y at_y [never|control]; [exact never|]. rewrite thread in control. exact (GzipPrintShadowAU.outside_controls _ at_y control). }
  pose proof (GzipPrintShadowAU.format_prefix R1 m2 pin (proj1 globals) imageshadow) as pfx.
  assert (zq : stk_shz0 psegsAUS m2 q S).
  { exact (proj1 (GzDpostSeqAU.shok_sub psegsAUS m2 (bv_unsigned sp-D) D (q-S) S (conj zero wr)
      ltac:(lia) ltac:(unfold q;change S with 16480;lia) ltac:(change S with 16480;lia) ltac:(unfold q;lia))). }
  assert (worda : bv_unsigned (wz addr) = addr) by (apply unsigned_lit; lia).
  replace (ret_pc (wz (AddrAUS.f_gzdopen+40))) with (wz Desc.PC_GZD_MRET) by (apply bv_eq; vm_compute;reflexivity).
  replace (bv_unsigned sp-32) with (bv_unsigned sp + -32) by ring.
  eapply evtF_cut with (P := _).
  - eapply (Desc.gzd_mret_ok R1 _ sp); rewrite worda;lia.
  - intros ms2 (u0 & u1 & u2 & a4 & a5 & a6 & a7 & u3 & u4 & u5 & u6 & ->).
    change (bv_unsigned sp + -32) with q.
    eapply evtF_cut.
    + eapply (GzipDescriptorFormatAU.call R1 (wz Desc.PC_GZD_SRET) (wz q) gp tp u0 u1 u2 mode fdw fdw
        a4 a5 a6 a7 (wz addr) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m2 addr garbage fd lo canary); rewrite ?wordq.
      all: first [exact small|exact signed|exact dst|exact (proj1 clean)|exact destwin|exact pfx|exact (proj1 globals)
        |exact imageshadow|exact stack2|exact zq|exact stackwin|exact guard|exact inv2|exact env|exact (proj1 flags)
        |exact shstack|exact image|exact bufrange|exact shbuf|exact min_addr
        |solve [eapply rng_sub;[exact stackrange|lia|unfold q;lia]]
        |solve [unfold Shadow.KHIGH,ATOP,ABase.AIMG_HI in *; lia] |solve [unfold q;change S with 16480;lia]|unfold q;lia].
    + intros ms3 (x0 & x1 & x2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & x3 & x4 & x5 & x6 & F3 & fc3 & junk & m3 &
        -> & writes & writable & inv3 & flags3 & fkeep & stack3 & _ & output).
      rewrite wordq in writes,stack3.
      assert (saved3 : Desc.gzd_frame m3 sp ra s0 s1 s2).
      { unfold Desc.gzd_frame. eapply rw_cells_transport; [exact saved2|exact writes|exact writable|].
        cbn [cells_size csize disjoint_from]. unfold q; lia. }
      assert (whole : stk psegsAUS m3 lo (bv_unsigned sp)).
      { eapply stk_merge; [exact stack3| |unfold q;lia].
        replace (bv_unsigned sp) with (q+Z.of_nat (cells_size [C8 s2;C8 s1;C8 s0;C8 ra])) by (unfold q;cbn;lia).
        exact (stk_of_rw_cells psegsAUS m3 q _ saved3). }
      assert (allwrites : munch [(lo,bv_unsigned sp);(addr,addr+19)] m2 m3).
      { eapply munch_weaken; [|exact writes]. intros x away. cbn [outside] in *. unfold q in *;lia. }
      assert (post3 : post D sp tp L R lb lbl fk (fun _=>False) lo m st1 d1 m3 (fresh::lbl) fc3 B R1).
      { eapply (GzipFormatPostAU.after_format AI _ _ _ _ _ _ _ _ _ (C.gzc_aclientA AI))
          with (stored:=m2) (fc:=fc) (st:=st).
        all: first [eassumption|exact (GzRclientInstSAU.gzc_apres_nonclientA AI)|exact (GzRclientInstSAU.gzc_aclient_freshA AI)
          |exact (C.gzc_aheap_wrA AI)|exact (C.gzc_rauxv_wrA AI)|exact (C.gzc_sched_wrA AI)|exact (C.gzc_sys_wrA AI)
          |exact (C.gzc_rt_wrA AI)|exact (C.gzc_glob_wrA AI)|exact (C.gzc_stksh_wrA AI)|exact (C.gzc_apres_wr_lawA AI)
          |exact (C.gzc_apres_transA AI)|solve [apply C.gzc_errno_wrA;first [apply Z.leb_le;reflexivity|split;apply Z.leb_le;reflexivity]]
          |solve [rewrite address,size;exact allwrites]|lia]. }
      assert (clean3 : GzStateAU.blk_shA m3 addr 19).
      { pose proof (proj1 post3) as (_ & _ & _ & _ & heap3 & _).
        assert (unchanged : forall x, addr <= x < addr+19 -> m3 (wa (shadow_of x)) = m2 (wa (shadow_of x))).
        { intros x inside. eapply GzFreeStepSAU.gz_blk_shadow_sameA; [exact heap|exact heap3|exact hb|exact hb|exact inside]. }
        apply (GzStateAU.blk_shA_agree m2 m3 addr 19 ltac:(lia) clean (unchanged addr ltac:(lia)) unchanged). }
      pose proof (GzDopenRunS.gzdopen_path_len32 fd small) as pathlen.
      rewrite Z.min_l in output by (unfold zlength;lia).
      unfold zlength at 1 2 in output. rewrite !Nat2Z.id, firstn_all in output.
      replace (ret_pc (wz Desc.PC_GZD_SRET)) with (wz Desc.PC_GZD_SRET) by (apply bv_eq;vm_compute;reflexivity).
      unfold q. replace (bv_unsigned sp-32) with (bv_unsigned sp + -32) by ring.
      eapply evtF_mono; [eapply (Desc.gzd_sret R1 _ sp)|].
      intros ms4 (w0 & w1 & w2 & c3' & c4' & c5' & c6' & c7' & w3 & w4 & w5 & w6 & ->).
      exists fresh,addr,junk,m3,F3,fc3,w0,w1,w2,c3',c4',c5',c6',c7',w3,w4,w5,w6.
      repeat (split; [first [reflexivity|assumption|rewrite d1eq;reflexivity]|]). exact fkeep.
Qed.
Lemma descriptor D T L R st d lb lbl fk lo B fd mode ra sp gp tp t0 t1 t2 s0 s1 fdw modew a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Q :
  let b := Z.to_N (DState.d_alloc_n d) in let f := ZHooksD.G0 (DState.d_alloc_n d) in
  32800 <= D -> 1<=T -> GzipOpenDeniedAU.denied d = false ->
  bv_signed fdw = fd -> 0 <= fd < 2^31 -> bv_unsigned modew <= bv_unsigned sp-32 ->
  GzipPrintShadowAU.prefix_clean m -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  (forall d1 st1 R1 ms, formatted D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m d lb lbl fk lo B
      fd modew fdw b d1 st1 R1 ms ->
    ImplA.implMDA R1 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
      (GzDopenRunS.gzd_k fd mode (Some (b,f))) d1) st1 Q ms) ->
  ImplA.implMDA R (GzOpenSAU.gzdopen_zA resv fd mode d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 fdw modew a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz AddrAUS.f_gzdopen) fc None m (seg_rom psegsAUS)).
Proof.
  intros b f deep ticks allowed signed bound below prefix entry continue.
  set (tick := DslBytes.m32 (DState.d_alloc_n d+1)).
  set (g := ZHooksS.mkGS tick (DState.d_sched32 d) (DState.d_cfg d) (DslZlibS.zt_sys (DState.d_t d))
    (DslZlibS.zt_errno (DState.d_t d)) []).
  destruct (GzDopenRunS.gzd_k_tot ZHooksD.G0 fd mode (Some (b,f)) g eq_refl)
    as (r & [tick2 sc cfg sy err log] & run & _).
  destruct (GzDopenRunS.gzd_k_sck ZHooksD.G0 fd mode (Some (b,f)) g r _ run) as [sched_ok cfg_ok].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in sched_ok,cfg_ok. subst sc cfg.
  assert (nonsigned : bv_unsigned fdw < 2^63).
  { rewrite zb_signed in signed. destruct (Z.ltb_spec (bv_unsigned fdw) (2^63)); [assumption|].
    pose proof (bv_unsigned_in_range 64 fdw) as limits. unfold bv_modulus in limits;lia. }
  unfold GzOpenSAU.gzdopen_zA. unfold GzDopenM.gzdopen_m. rewrite (proj2 (Z.ltb_ge fd 0) (proj1 bound)).
  eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
    (fun hk => ZHooksS.gh_malloc hk 19) (GzDopenRunS.gzd_k fd mode) d (Some (b,f)) tick
    (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZA b 19]
    r tick2 sy err log st _ Q).
  - unfold b,f,tick,GzipOpenDeniedAU.denied in *. cbv beta iota zeta delta [ZHooksS.hooksS ZHooksS.gh_malloc
      ZHooksS.tramp_alloc ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg]. rewrite allowed. reflexivity.
  - intros l. exact (GzDopenRunS.gzd_k_lfr ZHooksD.G0 fd mode (Some (b,f)) g r _ run l).
  - eapply (GzipOpenFirstAU.descriptor resv D T L R st d lb lbl fk lo B ra sp gp tp t0 t1 t2 s0 s1 fdw modew);
      first [eassumption|change ABase.AMALLOC_STACK with 4096;lia].
  - intros d1 st1 R1 ms1 allocation. apply GzipInitHeadAU.gziA_implMDA_prefix. eapply evtF_mono.
    + exact (to_open D T L R st d lb lbl fk lo B fd ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fdw modew F fc m
        b f d1 st1 R1 ms1 deep ltac:(unfold GzStateS.gz_s32;lia) signed prefix entry allocation).
    + apply continue.
Qed.
End Granted.
