(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA GzOpenM GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU GzRepsCAU GzStateAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenAfterAU GzipOpenFreeAU GzipOpenReturnAU GzipOpenSecondAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintShadowAU GzipOpenStringAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDescriptorFrameAU GzipDescriptorGrantedAU GzipDescriptorInnerAU GzipDescriptorPostAU GzipDescriptorSurviveAU GzipDescriptorWalkAU GzipOpenUnwindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDopenM GzDopenRunS LibBlkMapKeepA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit F_fmt_fp_lib.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module Second := GzipOpenSecondAU.
Module U := GzOpenWalkU.
Module Desc := GzipDescriptorWalkAU.
#[local] Abbreviation wz := (Z_to_bv 64).
Section DescriptorRun.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

#[local] Abbreviation pin := (GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).

#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation index d lbl := (LibBlkMapA.bmapA (DState.d_blocks d) lbl).
Context (D T : Z) (L : ABase.alayout) (R : footprint) (m : word->option byte) (st : ModelA.PStateA) (d : DS)
  (lb lbl : list (AsanCtrl.aptr*Z*Z)) (fk : list ABase.ablock) (lo B fd : Z) (mode : list Z)
  (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fdw modew : word) (F : bvmap 5 word) (fc : bv 32).
#[local] Abbreviation b := (Z.to_N (DState.d_alloc_n d)).
#[local] Abbreviation q := (bv_unsigned sp-32).
#[local] Abbreviation path := (GzDopenM.gzdopen_path fd).
#[local] Abbreviation n := (Z.of_nat (length (mode++[0]))).
Definition ready r dx sx Rx ms :=
  exists fresh addr p mx lblx Fx fcx t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=MS (mkR (wz Desc.PC_GZD_ORET) (wz q) gp tp t0 t1 t2 modew fdw (wz p) a1 a2 a3 a4 a5 a6 a7
      (wz addr) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) Fx (wz Desc.PC_GZD_ORET) fcx None mx (seg_rom psegsAUS) /\
  post D sp tp L R lb lbl fk (fun _=>False) lo m sx dx mx lblx fcx B Rx /\
  index dx lblx b=Some fresh /\ LibBlkMapA.ab3_addr fresh=addr /\ LibBlkMapA.ab3_size fresh=19 /\ ~In fresh lbl /\
  (forall a, LibBlkMapA.ab3_addr fresh<=a<LibBlkMapA.ab3_addr fresh+LibBlkMapA.ab3_size fresh ->
    ~ C.gzc_aclientA AI (GzCallAU.gz_blocksA lb lbl fk) (bv_unsigned sp) a) /\
  GzCallAU.gz_bkeepA d dx lbl (fun _=>False) /\ (forall k, In k lbl -> In k lblx) /\
  DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\ DState.d_alloc_n d<=DState.d_alloc_n dx<2^31 /\
  Desc.gzd_frame mx sp ra s0 s1 s2 /\
  (match r with None=>p=0 | Some g=>
    GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA mx (index dx lblx) p g /\
    GzStateBlkA.gz_in_heapA (index dx lblx) g lblx /\ GzPathS.gz_path_ok g /\
    exists self path_id gm fd' offset, g=GzStateS.gz_opened self path_id path gm fd' offset /\ self<>b /\ path_id<>b end) /\
  (forall k, bv_unsigned k<>10 -> LinuxProcessSemantics.Riscv.Sem.reg_get Fx k=LinuxProcessSemantics.Riscv.Sem.reg_get F k).

Lemma run c slot room f d1 st1 R1 ms Q :
  32976<=D -> 3<=T -> bv_signed fdw=fd -> 0<=fd<2^31 -> bv_unsigned modew<>0 ->
  pin m tp -> GzipPrintShadowAU.prefix_clean m -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  In (ABase.mkABlock (ABase.ABFake c) slot room) fk -> (slot+room) mod 8=0 ->
  slot<=bv_unsigned modew -> bv_unsigned modew+n<=slot+room ->
  bytes_at psegsAUS m (bv_unsigned modew) (map (Z_to_bv 8) (mode++[0])) -> Forall (fun x=>0<x<256) mode ->
  GzOpenSAU.str_shA R m (bv_unsigned modew) n n ->
  GzipDescriptorGrantedAU.formatted D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L R m d lb lbl fk lo B
    fd modew fdw b d1 st1 R1 ms ->
  (forall r dx sx Rx my, ready r dx sx Rx my ->
    ImplA.implMDA Rx (GzipOpenFreeAU.model resv b r dx) sx Q my) ->
  ImplA.implMDA R1 (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (GzDopenRunS.gzd_k fd mode (Some (b,f))) d1) st1 Q ms.
Proof.
  intros deep ticks signed fdok nonzero locale prefix entry fake alg low high modestr chars shadow
    (fresh & addr & junk & m1 & F1 & fc1 & u0 & u1 & u2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 &
     -> & cp1 & bk1 & lk1 & state1 & ids1 & addr1 & size1 & pos1 & align1 & frame1 & text & shpath & floats1) next.
  pose proof entry as [(heap0 & _ & _ & _ & _ & sys & _ & _ & floor & _) (thread & _ & even & _ & _ & _ & _ & count0 & max_tick & _)].
  pose proof cp1 as [(_ & _ & _ & _ & heap1 & rel1 & pres1 & _) _].
  assert (sched1 : DState.d_sched32 d1=DState.d_sched32 d) by (rewrite state1;reflexivity).
  assert (config1 : DState.d_cfg d1=DState.d_cfg d) by (rewrite state1;reflexivity).
  assert (tick1 : DState.d_alloc_n d1=DState.d_alloc_n d+1) by
    (rewrite state1;cbn [DState.d_alloc_n DState.sd_alloc_n];apply U.m32_small;lia).
  destruct (GzipOpenAfterAU.next resv D T D (T-1) L R R1 m st d lb lbl fk ra sp tp fc lo B st1 d1 m1 (fresh::lbl) fc1 ra
    entry locale cp1 ltac:(lia) even sched1 config1 ltac:(lia) ltac:(lia)) as [parent pin1].
  pose proof (GzipDescriptorFrameAU.push resv D (T-1) L R1 st1 d1 lb (fresh::lbl) fk lo B ra sp tp fc1 m1 Desc.PC_GZD_ORET
    ltac:(lia) ltac:(lia) ltac:(U.zlit) eq_refl parent) as child.
  assert (bk_mode : In (ABase.mkABlock (ABase.ABFake c) slot room) (GzCallAU.gz_blocksA lb lbl fk)) by (apply in_or_app;now right).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap0 bk_mode) as (_ & _ & cap). cbn [ABase.ab_addr ABase.ab_size] in cap.
  destruct (GzipOpenReturnAU.ranges resv 32 D T L R R1 m st d lb lbl fk ra sp tp fc lo B ltac:(lia) entry (proj1 (proj1 cp1))) as (stacklo & ceiling & _).
  unfold GzCallAU.GZA_PAGE in floor. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  assert (uq : bv_unsigned (wz q)=q) by (apply unsigned_lit;lia).
  assert (count_mode : 0<n) by (rewrite length_app;cbn;lia).
  assert (below : bv_unsigned modew<=bv_unsigned (wz q)-176) by (rewrite uq;lia).
  pose proof child as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rows & _)].
  pose proof (GzipOpenUnwindAU.descriptor _ m1 _ _ rows below) as unw.
  assert (prefix1 : GzipPrintShadowAU.prefix_clean m1).
  { eapply GzipPrintShadowAU.prefix_apres;[exact prefix|exact pres1|]. intros y where_ [bad|ctrl];[exact bad|]. rewrite thread in ctrl;exact (GzipPrintShadowAU.outside_controls _ where_ ctrl). }
  assert (mode1 : bytes_at psegsAUS m1 (bv_unsigned modew) (map (Z_to_bv 8) (mode++[0]))).
  { eapply (GzipOpenStringAU.bytes resv) with (bk:=ABase.mkABlock (ABase.ABFake c) slot room);
      [exact entry|exact cp1|exact bk_mode|exact low|rewrite length_map;exact high|exact modestr]. }
  assert (shadow1 : GzOpenSAU.str_shA R1 m1 (bv_unsigned modew) n n)
    by (exact (GzipOpenStringAU.fake resv D T L R R1 m m1 st st1 d d1 lb lbl (fresh::lbl) fk ra sp tp fc fc1 lo B c slot room (bv_unsigned modew) n entry cp1 fake alg low high count_mode shadow)).
  assert (live : In (ABase.HB (fst (fst fresh)) addr 19) (GzCallAU.gz_blocksA lb (fresh::lbl) fk)).
  { rewrite <-addr1,<-size1;apply (GzipDescriptorSurviveAU.listed lb (fresh::lbl) fk fresh);now left. }
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap1 live) as (_ & _ & amax);change (addr+19<=ATOP) in amax.
  assert (addrword : bv_unsigned (wz addr)=addr) by (apply unsigned_lit;lia).
  assert (len : (length path<=16)%nat) by (apply GzDopenRunS.gzdopen_path_len32;unfold GzStateS.gz_s32;lia).
  assert (body : bytes_at psegsAUS m1 addr (map (Z_to_bv 8) path++[Z_to_bv 8 0])).
  { change (rw_cells psegsAUS m1 addr ([CB (length path) (F_fmt_fp_lib.zb path);CB 1 [Z_to_bv 8 0]]++[CB (Z.to_nat (18-zlength path)) junk])) in text.
    apply Startup_kit.rw_cells_app in text as [part _]. apply rw_cells_bytes_at in part;exact part. }
  pose proof (GzDopenRunS.gzdopen_path_max fd) as max_path.
  pose proof (GzipDescriptorInnerAU.state resv (D-32) (T-1) L R1 m1 st1 d1 lb (fresh::lbl) fk lo B path mode
    (fst (fst fresh)) addr 19 c slot room (wz Desc.PC_GZD_ORET) (wz q) gp tp u0 u1 u2 modew fdw (wz addr) fd fdw modew x3 x4 x5 x6 x7
    (wz addr) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 signed fdok ltac:(lia) ltac:(lia) ltac:(rewrite addrword;lia) nonzero
    ltac:(lia) unw child pin1 prefix1 live ltac:(lia) ltac:(lia) ltac:(rewrite addrword;exact body) (GzDopenRunS.gzdopen_path_bytes fd) max_path
    fake alg low high mode1 chars shadow1) as inner.
  destruct (GzDopenRunS.gz_open_m_totL ZHooksD.G0 path fd mode max_path (ZHooksS.gs0 d1)) as (r & [t sc cfg sy er log] & used & run & _).
  destruct (GzDopenRunS.gz_open_m_sck ZHooksD.G0 path fd mode _ r _ run) as [sc_eq cfg_eq].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs0] in sc_eq,cfg_eq. subst sc cfg.
  rewrite GzDopenRunS.gzd_k_some. eapply (ZliftSKitA.zliftS_seqA (ModelA.amallocD resv) ModelA.afreeD R1 _ _ ZHooksD.G0
    (fun hk=>GzOpenM.gz_open_m hk path fd mode) (GzDopenRunS.gzd_t b) d1 r t sy er log r t sy er [ZHooksD.ZF b] st1 _ Q).
  - exact run.
  - reflexivity.
  - eapply ZliftDexitA.zliftS_dexitA;[exact run|exact inner].
  - intros dx sx Rx msx [returned [_ [scx [cfgx tx]]]]. cbn [snd] in scx,cfgx,tx. change (DState.d_alloc_n dx=t) in tx.
    destruct returned as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & w3 & w4 & w5 & w6 & mx & lblx & p & Fx & fcx & -> & cp & bk2 & lk2 & rep & floats2).
    destruct (GzipDescriptorFrameAU.pop resv D (T-1) L R1 Rx m1 mx st1 sx d1 dx lb (fresh::lbl) lblx fk ra sp tp fc1 fcx lo B [C8 s2;C8 s1;C8 s0;C8 ra]
      ltac:(lia) eq_refl parent frame1 cp) as [frame2 cp2].
    pose proof (Second.consecutive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cp1 cp2) as joined.
    destruct (GzipDescriptorPostAU.mask resv D T L R R1 m st d lb lbl fk ra sp tp fc lo B st1 d1 m1 fresh fc1 ltac:(lia) entry cp1) as [mask fresh0].
    pose proof (GzDopenRunS.gz_open_m_tick ZHooksD.G0 path fd mode _ r _ run) as clock. cbn [ZHooksS.gs_tick ZHooksS.gs0] in clock,tx.
    rewrite tick1 in clock. pose proof (GzDopenRunS.gzd_ticks_after _ t count0 ltac:(lia) clock) as clock_bound.
    pose proof cp2 as [(_ & _ & _ & _ & heap2 & rel2 & _ & _ & _ & _ & kept & _) _].
    assert (carry : forall k, In k (fresh::lbl) -> In k lblx).
    { intros k ik;destruct (kept k ik) as [ok|bad];[exact ok|]. exfalso. pose proof (H.AI_block AI _ _ _ _ _ (fst (fst k)) (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k) heap1 (GzipDescriptorSurviveAU.listed _ _ _ _ ik)) as (nz & _).
      apply (bad (LibBlkMapA.ab3_addr k));lia. }
    assert (old_b : index d1 (fresh::lbl) b=Some fresh) by (rewrite ids1;cbn [LibBlkMapA.bmapA];now rewrite N.eqb_refl).
    pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ rel1 old_b) as lookup1.
    assert (lookup2 : ZHooksD.blk_lookup b (DState.d_blocks dx)=Some (fst (fst fresh),LibBlkMapA.ab3_size fresh)).
    { destruct (bk2 _ _ lookup1) as [ok|bad];[exact ok|]. exfalso;apply (bad fresh (or_introl eq_refl) eq_refl (LibBlkMapA.ab3_addr fresh));lia. }
    assert (tmp : index dx lblx b=Some fresh).
    { apply (LibBlkMapKeepA.bmapA_keep _ _ _ _ _ _ rel1 rel2 (GzipDescriptorSurviveAU.ptrs _ _ _ _ _ _ _ heap2) old_b ltac:(congruence) (carry _ (or_introl eq_refl))). }
    assert (ret : ret_pc (wz Desc.PC_GZD_ORET)=wz Desc.PC_GZD_ORET) by (apply ret_pc_even;U.zlit).
    eapply next. exists fresh,addr,p,mx,lblx,Fx,fcx,w0,w1,w2,y1,y2,y3,y4,y5,y6,y7,w3,w4,w5,w6.
    split;[now rewrite ret|]. refine (conj joined (conj tmp (conj addr1 (conj size1 (conj fresh0 (conj mask (conj _ (conj _ (conj _ (conj _ (conj _ (conj frame2 (conj _ _))))))))))))).
    + intros x e at0;destruct (bk1 x e at0) as [at1|no1];[|now right]. destruct (bk2 x e at1) as [at2|no2];[now left|right].
      intros k member same a band;exact (no2 k (or_intror member) same a band).
    + intros k memk;apply carry;now right.
    + congruence.
    + congruence.
    + lia.
    + destruct r as [g|];[|exact rep]. destruct rep as [physical [owned path_ok]]. refine (conj physical (conj owned (conj path_ok _))).
      destruct (GzDopenRunS.gz_open_m_opened ZHooksD.G0 path fd mode _ g _ run) as (gm & fd' & start & shape).
      cbn [ZHooksS.gs_tick ZHooksS.gs0] in shape. rewrite tick1 in shape. destruct (GzDopenRunS.gzd_ticks_fresh _ count0 ltac:(lia)) as (first_id & second_id & first_tick & second_tick).
      eexists _,_,gm,fd',start. split;[exact shape|]. rewrite <-first_tick;exact (conj first_id second_id).
    + intros k na;rewrite floats2,floats1 by assumption;reflexivity.
Qed.
End DescriptorRun.
