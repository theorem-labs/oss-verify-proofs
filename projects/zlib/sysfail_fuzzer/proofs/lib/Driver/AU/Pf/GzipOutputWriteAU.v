(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOutputBindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzDeflCvSAU GzCallInstSAU GzRepsCAU GzWriteSAU
  GzDpostSeqAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf6AU GzCompPf7AU GzCompPf4AU GzipWriteSetupAU GzipDirectInputAU GzipLoopRoundAU
  GzipCompEntryAU GzipStreamWindowAU GzipOutputHandleAU GzipCompressErrorStateAU GzipRuntimePinAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Definition result_machine (ok : bool) SP gp tp t0 t1 t2 p xn nout a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m :=
  let ea := GzCallInstSAU.gzc_errno_addrA tp in
  GzCompPfAU.gzc_any (wz GzCompPf6AU.GZC_1148) SP gp tp t0 t1 t2 (wz (shadow_of p+1)) (wz (p+136))
    a0 a1 a2 a3 a4 a5 a6 a7 (wz (2^31)) (wz SHB) (wz nout) (wz xn) (wz (shadow_of p+3)) (wz (shadow_of p+20))
    (wz (p+8)) (wz (p+160)) (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F (if ok then GzCompPf4AU.GZC_1272 else GzCompPf7AU.GZC_1572) fc m.

Section Output.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSAU.cpreA rc (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSAU.cpostA rc (Heap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation entry := (GzipCompEntryAU.gzcm_entryAU (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => Heap.aresv_ok L resv) GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzCallInstSAU.gzc_sys_pre_lawA (GzCallInstSAU.gzc_aheap_below_lawA AI) (GzCallInstSAU.gzc_aheap_fp_lawA AI)
    GzCallInstSAU.gzc_rt_shbase_lawA (GzCallInstSAU.gzc_aheap_above_imgA AI)).
  #[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).


  #[local] Abbreviation point := GzipLoopRoundAU.checkpoint.

  Definition needed :=
    GzWriteSAU.GZCOMP_NOREC_DEPTH_AU GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
      GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA
      GzStackDepthsSA.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA.

  Definition fuel g := S (Z.to_nat (GzCompModelL.wno g-gz_next g)).

  Definition returned D sp tp L R LB LBL FK lo B m0 st d0 g0 p m (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) g fc cs base q gp F ms :=
    exists ok n m' d' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
      let g' := gz_set_next n (gz_set_again 0 g) in
      (if (ok : bool) then n=q else gz_next g <= n < q /\ 0 <= DslZlibS.zt_errno (DState.d_t d') < 2^31 /\ a0=wz (-1)) /\
      GzWrite_m.wr_out (ZHooksS.hooksS ZHooksD.G0) (fuel g) g (ZHooksS.gs0 d) = Prog.MRet ((ok,g'),ZHooksS.gs0 d') /\
      d' = ZliftSKitP.zexit (ZHooksS.gs0 d') d0 /\
      point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m' d' g' fc /\
      rw_cells psegsAUS m' (bv_unsigned sp-272) cs /\ GzipWriteSetupAU.calibrated m' (bv_unsigned sp) p (bv_unsigned tp-164) /\ wmono psegsAUS m m' /\
      ms = result_machine ok (bv_unsigned sp) gp tp t0 t1 t2 p (base+n) (base+q)
        a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m'.

  Lemma complete_checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc m' d' n b os k q z ds :
    let base := ab3_addr k in let X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0 in
    point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    cpost D sp tp L R LB LBL FK X lo m0 st d' m' LBL fc B R ->
    gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds -> gz_next_out g = GpBuf q ->
    gz_out g = Some (b,os) -> bmapA (DState.d_blocks d) LBL b = Some k -> gz_next g <= n <= q ->
    d' = ZliftSKitP.zexit (ZHooksS.gs0 d') d0 -> DState.d_sched32 d' = DState.d_sched32 d0 ->
    DState.d_cfg d' = DState.d_cfg d0 -> DState.d_alloc_n d' = DState.d_alloc_n d0 ->
    wmono psegsAUS m m' ->
    (forall x : word, (exists k', In k' (LB++LBL) /\ ab3_addr k' <= bv_unsigned x < ab3_addr k'+ab3_size k') ->
      ~ (p+76 <= bv_unsigned x < p+80) -> ~ (p+8 <= bv_unsigned x < p+16) -> m' x = m x) ->
    rw_cells psegsAUS m' (p+8) [C8 (wz (base+n))] -> rw_cells psegsAUS m' (p+76) [C4 (wz 0)] ->
    rw_cells psegsAUS m' (p+160) [C8 (wz (base+q))] -> rw_cells psegsAUS m' (p+168) [C4 (wz (gz_avail_out g))] ->
    point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m' d' (gz_set_next n (gz_set_again 0 g)) fc.
  Proof.
    intros base X (before & saved & _ & _ & _ & blocks & size0 & self0 & ids0) after size direct stream next output mapped
      range exit sched cfg alloc mono kept f8 f76 f160 f168.
    assert (blocks' : DState.d_blocks d' = DState.d_blocks d0) by (rewrite exit; reflexivity).
    pose proof (GzipOutputHandleAU.wrote L R _ L R _ LB LBL FK m m' d d' g p b os k q z ds n
      (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 before)))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 after))))))
      (proj1 saved) size direct stream next output mapped range ltac:(congruence) mono kept f8 f76 f160 f168) as rebuilt.
    split; [exact after|]. split; [eapply GzipCompressErrorStateAU.compose; [exact saved|exact rebuilt|exact size0]|].
    exact (conj sched (conj cfg (conj alloc (conj blocks' (conj size0 (conj self0 ids0)))))).
  Qed.

  Lemma run D T sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc0 fc cs caller b os k q
      gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F :
    let SP := bv_unsigned sp in let base := ab3_addr k in
    needed <= D -> gz_size g <> 0 -> gz_direct g = 0 -> gz_next g < q ->
    gz_out g = Some (b,os) -> bmapA (DState.d_blocks d) LBL b = Some k -> gz_next_out g = GpBuf q ->
    cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B -> handle m0 d0 LBL p g0 ->
    point D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    d = ZliftSKitP.zexit (ZHooksS.gs0 d) d0 ->
    rw_cells psegsAUS m (SP-272) cs -> Z.of_nat (cells_size cs)=272 ->
    GzipWriteSetupAU.calibrated m SP p (bv_unsigned tp-164) ->
    evtF psegsAUS R (returned D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc cs base q gp F)
      (GzipWriteSetupAU.machine SP gp tp t0 t1 t2 p (base+gz_next g) (base+q) a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof.
    intros SP base fits size direct positive output mapped next pre h0 point0 exit frame width slots.
    pose proof point0 as (post & saved & sched & cfg & alloc & blocks & size0 & self0 & ids0).
    pose proof (proj1 saved) as h. pose proof (proj1 (proj2 h)) as rep.
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 post)))))) as heap.
    pose proof h0 as (_ & rep0 & _ & _ & owned0).
    assert (room : 272 <= D) by (assert (272 <= needed) by (apply Z.leb_le; reflexivity); lia).
    destruct (entry D T 272 L R m0 st d0 LB LBL FK caller sp tp fc0 lo B p g0 ltac:(lia) pre rep0 owned0)
      as (_ & _ & (low & _ & _ & _ & _) & (_ & extent) & _ & _ & fp & (pos & top) & floor & _).
    fold SP in low.
    destruct (GzipStreamWindowAU.buffers _ _ m d LB LBL p g h size direct)
      as (z & ds & b' & bytes & k' & q' & input & tail & stream & _ & _ & _ & out' & map' & listed & next' & nx & cap & bound & _ & ao & cursors & f8 & data & _).
    rewrite output in out'. injection out' as <- <-. rewrite mapped in map'. injection map' as <-.
    rewrite next in next'. injection next' as <-. destruct cursors as (_ & _ & f160 & f168).
    replace (p+136+AddrAUS.o_z_stream__next_out) with (p+160) in f160 by ring.
    replace (p+136+AddrAUS.o_z_stream__avail_out) with (p+168) in f168 by ring.
    destruct (GzipDirectInputAU.write_fields _ _ _ _ _ _ rep) as (fd & again & signed).
    destruct (GzipCompEntryAU.gzcm_fieldsAU _ _ _ _ _ _ rep) as (_ & _ & _ & _ & block).
    assert (member : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; now right).
    destruct (GzipStreamWindowAU.buffer_location _ _ _ _ _ _ heap member) as (addr & limit & _).
    assert (image : 0 < AddrAUS.img_hi) by (apply Z.ltb_lt; reflexivity).
    pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & _).
    assert (sep : base+q <= p \/ p+248 <= base+gz_next g).
    { destruct (apart b k (GzStateP.in_owned_out _ _ _ output) mapped); unfold base; [left|right]; lia. }
    assert (wno : GzCompModelL.wno g=q) by (unfold GzCompModelL.wno; rewrite next; reflexivity).
    pose proof h as (_ & _ & _ & ((well & _) & _) & _).
    destruct well as (_ & want & _ & _ & _ & _ & _ & _ & _ & init).
    destruct (init size) as (sz & _ & _ & _ & compressed).
    destruct (compressed direct) as (bo & bo_bytes & dz & state & count & bo_found & len & vals & _).
    rewrite output in bo_found; injection bo_found as <- <-.
    change (Z.of_nat (length os) = gz_want g) in len.
    assert (src_len : length (GzCompModelL.wsrc g) = Z.to_nat (q-gz_next g)).
    { unfold GzCompModelL.wsrc,GzWrite_m.zfirst,GzWrite_m.zskip; rewrite wno,output;
      unfold GzCompModelL.wnx; cbn [GzWrite_m.buf_bytes]; rewrite length_firstn,length_skipn. apply Nat.min_l. clear -len sz nx cap; lia. }
    assert (values : Forall (fun v => 0 <= v < 256) (GzCompModelL.wsrc g))
      by (unfold GzCompModelL.wsrc,GzWrite_m.zfirst,GzWrite_m.zskip; apply GzCompModelL.forall_firstn_keep,GzCompModelL.forall_skipn_keep; rewrite output; exact vals).
    set (X := gzfpA (bmapA (DState.d_blocks d0) LBL) p g0).
    assert (own : forall a, X a -> exists j, In j (LB++LBL) /\ ab3_addr j <= a < ab3_addr j+ab3_size j)
      by (intros a hit; exact (proj2 (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 pre)) h0 hit))).
    assert (pre_fc : cpre D T L R m0 st d0 LB LBL FK caller sp tp fc lo B)
      by (destruct pre as [data0 (thread & aligned & even & _ & facts)];
          exact (conj data0 (conj thread (conj aligned (conj even (conj (proj1 (proj2 post)) facts)))))).
    pose proof (proj1 (proj2 (proj2 (proj1 post)))) as stack.
    destruct (Frame.stk_split psegsAUS m lo (SP-272) SP stack ltac:(lia)) as [stk _].
    pose proof (proj1 (proj2 pre)) as tp0.
    assert (safe : forall x, base+gz_next g <= x < base+q ->
      ~ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA tp x)
      by (intros address in_window; rewrite tp0; eapply (GzCallInstSAU.gzc_aheap_off_xsysA AI _ _ _ _ _ _ address heap member);
          change (ab3_addr k <= address < ab3_addr k+ab3_size k); unfold base in in_window; lia).
    assert (shadow : TrampSysStmt2SAU.buf_asanA m R (base+gz_next g) (q-gz_next g))
      by (eapply GzipDirectInputAU.allocated_window; [exact heap|exact member|unfold base; lia|unfold base; lia|lia]).
    unfold GzipWriteSetupAU.machine. replace (base+q) with (base+GzCompModelL.wno g) by now rewrite wno.
    rewrite <-wno in f160.
    eapply (GzipOutputBindAU.write_at resv D T fits (fuel g) _ caller sp tp fc m0 st d0 L R R LB LBL FK lo B X p base
      (gz_fd g) (gz_avail_out g) cs F g m d (wz (gz_again g)) (wz GzCompPf4AU.GZC_1044) gp t0 t1 t2 (wz (p+136))
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (wz (p+168)));
      [exact pre_fc|exact own|intros a inside; left; exact inside|exact pos|exact top|exact signed|reflexivity|change (cells_size cs = 272%nat); lia|
       clear -ao; lia|unfold base; lia|rewrite wno; exact (conj (proj1 nx) positive)|rewrite wno; unfold base; lia|
       rewrite wno; exact safe|rewrite wno; left; unfold base; lia|rewrite wno; exact sep|apply Nat.lt_succ_diag_r|
       rewrite wno; exact src_len|exact values|exact post|exact sched|exact cfg|exact alloc|exact exit|
       exact block|exact fp|exact frame|exact stk|exact slots|eapply rng_sub; [exact extent|lia|lia]|exact f8|exact f160|exact fd|exact again|exact f168|
       exact data|rewrite wno; exact shadow| |].
    - intros gh m' d' u0 u1 u2 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31
      wr gh_eq ex after sch cf al fr _ calibrated _ mono _ c8 c160 c168 c76 kept;
      rewrite wno,gh_eq in wr; rewrite wno in c8,c160; apply evtF_done;
      exists true,q,m',d',u0,u1,u2,u10,u11,u12,u13,u14,u15,u16,u17,u28,u29,u30,u31;
      split; [reflexivity|]; split; [exact wr|]; split; [exact ex|];
      split; [eapply complete_checkpoint; [exact point0|exact after|exact size|exact direct|exact stream|exact next|exact output|exact mapped|lia|exact ex|exact sch|exact cf|exact al|exact mono|exact kept|exact c8|exact c76|exact c160|exact c168]|];
      split; [exact fr|]; split; [exact calibrated|]; split; [exact mono|]; now rewrite wno.
    - intros n gh m' d' u0 u1 u2 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 digits
      wr gh_eq ex err after sch cf al fr _ calibrated _ mono _ c8 c160 c168 c76 kept.
    rewrite wno in digits,c160. change (0 <= n < q-gz_next g) in digits. rewrite gh_eq in wr; apply evtF_done;
      exists false,(gz_next g+n),m',d',u0,u1,u2,(wz (-1)),u11,u12,u13,u14,u15,u16,u17,u28,u29,u30,u31;
      split; [split; [lia|exact (conj err eq_refl)]|]; split; [exact wr|]; split; [exact ex|];
      split; [eapply complete_checkpoint; [exact point0|exact after|exact size|exact direct|exact stream|exact next|exact output|exact mapped|lia|exact ex|exact sch|exact cf|exact al|exact mono|exact kept| |exact c76|exact c160|exact c168]|];
      [replace (base+(gz_next g+n)) with (base+gz_next g+n) by ring; exact c8|];
      split; [exact fr|]; split; [exact calibrated|]; split; [exact mono|]; rewrite wno; replace (base+(gz_next g+n)) with (base+gz_next g+n) by ring; reflexivity.
  Qed.
End Output.
