(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun
  GzRunFacts GzRunS SysState GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzCallP GzLocaleP GzStateP GzReadP GzReadPW2 ZliftSExitP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU SchedRepSU GzRepsC GzReadSUW GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.

 
Definition fetch_m (f : nat) (g : gzst) : GH -> SMG (Z * gzst) :=
  fun hk => GzReadM.gz_fetch_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
              (@GzReadFuel.rd_decomp strerr f) hk f g.

 
Definition Lmap (d : DS) (LBL : list block) : N -> option block := LibBlkMap.bmap (d_blocks d) LBL.

 
Definition fetch_hpre (g : gzst) : Prop :=
  GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
  /\ (gz_how g = COPY -> gz_avail_in g = 0)
  /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
  /\ (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0).



Definition fetch_ids (d d' : DS) (g g' : gzst) : Prop :=
  (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (d_blocks d') = Some e ->
     ZHooksD.blk_lookup x (d_blocks d) = Some e \/ d_alloc_n d <= Z.of_N x)
  /\ (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (d_blocks d) = Some e ->
        ZHooksD.blk_lookup x (d_blocks d') = Some e \/ In x (gz_blks g))
  /\ (forall b, In b (gz_blks g') -> In b (gz_blks g) \/ d_alloc_n d <= Z.of_N b).

Section CallPreK.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Lemma gzs_call_pre_lbl : forall (F : actxSU) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block)
      (sp D TICKS : Z) (ra : word) (fc : bv 32),
    suactx_ok F -> MemInvSUcNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> ids_ok (d_blocks d) (d_alloc_n d) -> d_alloc_n d + TICKS < 2^31 ->
    0 <= D -> ac_lo F + D <= sp -> sp <= GzArmCallSU.gzarm_spU F -> sp mod 16 = 0 -> 0 <= TICKS <= ARM_TICKS_MAX ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP LibBlkMap.lbl_rel (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj)
      rauxv_ok RATP prelro_cells0 D TICKS m s d (ac_lb F ++ LA) LBL ra (Z_to_bv 64 sp) (Z_to_bv 64 RATP) fc (ac_lo F) (ac_ab F).
  Proof using Type.
    intros F d s m c LA LBL sp D TICKS ra fc AOK MI LBR IDS RMT D0 DLO DHI SP16 TR RA FC LOC.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SO & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & RU).
    destruct AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (vw_sched32 _ WF) as WS. pose proof (vw_alloc_n _ WF) as WA. pose proof (vw_cfg _ WF) as WC.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold GzArmCallSU.gzarm_spU, ARM_STACK_SU, ARM_TICKS_MAX, SU_DS_FRAME, SU_TR_FRAME in *.
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL _].
    assert (RT : 0 <= RATP < 2^64) by (unfold RATP; lia).
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre,
      TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
    rewrite !(unsigned_lit sp) by lia. rewrite !(unsigned_lit RATP) by exact RT.
    replace (RATP + -164) with RERRNO by (unfold RATP, RERRNO; lia).
    split.
    - split; [rewrite <- app_assoc; exact HP|].
      split; [exact LBR|].
      split; [exact (proj2 IDS)|].
      split; [exact AUX|].
      split; [lia|].
      split; [split; [exact SYSC| split; [exact STL| split; [lia| split; [exact MEMI| split; [left; lia| unfold RATP; lia]]]]]|].
      split; [split; [exact ERR| split; unfold RERRNO; lia]|].
      split; [unfold SchedRepSU.sched_repSU; exact AEF|].
      split; [exact ALO| exact BRK].
    - split; [reflexivity|].
      split; [exact SP16|].
      split; [exact RA|].
      split; [exact FC|].
      split; [exact AB47|].
      split; [exact PRE|].
      split; [exact LOC|].
      split; [exact WS|].
      split; [lia|].
      split; [lia|].
      split; [exact WC|].
      exact IDS.
  Qed.
End CallPreK.

Section FetchStep.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZFETCH_DEPTH_SU : Z.
   
  Hypothesis GZF : @GzReadSUW.gz_fetch_stmtSUW2 rc GzCallConcU.gzc_RHEAPU
    GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU
    drC irC GZFETCH_DEPTH_SU.
  Hypothesis GZFD : 0 <= GZFETCH_DEPTH_SU.

   
  Definition fetch_post (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (sp p : Z) (g : gzst)
      (n : Z) (rcv : Z) (g' : gzst) (d' : DS) (st' : PState) (m' : mem) (LBL' : list block) (fc' : bv 32) : Prop :=
    MemInvSUcNL hp F d' st' m' c LA LBL' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))
    /\ presSU F (winArmSU F) m m' /\ magree psegsUS (fun a => sp <= a) m m' /\ frm0 fc'
    /\ List.NoDup (map fst (d_blocks d')) /\ ids_ok (d_blocks d') (d_alloc_n d')
    /\ LibBlkMap.lbl_rel (d_blocks d') LBL'
    /\ GzArmCallSU.zlift_exitU d d' /\ ps_so st' = ps_so st
    /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + n
    /\ GzStateP.gzrep psegsUS drC irC m' (Lmap d' LBL') p g'
    /\ GzReadM.gz_rhinv g' /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
    /\ (gz_how g' = COPY -> gz_avail_in g' = 0) /\ GzReadRun.gz_msgok g' /\ GzReadRun.gz_rdWB g'
    /\ GzStateP.gz_in_heap (Lmap d' LBL') g' ((ac_lb F ++ LA) ++ LBL')
    /\ GzReadPW2.rd_f2s g' d'
    /\ GzReadPW2.blk_mkeep g g' (Lmap d LBL) (Lmap d' LBL')
    /\ GzCallP.gz_lkeep LibBlkMap.bmap d d' LBL LBL'
    /\ (exists f gh', fetch_m f g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((rcv, g'), gh'))
    /\ GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
         GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
         (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL
         (fun a => GzStateP.gzfp (Lmap d LBL) p g a \/ GzReadP.no_buf a) (ac_lo F) m st' d' m' LBL' fc' (ac_ab F)
    /\ fetch_ids d d' g g'.

  Lemma gzs_xin : forall (d : DS) LBL p g m a,
    GzStateP.gzrep psegsUS drC irC m (Lmap d LBL) p g ->
    (GzStateP.gzfp (Lmap d LBL) p g a \/ GzReadP.no_buf a) -> in_block LBL a.
  Proof using Type.
    intros d LBL p g m a REP [[Ha|(b & k & _ & _ & Hk & Hr)]|[]].
    - destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (k0 & K0 & A0 & S0) & _).
      exists k0. split; [exact (LibBlkMap.bmap_In _ _ _ _ K0) | lia].
    - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr].
  Qed.

   
  Lemma gzs_fetch_call : forall {B : Type} (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
      (sp p : Z) (g : gzst) (f : nat) (k : Z * gzst -> GH -> SMG B)
      (n1 : Z * gzst -> Z) (N1 j1 : Z) (R1 : Z * gzst -> list N -> Prop) (n2 j2 : Z) (own2 : Z * gzst -> list N) (R2 : Z * gzst -> B -> list N -> Prop)
      (Q : B * DS -> PState -> machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) -> ids_ok (d_blocks d) (d_alloc_n d) ->
    d_alloc_n d + N1 < 2^31 -> GzReadPW2.GZFETCH_TICKS_W <= N1 -> (forall a, 0 <= n1 a <= N1) ->
    ac_lo F + GZFETCH_DEPTH_SU <= sp -> sp <= GzArmCallSU.gzarm_spU F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc -> GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    0 <= p < 2^64 -> GzHandleSU.gz_ptrU p -> (bv_unsigned (Z_to_bv 64 RATP) + (-164)) mod 4 = 0    
    ->
    GzStateP.gzrep psegsUS drC irC m (Lmap d LBL) p g ->
    GzStateP.gz_in_heap (Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL) ->
    fetch_hpre g -> GzReadPW2.rd_f2s g d -> (GzReadM.GZ_RD_FUEL <= f)%nat ->
    GzRunFacts.gz_runLd n1 j1 ZHooksD.G0 (fetch_m f g) (gz_blks g) R1 ->
    (forall a kept, R1 a kept -> forall b, In b (gz_blks (snd a)) -> In b kept) ->
    (forall a kept, R1 a kept -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
    (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (k a)) ->
    (forall rcv g' d' st' m' LBL' fc' (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word),
       fetch_post F d st m c LA LBL sp p g (n1 (rcv, g')) rcv g' d' st' m' LBL' fc' ->
       (exists kept, R1 (rcv, g') kept) ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (rcv, g')) d') st' Q
         (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsUS))) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (fetch_m f g hk) (fun a => k a hk)) d) st Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gz_fetch) fc None m (seg_rom psegsUS)).
  Proof using GZF GZFD.
    intros B F d st m c LA LBL sp p g f k n1 N1 j1 R1 n2 j2 own2 R2 Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6 FR fc AOK NL LBR NDB IDS ROOM NT NB DLO DHI SP16 RA FC LOC PR PTR ERRA REP INH HPRE F2S FU RUN1d RINC RUN2
      LF2 K.
    pose proof (GzRunFacts.gz_runL_of_runLd n1 N1 j1 ZHooksD.G0 (fetch_m f g) (gz_blks g) R1 (fun a => proj2 (NB a)) RUN1d) as RUN1.
    pose proof F2S as (_ & SW & _).
    destruct (RUN1d (ZHooksS.gs0 d) SW) as (a & gh' & es & E & LG & _ & _ & EV & TK & NTK & _ & _ & _ & HR1).
    destruct a as [rcv g'].
    pose proof NL as (_ & _ & WF0 & _).
    assert (T0 : 0 <= d_alloc_n d) by (pose proof (vw_alloc_n _ WF0); lia).
    assert (EV0 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] es) by exact EV.
    assert (RL : rev (ZHooksS.gs_log gh') = es).
    { rewrite LG. cbn [ZHooksS.gs_log ZHooksS.gs0]. rewrite app_nil_r, rev_involutive. reflexivity. }
    assert (TB : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31) by (pose proof (NB (rcv, g')); lia).
    assert (EV1 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh'))) by (rewrite RL; exact EV0).
    assert (TB1 : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2^31) by (rewrite RL; exact TB).
    assert (IDL : forall y, In y (d_blocks d) -> Z.of_N (fst y) < d_alloc_n d)
      by (intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS) y Hy)).
    pose proof (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 (fetch_m f g) d (rcv, g') gh' (gz_blks g)
                  E EV1 T0 TB1 NDB) as FL.
    pose proof (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 (fetch_m f g) d (rcv, g') gh' (gz_blks g)
                  E EV1 T0 TB1 NDB IDL) as DL.
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (fetch_m f g) k d N1 j1 n2 j2 (gz_blks g) R1 own2
              R2 st _ Q _ SW RUN1 RUN2 LF2).
    - eapply GzLiftSeqP.gzl_implM_leaves; [eapply GzLiftSeqP.gzl_implM_leaves|].
      2: exact FL.
      2: exact DL.
      refine (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 _ d (rcv, g') gh' st _ _ E _).
      refine (GZF p g a1 a2 f FU d st (ac_lb F ++ LA) LBL m ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP)
                t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc (ac_lo F) (ac_ab F) _ _ _ _ _ _ _ _ _).
      + split; [apply unsigned_lit; lia | split; reflexivity].
      + refine (gzs_call_pre_lbl hp F d st m c LA LBL sp GZFETCH_DEPTH_SU GzReadPW2.GZFETCH_TICKS_W ra fc AOK NL LBR _ _ GZFD DLO DHI SP16 _ RA FC LOC); [exact IDS | lia | unfold GzReadPW2.GZFETCH_TICKS_W, ARM_TICKS_MAX; lia].
      + exact REP.
      + exact INH.
      + exact (conj PTR HPRE).
      + exact F2S.
      + exact ERRA.
      + intros a0 [].
      + intros a0 [].
    - intros [rcv0 g0] d1 s1' ms1 (((POST & FA & ZX & TKD & SO') & FRSH) & DRP).
      cbn [fst snd] in FA, FRSH, DRP. injection FA as -> ->.
      cbv beta iota in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                        & -> & GPOST & LK & INH' & F2S' & (((REP' & RH') & WQ' & UI' & CP0') & MK & MSG' & WB')).
      cbn [fst snd] in *.
      pose proof GPOST as ((_ & _ & _ & _ & LRB' & _) & (FRM' & _) & NDB' & IDS').
      pose proof NL as (_ & _ & WF & _).
      assert (ALB : d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + n1 (rcv, g')).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF) as WA. pose proof (NB (rcv, g')) as NBa. clear - WA ROOM NTK NBa.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (ALN : 0 <= d_alloc_n d1 < 2^31) by (pose proof (vw_alloc_n _ WF); pose proof (NB (rcv, g')); lia).
      assert (SPR : ac_lo F <= sp <= GzArmCallSU.gzarm_spU F) by lia.
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d d1 st s1' m m' c LA LBL LBL' _ sp fc'
                  AOK SPR NL GPOST (fun a Ha => gzs_xin d LBL p g m a REP Ha) ZX ALN SO')
        as (NL' & PRC & MAG & FRM'' & NDB'' & IDS'').
      assert (FIDS : fetch_ids d d1 g g').
      { split; [exact FRSH|]. split; [exact DRP|].
        intros b Hb. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b (RINC _ _ HR1 b Hb)) as [Hb'|Hb'];
          [left; exact Hb'| right].
        exact (GzLiftSeqP.gzl_granted_ge es (d_alloc_n d) (gz_blks g) [] EV0 T0 TB b Hb'). }
      apply (K rcv g' d1 s1' m' LBL' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F').
      2: { exists (GzRunS.gz_kept (gz_blks g) es). exact HR1. }
      unfold fetch_post.
      refine (conj NL' (conj PRC (conj MAG (conj FRM'' (conj NDB'' (conj IDS'' (conj LRB' (conj ZX (conj SO'
               (conj ALB (conj _ (conj RH' (conj WQ' (conj UI' (conj CP0' (conj MSG' (conj WB' (conj INH' (conj F2S'
               (conj MK (conj LK (conj (ex_intro _ f (ex_intro _ gh' E)) (conj GPOST FIDS))))))))))))))))))))))).
      exact REP'.
  Qed.
End FetchStep.

 
Definition skip_m (f sf : nat) (g : gzst) : GH -> SMG (Z * gzst) :=
  fun hk => GzReadM.gz_skip_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
              (@GzReadFuel.rd_decomp strerr f) hk sf f g.
Definition skip_hpre (g : gzst) : Prop :=
  GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
  /\ 0 < gz_skip g /\ (gz_how g = COPY -> gz_avail_in g = 0)
  /\ (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0)
  /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
  /\ (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0).

Section SkipStep.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZSKIP_DEPTH_SU : Z.
   
  Hypothesis GZK : @GzReadSUW.gz_skip_stmtSUW2 rc GzCallConcU.gzc_RHEAPU
    GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
    GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU
    drC irC GZSKIP_DEPTH_SU.
  Hypothesis GZKD : 0 <= GZSKIP_DEPTH_SU.

   
  Definition skip_post (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (sp p : Z) (g : gzst)
      (f sf : nat)
      (n : Z) (rcv : Z) (g' : gzst) (d' : DS) (st' : PState) (m' : mem) (LBL' : list block) (fc' : bv 32) : Prop :=
    MemInvSUcNL hp F d' st' m' c LA LBL' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))
    /\ presSU F (winArmSU F) m m' /\ magree psegsUS (fun a => sp <= a) m m' /\ frm0 fc'
    /\ List.NoDup (map fst (d_blocks d')) /\ ids_ok (d_blocks d') (d_alloc_n d')
    /\ LibBlkMap.lbl_rel (d_blocks d') LBL'
    /\ GzArmCallSU.zlift_exitU d d' /\ ps_so st' = ps_so st
    /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + n
    /\ GzStateP.gzrep psegsUS drC irC m' (Lmap d' LBL') p g'
    /\ GzReadM.gz_rhinv g' /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
    /\ (gz_how g' = COPY -> gz_avail_in g' = 0) /\ GzReadRun.gz_msgok g' /\ GzReadRun.gz_rdWB g'
    /\ GzStateP.gz_in_heap (Lmap d' LBL') g' ((ac_lb F ++ LA) ++ LBL')
    /\ GzReadPW2.rd_f2s g' d'
    /\ GzReadPW2.blk_mkeep g g' (Lmap d LBL) (Lmap d' LBL')
    /\ GzCallP.gz_lkeep LibBlkMap.bmap d d' LBL LBL'
    /\ (exists gh', skip_m f sf g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((rcv, g'), gh'))
    /\ GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
         GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
         (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL
         (fun a => GzStateP.gzfp (Lmap d LBL) p g a \/ GzReadP.no_buf a) (ac_lo F) m st' d' m' LBL' fc' (ac_ab F)
    /\ fetch_ids d d' g g'.

   
  Lemma gzs_skip_call : forall {B : Type} (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
      (sp p : Z) (g : gzst) (f sf : nat) (k : Z * gzst -> GH -> SMG B)
      (n1 : Z * gzst -> Z) (N1 j1 : Z) (R1 : Z * gzst -> list N -> Prop) (n2 j2 : Z) (own2 : Z * gzst -> list N) (R2 : Z * gzst -> B -> list N -> Prop)
      (Q : B * DS -> PState -> machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) -> ids_ok (d_blocks d) (d_alloc_n d) ->
    d_alloc_n d + N1 < 2^31 -> GzReadSUW.GZSKIP_TICKS_WU <= N1 -> (forall a, 0 <= n1 a <= N1) ->
    ac_lo F + GZSKIP_DEPTH_SU <= sp -> sp <= GzArmCallSU.gzarm_spU F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc -> GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    0 <= p < 2^64 -> GzHandleSU.gz_ptrU p -> (bv_unsigned (Z_to_bv 64 RATP) + (-164)) mod 4 = 0    
    ->
    GzStateP.gzrep psegsUS drC irC m (Lmap d LBL) p g ->
    GzStateP.gz_in_heap (Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL) ->
    skip_hpre g -> GzReadPW2.rd_f2s g d -> (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    GzRunFacts.gz_runLd n1 j1 ZHooksD.G0 (skip_m f sf g) (gz_blks g) R1 ->
    (forall a kept, R1 a kept -> forall b, In b (gz_blks (snd a)) -> In b kept) ->
    (forall a kept, R1 a kept -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
    (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (k a)) ->
    (forall rcv g' d' st' m' LBL' fc' (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word),
       skip_post F d st m c LA LBL sp p g f sf (n1 (rcv, g')) rcv g' d' st' m' LBL' fc' ->
       (exists kept, R1 (rcv, g') kept) ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (rcv, g')) d') st' Q
         (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsUS))) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (skip_m f sf g hk) (fun a => k a hk)) d) st Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gz_skip) fc None m (seg_rom psegsUS)).
  Proof using GZK GZKD.
    intros B F d st m c LA LBL sp p g f sf k n1 N1 j1 R1 n2 j2 own2 R2 Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6 FR fc AOK NL LBR NDB IDS ROOM NT NB DLO DHI SP16 RA FC LOC PR PTR ERRA REP INH HPRE F2S FU FS RUN1d RINC RUN2
      LF2 K.
    pose proof (GzRunFacts.gz_runL_of_runLd n1 N1 j1 ZHooksD.G0 (skip_m f sf g) (gz_blks g) R1 (fun a => proj2 (NB a)) RUN1d) as RUN1.
    pose proof F2S as (_ & SW & _).
    destruct (RUN1d (ZHooksS.gs0 d) SW) as (a & gh' & es & E & LG & _ & _ & EV & TK & NTK & _ & _ & _ & HR1).
    destruct a as [rcv g'].
    pose proof NL as (_ & _ & WF0 & _).
    assert (T0 : 0 <= d_alloc_n d) by (pose proof (vw_alloc_n _ WF0); lia).
    assert (EV0 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] es) by exact EV.
    assert (RL : rev (ZHooksS.gs_log gh') = es).
    { rewrite LG. cbn [ZHooksS.gs_log ZHooksS.gs0]. rewrite app_nil_r, rev_involutive. reflexivity. }
    assert (TB : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31) by (pose proof (NB (rcv, g')); lia).
    assert (EV1 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh'))) by (rewrite RL; exact EV0).
    assert (TB1 : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2^31) by (rewrite RL; exact TB).
    assert (IDL : forall y, In y (d_blocks d) -> Z.of_N (fst y) < d_alloc_n d)
      by (intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS) y Hy)).
    pose proof (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 (skip_m f sf g) d (rcv, g') gh' (gz_blks g)
                  E EV1 T0 TB1 NDB) as FL.
    pose proof (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 (skip_m f sf g) d (rcv, g') gh' (gz_blks g)
                  E EV1 T0 TB1 NDB IDL) as DL.
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (skip_m f sf g) k d N1 j1 n2 j2 (gz_blks g) R1 own2
              R2 st _ Q _ SW RUN1 RUN2 LF2).
    - eapply GzLiftSeqP.gzl_implM_leaves; [eapply GzLiftSeqP.gzl_implM_leaves|].
      2: exact FL.
      2: exact DL.
      refine (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 _ d (rcv, g') gh' st _ _ E _).
      refine (GZK p g a1 a2 f sf FU FS d st (ac_lb F ++ LA) LBL m ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP)
                t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc (ac_lo F) (ac_ab F) _ _ _ _ _ _ _ _ _).
      + split; [apply unsigned_lit; lia | split; reflexivity].
      + refine (gzs_call_pre_lbl hp F d st m c LA LBL sp GZSKIP_DEPTH_SU GzReadSUW.GZSKIP_TICKS_WU ra fc AOK NL LBR _ _ GZKD DLO DHI SP16 _ RA FC LOC); [exact IDS | lia | unfold GzReadSUW.GZSKIP_TICKS_WU, ARM_TICKS_MAX; lia].
      + exact REP.
      + exact INH.
      + exact (conj PTR HPRE).
      + exact F2S.
      + exact ERRA.
      + intros a0 [].
      + intros a0 [].
    - intros [rcv0 g0] d1 s1' ms1 (((POST & FA & ZX & TKD & SO') & FRSH) & DRP).
      cbn [fst snd] in FA, FRSH, DRP. injection FA as -> ->.
      cbv beta iota in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                        & -> & GPOST & LK & INH' & F2S' & (((REP' & RH') & WQ' & UI' & CP0') & MK & MSG' & WB')).
      cbn [fst snd] in *.
      pose proof GPOST as ((_ & _ & _ & _ & LRB' & _) & (FRM' & _) & NDB' & IDS').
      pose proof NL as (_ & _ & WF & _).
      assert (ALB : d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + n1 (rcv, g')).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF) as WA. pose proof (NB (rcv, g')) as NBa. clear - WA ROOM NTK NBa.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (ALN : 0 <= d_alloc_n d1 < 2^31) by (pose proof (vw_alloc_n _ WF); pose proof (NB (rcv, g')); lia).
      assert (SPR : ac_lo F <= sp <= GzArmCallSU.gzarm_spU F) by lia.
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d d1 st s1' m m' c LA LBL LBL' _ sp fc'
                  AOK SPR NL GPOST (fun a Ha => gzs_xin d LBL p g m a REP Ha) ZX ALN SO')
        as (NL' & PRC & MAG & FRM'' & NDB'' & IDS'').
      assert (FIDS : fetch_ids d d1 g g').
      { split; [exact FRSH|]. split; [exact DRP|].
        intros b Hb. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b (RINC _ _ HR1 b Hb)) as [Hb'|Hb'];
          [left; exact Hb'| right].
        exact (GzLiftSeqP.gzl_granted_ge es (d_alloc_n d) (gz_blks g) [] EV0 T0 TB b Hb'). }
      apply (K rcv g' d1 s1' m' LBL' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F').
      2: { exists (GzRunS.gz_kept (gz_blks g) es). exact HR1. }
      unfold skip_post.
      refine (conj NL' (conj PRC (conj MAG (conj FRM'' (conj NDB'' (conj IDS'' (conj LRB' (conj ZX (conj SO'
               (conj ALB (conj _ (conj RH' (conj WQ' (conj UI' (conj CP0' (conj MSG' (conj WB' (conj INH' (conj F2S'
               (conj MK (conj LK (conj (ex_intro _ gh' E) (conj GPOST FIDS))))))))))))))))))))))).
      exact REP'.
  Qed.
End SkipStep.
