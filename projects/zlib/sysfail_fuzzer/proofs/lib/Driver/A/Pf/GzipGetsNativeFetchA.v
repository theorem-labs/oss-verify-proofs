(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunL GzRunFacts GzBoundS GzRunS ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzReadSkipW ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftDropP GzLiftSeqP gzgets_siteP_kit gzgets_siteP_inv gzgets_siteP_model gzgets_siteP_loop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzLiftSeqA GzDpostMonoA GzCallA GzCallInstSA GzDpostSeqA GzReadSAW2 GzReadSAW2C GzRepsCA GzWriteSA ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AciLocaleSA AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcInvokeA GzipGetcReadTraceA GzipOpenReturnA GzipReadRetryInputA GzipReadRetryReportA
  GzipRuntimePinA WriterHandleA GzRdOpsNrPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateKeepA ShadowA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation image := psegsAS.
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinA.pin image loc).
Local Notation ticks := GzReadPW2.GZFETCH_TICKS_W.
Definition fresh_blocks {ptr target obj:Type} (d dx:DState.dstate ptr target obj) := forall x e,
  ZHooksD.blk_lookup x (DState.d_blocks dx)=Some e ->
  ZHooksD.blk_lookup x (DState.d_blocks d)=Some e \/ DState.d_alloc_n d<=Z.of_N x.
Definition kept_blocks {ptr target obj:Type} (d dx:DState.dstate ptr target obj) g := forall x e,
  ZHooksD.blk_lookup x (DState.d_blocks d)=Some e ->
  ZHooksD.blk_lookup x (DState.d_blocks dx)=Some e \/ In x (gz_blks g).
Definition resume := wz (AddrAS.f_gzgets+884).
Definition frame_size : Z := 176.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi heap GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA
  GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okA (fun l=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc image heap (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA
  GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition canonical := @GzReadSAW2C.gz_fetch_stmtSAW2K rc heap (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA
  GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA
  GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okA (fun l=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok l resv) (GzCallInstSA.gzc_aclientA AI) loc resv gd gi.

Definition specification depth : Prop :=
  ltac:(let old:=eval unfold canonical,GzReadSAW2C.gz_fetch_stmtSAW2K in (canonical depth) in
    lazymatch old with context C [GzCallA.gz_locale_pinA image loc] =>
      let new:=context C [pin] in exact new end).

Lemma from_canonical depth : canonical depth -> specification depth.
Proof.
  intros native p g a1 a2 f fuel L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 y1 y2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo bound regs start valid heap_g shape state pinned before after.
  eapply (native p g a1 a2 f fuel);try eassumption.
  first [exact (proj1 pinned)|exact (conj (proj1 pinned) (proj1 (proj2 pinned)))].
Qed.

Theorem call_from link (aligned_link:bv_unsigned link mod 2=0) D T child L R m st d lb lib fk ra sp gp tp fc lo bound p g fuel t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q :
  let child_sp:=wz (bv_unsigned sp-frame_size) in
  specification child -> 0<child<=D-frame_size -> ticks<=T -> pre D T L R m st d lb lib fk ra sp tp fc lo bound ->
  mem_inv image m -> stk image m lo (bv_unsigned sp-frame_size) -> pin m tp -> handle m d lib p g ->
  0<p<2^64 -> gz_mode g=GZ_READ -> gz_have g=0 -> (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) ->
  GzBoundS.gz_lowU g -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> GzReadSAW2.rd_f2sA g d ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat ->
  (forall code h gh es d' st' R' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc' mf lib',
    gzgets_siteP_kit.fetch_m fuel g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((code,h),gh) ->
    ZHooksS.gs_log gh=rev es -> gzgets_siteP_model.gm_PDR g (code,h) (GzRunS.gz_kept (gz_blks g) es) ->
    GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es -> Z.of_nat (GzRunS.gz_ntick es)<=GzReadRunL.gz_fetch_nL g (code,h) ->
    ZHooksS.gs_tick gh=GzRunFacts.gz_tick_end (DState.d_alloc_n d) es -> fresh_blocks d d' -> kept_blocks d d' g ->
    (code=0 \/ code= -1) -> gz_skip h=gz_skip g -> gz_pos h=gz_pos g ->
    DState.d_alloc_n d'=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) -> DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d -> DState.d_alloc_n d'=ZHooksS.gs_tick gh ->
    post child child_sp tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a)
      lo m st' d' mf lib' fc' bound R' -> GzCallA.gz_lkeepA d d' lib lib' ->
    GzReadSAW2.blk_mkeepA g h (table d lib) (table d' lib') -> GzReadSAW2.rd_f2sA h d' -> handle mf d' lib' p h ->
    Q ((code,h),d') st' R' (MS (mkR link child_sp gp tp t0' t1' t2' s0 s1 (wz code) a1' a2' a3' a4' a5' a6' a7'
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') fr' link fc' None mf (seg_rom image))) ->
  impl R (lift (gzgets_siteP_kit.fetch_m fuel g) d) st Q
    (MS (mkR link child_sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom image)).
Proof.
  intros child_sp native fits time parent valid stack locale hand pointer mode empty fresh low space state enough next.
  pose proof (proj1 parent) as (_ & _ & _ & _ & cap & sys & _).
  destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  assert (entered:pre child ticks L R m st d lb lib fk link child_sp tp fc lo bound).
  { eapply (GzDpostSeqA.gz_call_pre_pushA image AddrAS.img_lo AddrAS.img_hi heap GzCallInstSA.gzc_sched_repA
      GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA
      GzCallInstSA.gzc_glob_shzA atraces_okA (fun l=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok l resv) (GzCallInstSA.gzc_pre_frameA AI _ _) GzCallInstSA.gzc_sys_pre_lawA GzCallInstSA.gzc_sys_pushA GzCallInstSA.gzc_errno_pushA
      D T child ticks L R m m st d lb lib fk ra link sp tp fc (bv_unsigned sp-frame_size) lo bound).
    - exact parent.
    - lia.
    - lia.
    - unfold frame_size;lia.
    - lia.
    - replace (bv_unsigned sp-(bv_unsigned sp-frame_size)) with frame_size by ring;reflexivity.
    - exact time.
    - exact aligned_link.
    - split;[apply wmono_refl|reflexivity].
    - exact valid.
    - exact stack. }
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
  pose proof (GzipGetcInvokeA.msgok m d lib p g hand) as msg.
  assert (owned:GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib)).
  { destruct (proj2 hand) as (ids & members & unique). split;[exact ids|]. split;[|exact unique].
    intros b hit. destruct (members b hit) as (k & mapped & listed). exists k;split;[exact mapped|apply in_or_app;now right]. }
  destruct (gzgets_siteP_model.gm_fetch_runPdR g fuel (conj (conj rh empty) msg) (conj wb (conj wq ui))
    (ZHooksS.gs0 d) (proj1 (proj2 state))) as ([code h] & gh & es & run & log & sched & cfg & events & tick & cost & req & peak & wf & relation & code_ok).
  rewrite app_nil_r in log. destruct (gzgets_siteP_inv.FetchKeep.fetch_m_keep fuel g _ _ _ run) as [pos skip].
  pose proof (proj2 entered) as (_ & _ & _ & _ & _ & _ & _ & nonnegative & capacity & _ & [oldids unique_ids] & _).
  assert (budget:DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)<2^31).
  { pose proof (GzReadSkipW.psiL_range g);pose proof (GzReadSkipW.psiL_range h).
    change (DState.d_alloc_n d+9<2^31) in capacity.
    unfold GzReadRunL.gz_fetch_nL,GzReadRun.gz_chg in cost;cbn [snd] in cost.
    destruct (GzReadRun.gz_exitR (code,h));[lia|].
    match type of cost with context [if ?b then _ else _]=>destruct b;lia end. }
  pose proof (GzLiftSeqP.gzl_fresh (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0
    (gzgets_siteP_kit.fetch_m fuel g) d _ gh (gz_blks g) run ltac:(now rewrite log,rev_involutive) nonnegative
    ltac:(now rewrite log,rev_involutive) unique_ids) as new_blocks.
  pose proof (GzLiftDropP.gzl_dropped (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0
    (gzgets_siteP_kit.fetch_m fuel g) d _ gh (gz_blks g) run ltac:(now rewrite log,rev_involutive) nonnegative
    ltac:(now rewrite log,rev_involutive) unique_ids (proj1 (Forall_forall _ _) oldids)) as survivors.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipGetcReadTraceA.observe R (lift (gzgets_siteP_kit.fetch_m fuel g)) d st _ _ (fun _ dx=>kept_blocks d dx g) survivors).
    eapply (GzipGetcReadTraceA.observe R (lift (gzgets_siteP_kit.fetch_m fuel g)) d st _ _ (fun _ dx=>fresh_blocks d dx) new_blocks).
    eapply (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (gzgets_siteP_kit.fetch_m fuel g) d _ gh st _ _ run).
    apply (native p g a1 a2 fuel enough L R d st lb lib fk m link child_sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo bound).
    + split;[apply wa_unsigned;lia|auto].
    + exact entered.
    + exact (proj1 (proj1 hand)).
    + exact owned.
    + try (split;[exact (proj1 pointer)|]). exact (conj (conj rh empty) (conj wq (conj ui (conj msg (conj wb (conj copy (conj low (conj space fresh)))))))).
    + exact state.
    + first [exact locale | split;[rewrite (proj1 (proj2 parent));exact GzCallInstSA.gzc_errno_alignA|exact locale]].
    + contradiction.
    + contradiction.
  - intros [v dx] sx Rx ms [[(native_exit & value & schedule & config & alloc) fresh_result] kept_result]. cbn [fst snd] in value,schedule,config,alloc;subst v.
    destruct native_exit as (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & fr' & fc' & mf & lib' &
      -> & after & kept & (ids & listed & unique) & state' & represented & mapped & msg' & wb').
    assert (ret_pc link=link) as returned.
    { rewrite <-(Z_to_bv_bv_unsigned link). apply ret_pc_even;[apply bv_unsigned_in_range|exact aligned_link]. }
    rewrite returned.
    assert (linear:DState.d_alloc_n dx=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite alloc,tick. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq;cbn [ZHooksS.gs0 ZHooksS.gs_tick];lia. }
    eapply next;try eassumption.
    apply (GzipGetcReadTraceA.returned_handle dx lib' mf p [] h represented);[|exact wb'].
    split;[exact ids|]. split;[|exact unique]. intros b hit. destruct (listed b hit) as (k & known & _).
    exists k;split;[exact known|eapply LibBlkMapA.bmapA_In;exact known].
Qed.

Definition call := call_from resume eq_refl.

Definition destination a := AddrAS.d_sc_io<=a<AddrAS.d_sc_io+32769.
Definition read_buffer m (contents:list Z*list byte) :=
  let '(prior,old):=contents in Z.of_nat (length prior)<=32768 /\
  GzReadSA.buf_bytesA AddrAS.d_sc_io prior m /\
  rw_cells image m AddrAS.d_sc_io [CB 32769 old].

Lemma read_buffer_local : LazyCallRegion.local_to image destination read_buffer.
Proof.
  intros m mx [prior old] equal (size & prefix & array).
  assert (keep:forall a cs, AddrAS.d_sc_io<=a -> a+Z.of_nat (cells_size cs)<=AddrAS.d_sc_io+32769 ->
    rw_cells image m a cs -> rw_cells image mx a cs).
  { intros a cs lower upper data. eapply GzStateKeepA.rw_cells_agree_wkA;[exact data| |];intros x hit;
    assert (where_:destination x) by (unfold destination;lia);
    first [exact (proj2 (equal x where_))|exact (proj1 (equal x where_))]. }
  split;[exact size|]. split.
  - eapply keep;[lia|cbn [cells_size csize];rewrite Nat.add_0_r;lia|exact prefix].
  - eapply keep;[lia|change (AddrAS.d_sc_io+32769<=AddrAS.d_sc_io+32769);lia|exact array].
Qed.

Lemma preserve_buffer (start : machine_state) prior old (returned:machine_state->Prop) :
  (forall last, returned last -> LazyCallRegion.agrees image destination (ms_mem start) (ms_mem last)) ->
  read_buffer (ms_mem start) (prior,old) ->
  forall last, returned last -> read_buffer (ms_mem last) (prior,old).
Proof.
  intros unchanged entry last ran.
  exact (LazyCallRegion.spatial_frame image destination read_buffer returned start (prior,old)
    read_buffer_local unchanged last ran entry).
Qed.

Lemma frame D T child L R Rx m st d lb lib fk ra sp tp fc lo bound p g sx dx mx libx fcx n saved :
  let top:=bv_unsigned sp in let q:=top-frame_size in
  0<child<=D-frame_size -> child mod 8=0 -> Z.of_nat (cells_size saved)=frame_size -> 0<=n<=32768 ->
  pre D T L R m st d lb lib fk ra sp tp fc lo bound -> GzipRuntimePinA.pin image loc m tp ->
  rw_cells image m q saved -> handle m d lib p g ->
  post child (wz q) tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a)
    lo m sx dx mx libx fcx bound Rx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n d<=DState.d_alloc_n dx ->
  rw_cells image mx q saved /\ post D sp tp L R lb lib fk (GzStateBlkA.gzfpA (table d lib) p g) lo m sx dx mx libx fcx bound Rx /\
  (forall last, post D sp tp L R lb lib fk (GzStateBlkA.gzfpA (table d lib) p g) lo m sx dx (ms_mem last) libx fcx bound Rx ->
    LazyCallRegion.agrees image destination m (ms_mem last)) /\
  (forall t,DState.d_alloc_n dx+t<2^31 -> pre D t L Rx mx sx dx lb libx fk ra sp tp fcx lo bound /\ GzipRuntimePinA.pin image loc mx tp).
Proof.
  intros top q fits align size width parent pinned old hand result schedule config ticks'.
  set (X:=GzStateBlkA.gzfpA (table d lib) p g) in *.
  assert (inner:post child (wz q) tp L R lb lib fk X lo m sx dx mx libx fcx bound Rx).
  { eapply GzDpostMonoA.gz_call_post_monoA;[apply GzCallInstSA.gzc_apres_monoA|exact result|intros a [hit|never];tauto]. }
  pose proof parent as [(hp & _ & _ & _ & cap & sys & _ & _ & floor & _) (thread & _ & even & _ & limit & _)].
  destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & depth). change (ATOP+4096<=lo) in floor.
  pose proof GzRdOpsNrPfA.atop_geoA as (above & _). fold top in cap,depth.
  assert (occupied:forall x,X x -> exists k, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk) /\
    LibBlkMapA.ab3_addr k<=x<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k).
  { intros x hit. destruct (WriterHandleA.hnd_fp_blkA gd gi _ p g lib m x (proj1 (proj1 hand)) (proj2 hand) hit)
      as (k & listed & band). exists k;split;[apply in_or_app;left;apply in_map,in_or_app;now right|exact band]. }
  destruct (GzipOpenReturnA.caller_with_effect resv child X frame_size D T L R Rx m m mx st sx d dx lb lib libx fk ra sp tp fc fcx lo bound saved
    ltac:(unfold frame_size;lia) eq_refl (proj1 fits) align ltac:(lia) size parent (munch_refl _ _) (wmono_refl _ _) old)
    as (kept & outer).
  { intros a band hit. destruct (occupied _ hit) as (k & mapped & used).
    destruct (GzCallInstSA.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp mapped) as (_ & _ & boundk).
    change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in boundk. fold q top in band. unfold q in band;lia. }
  { intros a band hit. destruct (occupied _ hit) as (k & mapped & used).
    eapply (GzCallInstSA.gzc_aheap_off_shadowA AI _ _ _ _ _ k a hp mapped);[fold top in band;unfold LayoutA.HIGHMEM_LO in above;lia|exact used]. }
  { exact inner. }
  split;[exact kept|]. split;[exact outer|]. split.
  - intros last after x band. eapply GzipReadRetryInputA.scratch_kept; [exact hp|exact hand|exact thread|exact after|now left].
  - intros t budget. subst tp. eapply (GzipReadRetryReportA.next_budget resv D T t L R Rx m mx st sx d dx lb lib libx fk ra sp fc fcx lo bound p g n ra);
      first [eassumption|lia|idtac].
    eapply GzDpostMonoA.gz_call_post_monoA;[apply GzCallInstSA.gzc_apres_monoA|exact outer|now left].
Qed.

Lemma round R m d lib p g fuel n passes left acc st ms Q :
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_have g=0 -> GzReadSAW2.rd_f2sA g d ->
  impl R (lift (gzgets_siteP_kit.fetch_m fuel g) d) st
    (fun '(a,dx) sx Rx mx=>impl Rx (lift (gzgets_siteP_model.gm_kround fuel n passes left acc g a) dx) sx Q mx) ms ->
  impl R (lift (gzgets_siteP_loop.LM fuel n (S passes) left acc g) d) st Q ms.
Proof.
  intros hand mode empty state child. pose proof (proj1 (proj2 state)) as wf.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
  pose proof (gzgets_siteP_model.gm_fetch_runPdR g fuel (conj (conj rh empty) (GzipGetcInvokeA.msgok m d lib p g hand))
    (conj wb (conj wq ui))) as fetch.
  destruct (fetch (ZHooksS.gs0 d) wf) as (a & gh & es & run & _).
  set (k:=gzgets_siteP_model.gm_kround fuel n passes left acc g) in *.
  set (seq:=fun hk=>ZIface.sbind (gzgets_siteP_kit.fetch_m fuel g hk) (fun a=>k a hk)).
  assert (same:lift (gzgets_siteP_loop.LM fuel n (S passes) left acc g) d=lift seq d).
  { rewrite !ZliftSKitP.zliftS_gs0. unfold seq.
    rewrite (gzgets_siteP_loop.LM_fetch fuel n passes left acc g _ a gh empty run). reflexivity. }
  rewrite same;unfold seq.
  eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
    (gzgets_siteP_kit.fetch_m fuel g) k d 7 5 8 8 (gz_blks g) (gzgets_siteP_model.gm_PDR g)
    (fun a=>gz_blks (snd a)) (fun _ _ _=>True));[exact wf| | | |exact child|easy].
  - eapply GzRunFacts.gz_runL_of_runLd with (n:=GzReadRunL.gz_fetch_nL g).
    + intros [code h]. unfold GzReadRunL.gz_fetch_nL,GzReadRun.gz_chg;cbn [snd].
      pose proof (GzReadSkipW.psiL_range g);pose proof (GzReadSkipW.psiL_range h).
      destruct (GzReadRun.gz_exitR (code,h));[lia|]. match goal with |-context [if ?b then _ else _]=>destruct b;lia end.
    + eapply GzRunFacts.gz_runLd_weaken;[ | | |exact fetch];[intros;apply Z.le_refl|apply Z.le_refl|intros a0 kept [facts _];exact facts].
  - intros a0 kept facts. exact (gzgets_siteP_model.gm_krun fuel n passes left acc g a0 kept facts).
  - apply gzgets_siteP_model.gm_klfr.
Qed.
End Caller.
