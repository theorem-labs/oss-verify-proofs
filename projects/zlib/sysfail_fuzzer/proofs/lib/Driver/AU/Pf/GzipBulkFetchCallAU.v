(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipFetchLayoutAU.
 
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzReadSAUW2C GzRepsCAU GzWriteSAU ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU GzipGetcReadTraceAU GzipOpenReturnAU GzipReadRetryInputAU GzipReadRetryReportAU
  GzipRuntimePinAU WriterHandleAU GzRdOpsNrPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateKeepAU ShadowA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module W := GzReadSAUW2.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation ticks := GzReadPW2.GZFETCH_TICKS_W.
Definition fresh_blocks {ptr target obj:Type} (d dx:DState.dstate ptr target obj) := forall x e,
  ZHooksD.blk_lookup x (DState.d_blocks dx)=Some e ->
  ZHooksD.blk_lookup x (DState.d_blocks d)=Some e \/ DState.d_alloc_n d<=Z.of_N x.
Definition kept_blocks {ptr target obj:Type} (d dx:DState.dstate ptr target obj) g := forall x e,
  ZHooksD.blk_lookup x (DState.d_blocks d)=Some e ->
  ZHooksD.blk_lookup x (DState.d_blocks dx)=Some e \/ In x (gz_blks g).
Definition resume := wz (AddrAUS.f_gz_read+352).
Definition frame_size : Z := 240.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem call_from link (aligned_link:bv_unsigned link mod 2=0) D T child L R m st d lb lib fk ra sp gp tp fc lo bound p g fuel t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q :
  let child_sp:=wz (bv_unsigned sp-frame_size) in
  GzipFetchIndexedAU.specification resv child -> GzipFetchLayoutAU.required L fk -> 0<child<=D-frame_size -> ticks<=T -> pre D T L R m st d lb lib fk ra sp tp fc lo bound ->
  mem_inv image m -> stk image m lo (bv_unsigned sp-frame_size) -> pin m tp -> handle m d lib p g ->
  0<p<2^64 -> gz_mode g=GZ_READ -> gz_have g=0 -> (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) ->
  GzBoundS.gz_lowU g -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g d ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat ->
  (forall code h gh es d' st' R' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc' mf lib',
    gzgets_siteP_kit.fetch_m fuel g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((code,h),gh) ->
    ZHooksS.gs_log gh=rev es -> gzgets_siteP_model.gm_PDR g (code,h) (GzRunS.gz_kept (gz_blks g) es) ->
    GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es -> Z.of_nat (GzRunS.gz_ntick es)<=GzReadRunL.gz_fetch_nL g (code,h) ->
    ZHooksS.gs_tick gh=GzRunFacts.gz_tick_end (DState.d_alloc_n d) es -> fresh_blocks d d' -> kept_blocks d d' g ->
    (code=0 \/ code= -1) -> gz_skip h=gz_skip g -> gz_pos h=gz_pos g ->
    DState.d_alloc_n d'=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) -> DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d -> DState.d_alloc_n d'=ZHooksS.gs_tick gh ->
    post child child_sp tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a)
      lo m st' d' mf lib' fc' bound R' -> GzCallAU.gz_lkeepA d d' lib lib' ->
    W.blk_mkeepA g h (table d lib) (table d' lib') -> W.rd_f2sA h d' -> handle mf d' lib' p h ->
    Q ((code,h),d') st' R' (MS (mkR link child_sp gp tp t0' t1' t2' s0 s1 (wz code) a1' a2' a3' a4' a5' a6' a7'
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') fr' link fc' None mf (seg_rom image))) ->
  impl R (lift (gzgets_siteP_kit.fetch_m fuel g) d) st Q
    (MS (mkR link child_sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom image)).
Proof.
  intros child_sp native layout fits time parent valid stack locale hand pointer mode empty fresh low space state enough next.
  pose proof (proj1 parent) as (_ & _ & _ & _ & cap & sys & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  assert (entered:pre child ticks L R m st d lb lib fk link child_sp tp fc lo bound).
  { eapply (GzDpostSeqAU.gz_call_pre_pushA image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA
      C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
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
  pose proof (GzipGetcInvokeAU.msgok m d lib p g hand) as msg.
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
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipGetcReadTraceAU.observe R (lift (gzgets_siteP_kit.fetch_m fuel g)) d st _ _ (fun _ dx=>kept_blocks d dx g) survivors).
    eapply (GzipGetcReadTraceAU.observe R (lift (gzgets_siteP_kit.fetch_m fuel g)) d st _ _ (fun _ dx=>fresh_blocks d dx) new_blocks).
    eapply (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (gzgets_siteP_kit.fetch_m fuel g) d _ gh st _ _ run).
    apply (native p g a1 a2 fuel enough L R d st lb lib fk m layout link child_sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo bound).
    + split;[apply wa_unsigned;lia|auto].
    + exact entered.
    + exact (proj1 (proj1 hand)).
    + exact owned.
    + try (split;[exact (proj1 pointer)|]). exact (conj (conj rh empty) (conj wq (conj ui (conj msg (conj wb (conj copy (conj low (conj space fresh)))))))).
    + exact state.
    + first [exact locale | split;[rewrite (proj1 (proj2 parent));exact C.gzc_errno_alignA|exact locale]].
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
    apply (GzipGetcReadTraceAU.returned_handle dx lib' mf p [] h represented);[|exact wb'].
    split;[exact ids|]. split;[|exact unique]. intros b hit. destruct (listed b hit) as (k & known & _).
    exists k;split;[exact known|eapply LibBlkMapA.bmapA_In;exact known].
Qed.

Definition call := call_from resume eq_refl.
Definition destination := GzipGetsNativeFetchAU.destination.
Lemma frame D T child L R Rx m st d lb lib fk ra sp tp fc lo bound p g sx dx mx libx fcx n saved :
  let top:=bv_unsigned sp in let q:=top-frame_size in
  0<child<=D-frame_size -> child mod 8=0 -> Z.of_nat (cells_size saved)=frame_size -> 0<=n<=32768 ->
  pre D T L R m st d lb lib fk ra sp tp fc lo bound -> GzipRuntimePinAU.pin image loc m tp ->
  rw_cells image m q saved -> handle m d lib p g ->
  post child (wz q) tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a)
    lo m sx dx mx libx fcx bound Rx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n d<=DState.d_alloc_n dx ->
  rw_cells image mx q saved /\ post D sp tp L R lb lib fk (GzStateBlkA.gzfpA (table d lib) p g) lo m sx dx mx libx fcx bound Rx /\
  (forall last, post D sp tp L R lb lib fk (GzStateBlkA.gzfpA (table d lib) p g) lo m sx dx (ms_mem last) libx fcx bound Rx ->
    LazyCallRegion.agrees image destination m (ms_mem last)) /\
  (forall t,DState.d_alloc_n dx+t<2^31 -> pre D t L Rx mx sx dx lb libx fk ra sp tp fcx lo bound /\ GzipRuntimePinAU.pin image loc mx tp).
Proof.
  intros top q fits align size width parent pinned old hand result schedule config ticks'.
  set (X:=GzStateBlkA.gzfpA (table d lib) p g) in *.
  assert (inner:post child (wz q) tp L R lb lib fk X lo m sx dx mx libx fcx bound Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact result|intros a [hit|never];tauto]. }
  pose proof parent as [(hp & _ & _ & _ & cap & sys & _ & _ & floor & _) (thread & _ & even & _ & limit & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & depth). change (ATOP+4096<=lo) in floor.
  pose proof GzRdOpsNrPfAU.atop_geoA as (above & _). fold top in cap,depth.
  assert (occupied:forall x,X x -> exists k, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk) /\
    LibBlkMapA.ab3_addr k<=x<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k).
  { intros x hit. destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p g lib m x (proj1 (proj1 hand)) (proj2 hand) hit)
      as (k & listed & band). exists k;split;[apply in_or_app;left;apply in_map,in_or_app;now right|exact band]. }
  destruct (GzipOpenReturnAU.caller_with_effect resv child X frame_size D T L R Rx m m mx st sx d dx lb lib libx fk ra sp tp fc fcx lo bound saved
    ltac:(unfold frame_size;lia) eq_refl (proj1 fits) align ltac:(lia) size parent (munch_refl _ _) (wmono_refl _ _) old)
    as (kept & outer).
  { intros a band hit. destruct (occupied _ hit) as (k & mapped & used).
    destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp mapped) as (_ & _ & boundk).
    change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in boundk. fold q top in band. unfold q in band;lia. }
  { intros a band hit. destruct (occupied _ hit) as (k & mapped & used).
    eapply (C.gzc_aheap_off_shadowA AI _ _ _ _ _ k a hp mapped);[fold top in band;unfold LayoutA.HIGHMEM_LO in above;lia|exact used]. }
  { exact inner. }
  split;[exact kept|]. split;[exact outer|]. split.
  - intros last after x band. eapply GzipReadRetryInputAU.scratch_kept; [exact hp|exact hand|exact thread|exact after|now left].
  - intros t budget. subst tp. eapply (GzipReadRetryReportAU.next_budget resv D T t L R Rx m mx st sx d dx lb lib libx fk ra sp fc fcx lo bound p g n ra);
      first [eassumption|lia|idtac].
    eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact outer|now left].
Qed.
End Caller.
