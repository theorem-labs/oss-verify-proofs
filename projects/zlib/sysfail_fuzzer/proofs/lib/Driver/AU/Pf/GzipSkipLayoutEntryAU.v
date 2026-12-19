(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Local Ltac with_layout statement := GzipLayoutBinder.after_layout statement
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) GzipFetchLayoutAU.required.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipGetsSkipResult GzRdSFuel GzReadM GzReadRun GzReadRunL GzRunFacts GzBoundS GzRunS ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzReadSkipW ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_closePf gzgets_siteP_prefix GzLiftDropP GzLiftSeqP gzgets_siteP_kit gzgets_siteP_inv gzgets_siteP_model gzgets_siteP_loop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzReadSAUW2C GzRepsCAU GzWriteSAU ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU GzipGetcInvokeAU GzipGetcReadTraceAU GzipOpenReturnAU GzipReadRetryInputAU GzipReadRetryReportAU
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
Local Notation ticks := GzReadSAUW2C.GZSKIP_TICKS_WAU.
Local Notation fresh_blocks := GzipGetsNativeFetchAU.fresh_blocks.
Local Notation kept_blocks := GzipGetsNativeFetchAU.kept_blocks.

Local Notation program := gzgets_siteP_prefix.skl.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition canonical := @GzReadSAUW2C.gz_skip_stmtSAUW2K rc heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_aclientA AI) loc resv gd gi.

Definition specification depth : Prop :=
  ltac:(let old:=eval unfold canonical,GzReadSAUW2C.gz_skip_stmtSAUW2K in (canonical depth) in
    lazymatch old with context C [GzCallAU.gz_locale_pinA image loc] =>
      let new:=context C [pin] in exact new end).

Definition indexed depth : Prop := ltac:(with_layout (specification depth)).

Theorem call_from frame_size (frame_nonnegative:0<=frame_size) (frame_aligned:frame_size mod 16=0) link (aligned_link:bv_unsigned link mod 2=0) D T child L R m st d lb lib fk ra sp gp tp fc lo bound p g fuel sf t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q :
  let child_sp:=wz (bv_unsigned sp-frame_size) in
  indexed child -> GzipFetchLayoutAU.required L fk -> 0<child<=D-frame_size -> ticks<=T -> pre D T L R m st d lb lib fk ra sp tp fc lo bound ->
  mem_inv image m -> stk image m lo (bv_unsigned sp-frame_size) -> pin m tp -> handle m d lib p g ->
  0<p<2^64 -> gz_mode g=GZ_READ -> 0<gz_skip g -> GzipGetcInvokeAU.conditions g ->
  GzBoundS.gz_lowU g -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g d ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=sf)%nat ->
  (forall code h gh es d' st' R' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fr' fc' mf lib',
    program fuel sf g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((code,h),gh) ->
    ZHooksS.gs_log gh=rev es -> GzReadRun.rrelI GzReadSkipW.INVW g (code,h) (GzRunS.gz_kept (gz_blks g) es) ->
    GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es -> Z.of_nat (GzRunS.gz_ntick es)<=GzReadLoopDS.nsk GzReadRunL.gz_psiL g (code,h) ->
    ZHooksS.gs_tick gh=GzRunFacts.gz_tick_end (DState.d_alloc_n d) es -> fresh_blocks d d' -> kept_blocks d d' g ->
    (code= -1 \/ (code=0 /\ gz_skip h=0)) ->
    DState.d_alloc_n d'=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) -> DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d -> DState.d_alloc_n d'=ZHooksS.gs_tick gh ->
    post child child_sp tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a)
      lo m st' d' mf lib' fc' bound R' -> GzCallAU.gz_lkeepA d d' lib lib' ->
    W.blk_mkeepA g h (table d lib) (table d' lib') -> W.rd_f2sA h d' -> handle mf d' lib' p h ->
    Q ((code,h),d') st' R' (MS (mkR link child_sp gp tp t0' t1' t2' s0 s1 (wz code) a1' a2' a3' a4' a5' a6' a7'
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') fr' link fc' None mf (seg_rom image))) ->
  impl R (lift (program fuel sf g) d) st Q
    (MS (mkR link child_sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_skip) fc None m (seg_rom image)).
Proof.
  intros child_sp native layout fits time parent valid stack locale hand pointer mode pending [eof fresh] low space state enough many next.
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
    - lia.
    - lia.
    - replace (bv_unsigned sp-(bv_unsigned sp-frame_size)) with frame_size by ring;exact frame_aligned.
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
  destruct (gzgets_siteP_closePf.gz_skip_runWd_f g sf fuel (conj rh msg) (conj wb (conj wq ui))
    (ZHooksS.gs0 d) (proj1 (proj2 state))) as ([code h] & gh & es & run & log & sched & cfg & events & tick & cost & req & peak & wf & relation).
  rewrite app_nil_r in log. pose proof (GzipGetsSkipResult.returned fuel sf _ g _ code h _ run) as code_ok.
  pose proof (proj2 entered) as (_ & _ & _ & _ & _ & _ & _ & nonnegative & capacity & _ & [oldids unique_ids] & _).
  assert (budget:DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)<2^31).
  { change (DState.d_alloc_n d+15<2^31) in capacity. pose proof (GzipGetsSkipResult.tick_bound g code h);lia. }
  pose proof (GzLiftSeqP.gzl_fresh (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0
    (program fuel sf g) d _ gh (gz_blks g) run ltac:(now rewrite log,rev_involutive) nonnegative
    ltac:(now rewrite log,rev_involutive) unique_ids) as new_blocks.
  pose proof (GzLiftDropP.gzl_dropped (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0
    (program fuel sf g) d _ gh (gz_blks g) run ltac:(now rewrite log,rev_involutive) nonnegative
    ltac:(now rewrite log,rev_involutive) unique_ids (proj1 (Forall_forall _ _) oldids)) as survivors.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipGetcReadTraceAU.observe R (lift (program fuel sf g)) d st _ _ (fun _ dx=>kept_blocks d dx g) survivors).
    eapply (GzipGetcReadTraceAU.observe R (lift (program fuel sf g)) d st _ _ (fun _ dx=>fresh_blocks d dx) new_blocks).
    eapply (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (program fuel sf g) d _ gh st _ _ run).
    apply (native p g a1 a2 fuel sf enough many L R d st lb lib fk m layout link child_sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo bound).
    + split;[apply wa_unsigned;lia|auto].
    + exact entered.
    + exact (proj1 (proj1 hand)).
    + exact owned.
    + exact (conj (proj1 pointer) (conj rh (conj wq (conj ui (conj msg (conj wb
         (conj pending (conj copy (conj eof (conj low (conj space fresh))))))))))).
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

Definition call := call_from 144 ltac:(lia) eq_refl (wz (AddrAUS.f_gzgets+304)) eq_refl.
End Caller.
