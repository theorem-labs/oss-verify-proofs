(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipLookAvailInvokeAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.

Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcLookModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookPublicAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenReturnAU WriterHandleAU GzipGetcInvokeAU GzipGetcReadTraceAU GzRdOpsNrPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA ZliftTblA ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzUngetcRunS GzReadRunPd GzRdOpsM GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU.
Module Fetch := GzipGetsNativeFetchAU.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation rd:=(W.rdo_contractBKDHA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
  C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv) (C.gzc_aclientA AI)
  resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Definition statement D := forall p g a1 a2,
  gz_how g=LOOK -> gz_have g=0 ->
  rd D GzReadP.GZLOOK_TICKS_S AddrAUS.f_gz_look (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) fst p g
    (fun a0 b c _=>bv_unsigned a0=p /\ b=a1 /\ c=a2)
    (fun h=>GzReadM.gz_rhinv h /\ GzReadRun.gz_wq h /\ GzReadRun.gz_ui h /\ GzReadRun.gz_msgok h /\ GzReadRun.gz_rdWB h /\ gz_how h<>COPY)
    (fun d=>W.rd_f2sA g d /\ GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP) (fun m _ tp=>pin m tp) GzReadP.no_buf snd
    (fun r dx=>W.rd_f2sA (snd r) dx)
    (fun r _ table0 mx table1=>W.rd_hpostW2A gd gi snd p r mx table1 /\ W.blk_mkeepA g (snd r) table0 table1 /\
       GzReadRun.gz_msgok (snd r) /\ GzReadRun.gz_rdWB (snd r)).

Local Ltac restore_look_result :=
  intros [[v h] dx] sx Rx last (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & fx & fcx & mx & libx &
    physical & post & keep & owns & files & represented & maps & returned_msg & returned_bound & _);
  exists u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fx,fcx,mx,libx;
  exact (conj physical (conj post (conj keep (conj owns (conj files (conj represented (conj maps (conj returned_msg returned_bound)))))))).

Lemma run D : frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=D ->
  statement D.
Proof.
  intros deep p g a1 a2 how have L R d st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 b c a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo bound args ready rep owned inv [file sum] pinned away client.
  pose proof inv as (rh & wq & ui & msg & bounded & _).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (GzipLookPublicAU.call resv (fun (_:word->option byte) (_:unit)=>True)
      ltac:(unfold LazyCallRegion.local_to;intros;exact I) tt D p g a1 a2 deep);
      first [exact (conj (conj rh have) (conj wq (conj ui (conj msg (conj bounded (conj how sum))))))|eassumption|split;[eassumption|exact I]]. }
  restore_look_result.
Qed.
Local Notation hp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).

Lemma frame size D child T L R Rx m sx0 d lb lib fk ra sp tp fc lo B p g sx dx mm libx fcx cells :
  0<size -> size mod 16=0 -> 0<child<=D-size -> child mod 8=0 -> Z.of_nat (cells_size cells)=size ->
  pre D T L R m sx0 d lb lib fk ra sp tp fc lo B -> handle m d lib p g -> rw_cells image m (bv_unsigned sp-size) cells ->
  post child (wz(bv_unsigned sp-size)) tp L R lb lib fk (window d lib p g) lo m sx dx mm libx fcx B Rx ->
  rw_cells image mm (bv_unsigned sp-size) cells /\ post D sp tp L R lb lib fk (hp d lib p g) lo m sx dx mm libx fcx B Rx.
Proof.
  intros positive aligned fits depth width parent hand saved result.
  set (X:=hp d lib p g) in *.
  assert (inner:post child (wz(bv_unsigned sp-size)) tp L R lb lib fk X lo m sx dx mm libx fcx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact result|intros a [hit|never];tauto]. }
  pose proof parent as [(heap0 & _ & _ & _ & cap & sys & _ & _ & floor & _) (_ & _ & _ & _ & limit & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & bottom). change (ATOP+4096<=lo) in floor.
  pose proof GzRdOpsNrPfAU.atop_geoA as (above & _).
  assert (in_block:forall x,X x -> exists k,In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk) /\
    LibBlkMapA.ab3_addr k<=x<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k).
  { intros x hit. destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p g lib m x (proj1 (proj1 hand)) (proj2 hand) hit)
      as (k & member & in_k). exists k;split;[apply in_or_app;left;apply in_map,in_or_app;now right|exact in_k]. }
  eapply (GzipOpenReturnAU.caller_with_effect resv child X size D T L R Rx m m mm sx0 sx d dx lb lib libx fk ra sp tp fc fcx lo B cells
      positive aligned (proj1 fits) depth ltac:(lia) width parent (Frame.munch_refl _ _) (Frame.wmono_refl _ _) saved).
  - intros a band hit. destruct (in_block a hit) as (k & mapped & used).
    pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap0 mapped) as (_ & _ & cap_k).
    change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in cap_k;lia.
  - intros a band hit. destruct (in_block (shadow_of a) hit) as (k & mapped & used).
    eapply (C.gzc_aheap_off_shadowA AI _ _ _ _ _ k a heap0 mapped);[unfold LayoutA.HIGHMEM_LO in *;lia|exact used].
  - exact inner.
Qed.

Theorem call_from size D child T L R m st d lb lib fk ra link sp gp tp fc lo B p g
    t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr cells Q :
  let q:=wz (bv_unsigned sp-size) in
  0<size -> size mod 16=0 -> 0<child<=D-size -> child mod 8=0 ->
  frame_size+208+GzStackDepthsSA.GZERROR_STACK_SA<=child -> GzReadP.GZLOOK_TICKS_S<=T ->
  bv_unsigned link mod 2=0 -> pre D T L R m st d lb lib fk ra sp tp fc lo B -> mem_inv image m -> stk image m lo (bv_unsigned sp-size) ->
  pin m tp -> handle m d lib p g -> 0<p<2^64 -> gz_mode g=GZ_READ -> gz_how g=LOOK -> gz_have g=0 -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g d ->
  Z.of_nat (cells_size cells)=size -> rw_cells image m (bv_unsigned sp-size) cells ->
  (forall code h dx sx Rx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 frx fcx mm libx,
    rw_cells image mm (bv_unsigned sp-size) cells /\
    post D sp tp L R lb lib fk (hp d lib p g) lo m sx dx mm libx fcx B Rx /\
    GzCallAU.gz_lkeepA d dx lib libx /\ W.blk_mkeepA g h (table d lib) (table dx libx) /\ W.rd_f2sA h dx /\ handle mm dx libx p h ->
    Q ((code,h),dx) sx Rx
      (MS (mkR link q gp tp u0 u1 u2 s0 s1 (wz code) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
        frx (ret_pc link) fcx None mm (seg_rom image))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (lift (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) d) st Q
    (MS (mkR link q gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_look) fc None m (seg_rom image)).
Proof.
  intros q positive aligned fits even_depth depth ticks even parent valid lower pinned hand pointer mode how have sum files width saved next.
  pose proof (proj1 parent) as (_ & _ & _ & _ & cap & sys & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  assert (entered:pre child GzReadP.GZLOOK_TICKS_S L R m st d lb lib fk link q tp fc lo B).
  { eapply (GzDpostSeqAU.gz_call_pre_pushA image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA
      C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
      D T child GzReadP.GZLOOK_TICKS_S L R m m st d lb lib fk ra link sp tp fc (bv_unsigned sp-size) lo B).
    all: first [exact parent|exact even|exact ticks|exact valid|exact lower|solve [split;[apply Frame.wmono_refl|reflexivity]]
      |solve [replace (bv_unsigned sp-(bv_unsigned sp-size)) with size by ring;exact aligned]|lia]. }
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
  pose proof (GzipGetcInvokeAU.msgok m d lib p g hand) as msg.
  assert (not_copy:gz_how g<>COPY) by (rewrite how;discriminate).
  assert (owned:GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib)).
  { destruct (proj2 hand) as (ids & members & unique). split;[exact ids|]. split;[|exact unique].
    intros b hit. destruct (members b hit) as (k & mapped & member). exists k;split;[exact mapped|apply in_or_app;now right]. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (run child depth p g a1 a2 how have);try solve [eassumption|contradiction|now split|exact (proj1 (proj1 hand))].
    split;[apply unsigned_lit;lia|auto]. }
  intros [[code h] dx] sx Rx last (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & frx & fcx & mm & libx &
    -> & result & lkeep & (ids & members & unique) & post_file & represented & maps & msgx & wbx).
  destruct (frame size D child T L R Rx m st d lb lib fk ra sp tp fc lo B p g sx dx mm libx fcx cells
    positive aligned fits even_depth width parent hand saved result) as [restored outer].
  apply next with (libx:=libx). refine (conj restored (conj outer (conj lkeep (conj maps (conj post_file _))))).
  apply (GzipGetcReadTraceAU.returned_handle dx libx mm p [] h);[exact represented| |exact wbx].
  split;[exact ids|]. split;[|exact unique]. intros b hit. destruct (members b hit) as (k & mapped & _).
  exists k;split;[exact mapped|now apply LibBlkMapA.bmapA_In in mapped].
Qed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Definition observed (d: DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) g (r:Z*gzst) (dx: DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) := exists gh es,
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 d)=Prog.MRet (r,gh) /\
  ZHooksS.gs_log gh=rev es /\ GzReadRun.rrelW g r (GzRunS.gz_kept (gz_blks g) es) /\
  GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es /\
  ZHooksS.gs_tick gh=GzRunFacts.gz_tick_end (DState.d_alloc_n d) es /\ Z.of_nat (GzRunS.gz_ntick es)<=4 /\
  DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\ DState.d_alloc_n dx=ZHooksS.gs_tick gh /\ Fetch.fresh_blocks d dx /\ Fetch.kept_blocks d dx g.

Lemma sequence R d st g ch sf fuel ms P Q :
  gz_mode g=GZ_READ -> gz_how g=LOOK -> gz_have g=0 -> GzReadSkipW.INVW g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+4<2^31 ->
  List.Forall (fun k=>Z.of_N (fst k)<DState.d_alloc_n d) (DState.d_blocks d) -> List.NoDup (map fst (DState.d_blocks d)) ->
  impl R (lift (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) d) st P ms ->
  (forall r dx sx Rx last, P (r,dx) sx Rx last -> observed d g r dx -> impl Rx (lift (GzUngetcRunS.ug_rest sf fuel ch (snd r)) dx) sx Q last) ->
  impl R (lift (fun hk=>GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk sf fuel ch g) d) st Q ms.
Proof.
  intros mode how have [[read msg] invariant] wf nonnegative budget old unique first next.
  pose proof (GzReadRunPd.gz_look_runW g (conj (conj read have) msg) invariant) as runnable.
  destruct (runnable (ZHooksS.gs0 d) wf) as (r & gh & es & ran & log & _ & _ & events & tick & cost & _ & _ & _ & relation).
  rewrite app_nil_r in log.
  set (program:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzReadFuel.rd_look StrError.strerror_m hk g).
  pose proof (GzLiftSeqP.gzl_fresh (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 program d _ gh (gz_blks g) ran
    ltac:(now rewrite log,rev_involutive) nonnegative ltac:(rewrite log,rev_involutive;lia) unique) as fresh.
  pose proof (GzLiftDropP.gzl_dropped (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 program d _ gh (gz_blks g) ran
    ltac:(now rewrite log,rev_involutive) nonnegative ltac:(rewrite log,rev_involutive;lia) unique (proj1 (List.Forall_forall _ _) old)) as kept.

  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (GzReadFuel.rd_look StrError.strerror_m hk g)
    (fun r=>GzUngetcRunS.ug_rest sf fuel ch (snd r) hk)).
  { symmetry;exact (GzipUngetcLookModel.after_look sf fuel ch g _ _ _ _ mode how have ran). }
  eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
    (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) (fun result=>GzUngetcRunS.ug_rest sf fuel ch (snd result)) d 4 4 8 8
    (gz_blks g) (GzReadRun.rrelW g) (fun result=>gz_blks (snd result)) (fun _ _ _=>True) st (fun v sx Rx last=>((P v sx Rx last /\ fst v=r /\ DState.d_sched32 (snd v)=DState.d_sched32 d /\ DState.d_cfg (snd v)=DState.d_cfg d /\ DState.d_alloc_n (snd v)=ZHooksS.gs_tick gh) /\ Fetch.fresh_blocks d (snd v)) /\ Fetch.kept_blocks d (snd v) g) Q ms).
  - exact wf.
  - exact runnable.
  - intros result surviving [[[rh msgx] _] invx]. exact (GzUngetcRunS.ug_rest_runL sf fuel ch _ (conj (conj rh msgx) invx)).
  - intros result;apply GzUngetcRunS.ug_rest_lfr.
  - eapply (GzipGetcReadTraceAU.observe R (lift program) d st _ _ (fun _ dx=>Fetch.kept_blocks d dx g) kept).
    eapply (GzipGetcReadTraceAU.observe R (lift program) d st _ _ (fun _ dx=>Fetch.fresh_blocks d dx) fresh).
    eapply (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (fun hk=>GzReadFuel.rd_look StrError.strerror_m hk g) d r gh st P ms ran);exact first.
  - intros rx dx sx Rx last [[(done & same & schedule & config & count) new] survivors]. cbn [fst snd] in same,schedule,config,count.
    subst rx. apply next;[exact done|]. exists gh,es;exact (conj ran (conj log (conj relation (conj events
      (conj tick (conj cost (conj schedule (conj config (conj count (conj new survivors)))))))))).
Qed.
End Caller.
