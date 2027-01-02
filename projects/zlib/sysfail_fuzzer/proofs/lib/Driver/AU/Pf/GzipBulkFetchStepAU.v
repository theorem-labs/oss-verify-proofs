(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBulkFetchResume.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM StrError GzErrorS GzReadFuel GzReadRun GzReadRunL GzRunFacts GzBoundS GzRunS ZHooksS GzStateBlkA LibBlkMapA GzipReadTurnProgress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzReadSkipW ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadTurnFetchP GzLiftDropP GzLiftSeqP gzgets_siteP_kit gzgets_siteP_inv gzgets_siteP_model gzgets_siteP_loop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzReadSAUW2C GzRepsCAU GzWriteSAU ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFetchBindAU GzipBulkFetchCallAU GzipFetchIndexedAU GzipGetcInvokeAU GzipGetcReadTraceAU GzipOpenReturnAU GzipReadRetryInputAU GzipReadRetryReportAU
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
Module Call:=GzipBulkFetchCallAU.
Local Notation q sp:=(bv_unsigned sp-Call.frame_size).
Local Notation link:=Call.resume.
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (table d lib) p g).
Section Refill.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation loop f fuel n acc g:=(fun hk=>GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
   (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f n acc g).
Context (D T child:Z) (L:ABase.alayout) (R:ExecF.footprint) (m:word->option byte) (st:ModelA.PStateA)
   (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib:list (AsanCtrl.aptr*Z*Z)) (fk:list ABase.ablock)
   (ra sp gp tp:word) (fc:bv 32) (lo B p:Z) (g:gzst) (f:nat) (saved:list cell).

Definition returned (v:Z*gzst) dx sx Rx mx libx fcx :=
  let h:=snd v in exists gh es,
  gzgets_siteP_kit.fetch_m f g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (v,gh) /\
  gzgets_siteP_model.gm_PDR g v (GzRunS.gz_kept (gz_blks g) es) /\
  GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es /\ ZHooksS.gs_log gh=rev es /\
  Z.of_nat (GzRunS.gz_ntick es)<=GzReadRunL.gz_fetch_nL g v /\
  DState.d_alloc_n dx=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) /\
  DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\
  Call.fresh_blocks d dx /\ Call.kept_blocks d dx g /\ (fst v=0 \/ fst v= -1) /\
  gz_skip h=gz_skip g /\ gz_pos h=gz_pos g /\ W.rd_f2sA h dx /\ handle mx dx libx p h /\
  GzCallAU.gz_lkeepA d dx lib libx /\ W.blk_mkeepA g h (table d lib) (table dx libx) /\
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fcx B Rx /\
  rw_cells image mx (q sp) saved /\
  pre D (T-Z.of_nat (GzRunS.gz_ntick es)) L Rx mx sx dx lb libx fk ra sp tp fcx lo B /\ pin mx tp /\
  LazyCallRegion.agrees image GzipGetsNativeFetchAU.destination m mx /\
  ZHooksS.gs_sys (ZHooksS.gs0 dx)=ZHooksS.gs_sys gh /\ ZHooksS.gs_errno (ZHooksS.gs0 dx)=ZHooksS.gs_errno gh /\
  gh=GzRunFacts.gs_app (ZHooksS.gs0 dx) (ZHooksS.gs_log gh).

Theorem run fuel n acc t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q :
  GzipFetchIndexedAU.specification resv child -> GzipFetchLayoutAU.required L fk ->
  0<child<=D-Call.frame_size -> child mod 8=0 -> ticks<=T ->
  pre D T L R m st d lb lib fk ra sp tp fc lo B -> mem_inv image m -> stk image m lo (q sp) ->
  rw_cells image m (q sp) saved -> Z.of_nat (cells_size saved)=Call.frame_size -> pin m tp -> handle m d lib p g ->
  0<p<2^64 -> gz_mode g=GZ_READ -> gz_have g=0 -> (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) ->
  GzBoundS.gz_lowU g -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g d ->
  (GzReadM.GZ_RD_FUEL<=f)%nat -> 0<n<=32768 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> (gz_how g=LOOK \/ n<2*gz_size g) ->
  (forall v dx sx Rx mx libx fcx,returned v dx sx Rx mx libx fcx ->
   forall u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fx,
   impl Rx (lift (GzReadTurnFetchP.rtf_K f fuel n acc v) dx) sx Q
    (MS (mkR link (wz (q sp)) gp tp u0 u1 u2 s0 s1 (wz (fst v)) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
       fx link fcx None mx (seg_rom image))) ->
  impl R (lift (loop f (S fuel) n acc g) d) st Q
    (MS (mkR link (wz (q sp)) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom image)).
Proof.
  intros native layout fits align time parent valid stack cells width pinned held ptr mode empty initial low upper file enough len live how next.
  eapply (GzipBulkFetchBindAU.run resv R m d lib p g f fuel n acc st);try eassumption.
  set (continuation:=fun (v:Z*gzst) dx sx Rx last=>impl Rx (lift (GzReadTurnFetchP.rtf_K f fuel n acc v) dx) sx Q last).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono
    with (Q:=fun r sx Rx last=>
      (GzipReadTurnProgress.sync f g d (fst r) (snd r) -> continuation (fst r) (snd r) sx Rx last) /\
      GzipReadTurnProgress.sync f g d (fst r) (snd r)).
  2: { intros [v dx] sx Rx last [resume synchronized];exact (resume synchronized). }
  eapply (GzipGetcReadTraceAU.observe R (lift (gzgets_siteP_kit.fetch_m f g)) d st _ _ (GzipReadTurnProgress.sync f g d)).
  { destruct ((proj1 (proj2 (proj1 held))) mode) as (rh & wq & ui & wb & cp).
    eapply GzipReadTurnProgress.trace;[exact (conj (conj rh empty) (GzipGetcInvokeAU.msgok m d lib p g held))|
      exact (conj wb (conj wq ui))|exact (proj1 (proj2 file))]. }
  eapply (Call.call resv D T child L R m st d lb lib fk ra sp gp tp fc lo B p g f);try eassumption.
  intros code h gh es dx sx Rx u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fx fcx mx libx
    ran log relation events cost counter fresh kept code_ok skip pos linear sch cfg alloc after lists maps file1 hand1 synchronized.
  destruct (synchronized gh ran) as [system errno].
  assert (restored:gh=GzRunFacts.gs_app (ZHooksS.gs0 dx) (ZHooksS.gs_log gh)).
  { destruct ((proj1 (proj2 (proj1 held))) mode) as (rh & wq & ui & wb & cp).
    eapply (GzipBulkFetchResume.ghost f d dx g (code,h) gh);first [eassumption|
      exact (conj (conj rh empty) (GzipGetcInvokeAU.msgok m d lib p g held))|
      exact (conj wb (conj wq ui))|exact (proj1 (proj2 file))]. }
  destruct (Call.frame resv D T child L R Rx m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fcx 0 saved
    fits align width ltac:(lia) parent pinned cells held after sch cfg ltac:(lia)) as (kept_slots & whole & unchanged & reenter).
  pose proof parent as [_ (_ & _ & _ & _ & _ & _ & _ & _ & budget & _)].
  destruct (reenter (T-Z.of_nat (GzRunS.gz_ntick es)) ltac:(lia)) as (pre1 & pin1).
  eapply (next (code,h) dx sx Rx mx libx fcx). exists gh,es.
  pose (last := MS (mkR link (wz (q sp)) gp tp u0 u1 u2 s0 s1 (wz code) b1 b2 b3 b4 b5 b6 b7
     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) fx link fcx None mx (seg_rom image)).
  pose proof (unchanged last whole) as region.
  repeat first [solve [eassumption]|split].
Qed.
End Refill.
