(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzReadSAW2 GzRepsCA GzWriteSA GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadStaticA GzipReadZeroContractA GzipGetcInvokeA
  GzipGetcReadTraceA GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module S := GzReadSAW2.
Module Invoke := GzipGetcInvokeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadCallFrameA GzipReadWrapperA GzipReadWrapperStatusA
  GzipReadRegularA GzipReadStaticCallA GzipReadAfterA GzRdOpsNrPfA CharNativeRepresentationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Module Wr := GzipReadWrapperA.
Module Status := GzipReadWrapperStatusA.
Module Trace := GzipReadRegularA.
Module Read := GzipGetcReadTraceA.
Local Notation wz := (Z_to_bv 64).
Local Notation img := psegsAS.
Local Notation io := AddrAS.d_sc_io.
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation impl := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation tx := GzReadPW2.GZREADX_TICKS_W.
Local Notation pc off := (wz (AddrAS.f_gzread+off)).
Section ReadCall.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := (@GzCallA.gz_call_preA rc img AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc img (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).


Lemma enter D L R m st d lb lib fk lo B p g n f sf
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  let top:=bv_unsigned sp in let q:=top-80 in
  80<D -> 0<=n<=32768 -> 0<p<2^64 -> pre D tx L R m st d lb lib fk ra sp tp fc lo B ->
  sbufs_cellsA m -> handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g=0 ->
  (GzReadM.gz_serious g && (gz_have g=?0))%bool=false ->
  (forall first u3, ATOP<=q -> munch [(q,top)] m first -> wmono img m first ->
    rw_cells img first q (Wr.saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) ->
    pre (D-80) tc L R first st d lb lib fk (pc 260) (wz q) tp fc lo B -> handle first d lib p g -> sbufs_cellsA first ->
    impl R (lift (Trace.public n g f sf) d) st Q
      (MS (mkR (pc 260) (wz q) gp tp t0 t1 t2 (wz (-1)) (wz (p+120)) (wz p) (wz io) (wz n) u3 (wz (-5))
       a5 a6 a7 (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz AddrAS.f_gz_read) fc None first (seg_rom img))) ->
  impl R (lift (Trace.public n g f sf) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f_gzread) fc None m (seg_rom img)).
Proof.
  intros top q deep width positive orig buffers hand mode idle route next.
  assert (wordp:bv_unsigned (wz p)=p) by (apply unsigned_lit;lia).
  destruct (GzRdOpsNrPfA.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv) gd gi
    C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_aheap_fp_lawA AI) C.gzc_rt_shbase_lawA D
    GzReadPW2.GZREADX_TICKS_W 80 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) orig (proj1 (proj1 hand))
    (GzWriteIdlePfA.gzwi_in_heap_app _ g lb lib (proj2 hand)))
    as (inv & stack & geo & allowed & apart & [null|[base gzfp]] & heap_range & floor & room & _);[lia|].
  destruct (GzipReadCallFrameA.status_fields m _ p g (proj1 (proj1 hand))) as (_ & block & md & _);rewrite mode in md.
  apply A_zallocA.implMDA_prefix. eapply evtF_cut.
  { eapply Wr.enter with (p:=p) (lo:=lo);first [eassumption|lia]. }
  intros ms (first & -> & regs & st1 & mi1 & wm & changed).
  pose proof (proj1 (proj1 orig)) as hp. set (ret:=wz (AddrAS.f_gzread+260)).
  destruct (GzipReadCallFrameA.push_at resv D GzReadPW2.GZREADX_TICKS_W 80 ret GzReadPW2.GZREAD_TICKS_W L R m first st d lb lib fk
    ra sp tp fc lo B p g ltac:(lia) eq_refl eq_refl ltac:(unfold GzReadPW2.GZREADX_TICKS_W,GzReadPW2.GZREAD_TICKS_W;lia)
    orig hand buffers changed wm mi1 st1) as (entered & hand1 & buffers1).
  destruct (GzipReadCallFrameA.status_fields first _ p g (proj1 (proj1 hand1))) as (ranges & b1 & _ & err & ag & hv).
  pose proof (GzipReadCallFrameA.have_range g (proj1 (proj1 (proj2 (proj1 hand1)) mode))) as hwidth.
  pose proof (CharNativeRepresentationA.footprint L R _ first d lb lib fk p g hand1 (proj1 (proj1 entered))) as gfp1.
  rewrite idle in ag.
  assert (destination:Status.destination (gz_err g) 0 (gz_have g)=188).
  { unfold GzReadM.gz_serious in route. change ZIface.Z_OK with 0 in route. change ZIface.Z_BUF_ERROR with (-5) in route.
    unfold Status.destination. destruct (gz_err g=?0),(gz_err g=?(-5)),(gz_have g=?0);cbn in route |- *;congruence. }
  eapply evtF_cut.
  { eapply Status.inspect with (err:=gz_err g)(again:=0)(have:=gz_have g);
      first [eassumption|exact (proj1 allowed)|exact (GzRdOpsWalkKitP.rdk_ranges_err _ ranges)|lia]. }
  intros ms (v3 & ->);rewrite destination. eapply evtF_cut.
  { eapply Status.call;first [eassumption|exact (proj1 allowed)|rewrite Shadow.signed_lit_small64 by lia;lia]. }
  intros ms (u3 & ->). apply evtF_done.
  eapply next;try eassumption. unfold q,top;lia.
Qed.

Theorem regular F D L R m st d lb lib fk lo B p g n f sf
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  let X:=fun a=>gzfpA (table d lib) p g a \/ GzReadP.in_buf io n a in
  GzipReadStaticCallA.at_handle resv (D-80) g n -> 80<D -> 0<=n<=32768 -> 0<p<2^64 ->
  pre D GzReadPW2.GZREADX_TICKS_W L R m st d lb lib fk ra sp tp fc lo B ->
  fpA F R -> sbufs_cellsA m -> GzCallA.gz_locale_pinA img loc m tp -> handle m d lib p g ->
  gz_mode g=GZ_READ -> gz_again g=0 -> (GzReadM.gz_serious g && (gz_have g=?0))%bool=false ->
  Invoke.conditions g -> GzBoundS.gz_bndU g -> S.rd_f2sA g d ->
  (GzReadM.GZ_RD_FUEL<=f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=sf)%nat ->
  (forall bytes g' gh, Read.read_n n g f sf (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((bytes,g'),gh) ->
      Trace.ordinary bytes g') ->
  (forall bytes g' d' st' R' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' final lib',
    post D sp tp L R lb lib fk X lo m st' d' final lib' fc' B R' ->
    GzCallA.gz_lkeepA d d' lib lib' -> gz_in_heapA (table d' lib') g' lib' ->
    GzCallA.gz_bkeepA d d' lib (gzfpA (table d lib) p g) ->
    S.rd_hpostW2A gd gi snd p (bytes,g') final (table d' lib') ->
    GzReadSA.buf_bytesA io bytes final -> S.blk_mkeepA g g' (table d lib) (table d' lib') ->
    (exists junk,rw_cells img final io [CB (Z.to_nat n) junk]) ->
    Q (Trace.result (bytes,g'),d') st' R'
      (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (GzipReadAfterA.value (Z.of_nat (length bytes)) (gz_err g'))) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr' (ret_pc ra) fc' None final (seg_rom img))) ->
  impl R (lift (Trace.public n g f sf) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f_gzread) fc None m (seg_rom img)).
Proof.
  intros X child deep width positive orig fp buffers pin hand mode idle route cond bound dpre fuel skip outcomes next.
  eapply enter;try eassumption.
  intros first u3 above changed wm regs entered hand1 buffers1.
  set (ret:=pc 260).
  assert (pinned:GzCallA.gz_locale_pinA img loc first tp).
  { pose proof (proj1 (proj2 orig)) as thread. rewrite thread in pin |- *. eapply C.gzc_locpin_frameA with (lo:=bv_unsigned sp-80)(sp:=bv_unsigned sp);
      try solve [exact pin|lia|split;apply Z.leb_le;reflexivity].
    split;[exact wm|]. intros x where_;apply changed;cbn [outside];intuition lia. }
  eapply (Trace.replay resv R m d lib p g n f sf st _ Q
    (fun z sx Rx mx=>GzReadRun.gz_rdWB (snd (fst z)) -> Trace.ordinary (fst (fst z)) (snd (fst z)) ->
       evtF img Rx (Q (Trace.result (fst z),snd z) sx Rx) mx));try eassumption.
  - eapply (GzipReadStaticCallA.run_handle resv F (D-80) L R first st d lb lib fk lo B p g n f sf);
      try solve [eassumption|lia].
    intros bytes g' dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' final lib' post' kept owned blocks repr data ids cells count wb regular.
    pose proof (Read.returned_handle dx lib' final p bytes g' repr owned wb) as hout.
    change (ret_pc (wz (AddrAS.f_gzread+260))) with (ret_pc ret).
    assert (ret_word:ret_pc ret=ret) by (apply bv_eq;vm_compute;reflexivity).
    rewrite ret_word. eapply evtF_mono.
    { eapply (GzipReadAfterA.finish resv D GzReadPW2.GZREADX_TICKS_W L R Rx m first final st sx d dx lb lib lib' fk fc lo B p g g' n);
        try solve [eassumption|lia].
      intros empty quiet. apply regular;[destruct bytes;[reflexivity|cbn in empty;lia]|exact quiet]. }
    intros ms (y & -> & restored). eapply next with (lib':=lib');eassumption.
  - intros bytes g' dx sx Rx mx wb regular done. apply done;assumption.
Qed.
End ReadCall.
