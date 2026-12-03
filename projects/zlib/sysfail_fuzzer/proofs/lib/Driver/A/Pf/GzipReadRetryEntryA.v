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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadRetrySequenceA GzipReadRetryInputA
 GzipReadRetryWalkA GzipGetcRetryA GzipGetcRetryStateA GzipReadRetryFactsA GzipErrorResultA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA LocPin0InstSA GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
Module W := GzipReadRetryWalkA.
Module Seq := GzipReadRetrySequenceA.
Local Notation dp := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.
Local Notation tx := GzReadPW2.GZREADX_TICKS_W.
Local Notation pc z := (wz (AddrAS.f_gzread+z)).
Local Notation pin := (GzipRuntimePinA.pin img loc).
Local Notation cleared g := (gz_error_m g 0 None None).
Local Notation fp d lib p g := (gzfpA (table d lib) p g).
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


Theorem start D L R m st d lb lib fk lo B p g n f sf
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  let top:=bv_unsigned sp in let q:=top-80 in
  dp<=D-80 -> 0<=n<=32768 -> 0<p<2^64 ->
  pre D tx L R m st d lb lib fk ra sp tp fc lo B ->
  pin m tp -> sbufs_cellsA m -> handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g<>0 ->
  (forall first now st1 d1 lib1 R1 i0 i1 i2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr1 fc1,
    munch [(q,top)] m first -> wmono img m first -> rw_cells img first q (Wr.saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) ->
    pre (D-80) tc L R first st d lb lib fk (pc 236) (wz q) tp fc lo B -> handle first d lib p g ->
    post (D-80) (wz q) tp L R lb lib fk (fp d lib p g) lo first st1 d1 now lib1 fc1 B R1 ->
    GzCallA.gz_lkeepA d d1 lib lib1 -> GzOpenSA.gz_error_lookup_keepA g d d1 ->
    GzCallA.gz_bkeepA d d1 lib (GzOpenSA.gz_error_xA (table d lib) p g) -> GzipReadRetryFactsA.fresh d d1 ->
    d_alloc_n d1=d_alloc_n d -> DslZlibS.zt_sys (d_t d1)=DslZlibS.zt_sys (d_t d) -> DslZlibS.zt_errno (d_t d1)=DslZlibS.zt_errno (d_t d) ->
    pre (D-80) tc L R1 now st1 d1 lb lib1 fk (pc 260) (wz q) tp fc1 lo B -> pin now tp -> sbufs_cellsA now ->
    handle now d1 lib1 p (cleared g) ->
    impl R1 (lift (Seq.tail n f sf (cleared g)) d1) st1 Q
      (MS (mkR (pc 260) (wz q) gp tp i0 i1 i2 (wz (-1)) (wz (p+120)) (wz p) (wz io) (wz n) y3 y4 y5 y6 y7
        (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) (wz io) (wz n) s9 s10 s11 i3 i4 i5 i6)
        fr1 (wz AddrAS.f_gz_read) fc1 None now (seg_rom img))) ->
  impl R (lift (Trace.public n g f sf) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f_gzread) fc None m (seg_rom img)).
Proof.
  intros top q fit width positive orig pinned buffers hand mode retry next.
  assert (deep:80<D) by (unfold dp in *;lia).
  assert (wordp:bv_unsigned (wz p)=p) by (apply unsigned_lit;lia).
  destruct (GzRdOpsNrPfA.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv) gd gi
    C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_aheap_fp_lawA AI) C.gzc_rt_shbase_lawA D
    tx 80 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) orig (proj1 (proj1 hand))
    (GzWriteIdlePfA.gzwi_in_heap_app _ g lb lib (proj2 hand)))
    as (inv & stack & geo & allowed & apart & [null|[base gzfp]] & heap_range & floor & room & _);[lia|].
  destruct (GzipReadCallFrameA.status_fields m _ p g (proj1 (proj1 hand))) as (_ & block & md & _);rewrite mode in md.
  apply A_zallocA.implMDA_prefix. eapply evtF_cut.
  { eapply Wr.enter with (p:=p) (lo:=lo);first [eassumption|lia]. }
  intros ms (first & -> & regs & st1 & mi1 & wm & changed). fold top q in regs,st1,changed |- *.
  destruct (GzipReadCallFrameA.push_at resv D tx 80 (pc 236) tc L R m first st d lb lib fk ra sp tp fc lo B p g
    ltac:(lia) eq_refl eq_refl ltac:(unfold tx,tc;lia) orig hand buffers changed wm mi1 st1) as (child & present & buf).
  fold top q in child. pose proof (proj1 (proj2 child)) as thread.
  pose proof child as [(heap & relation & unique & _ & _ & sysp & _ & _ & above & _ & _ & _ & _ & _ &
    (_ & _ & imgfp & _) & _) (_ & al & _ & _ & _ & _ & _ & low & budget & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sysp) as (system & stack1 & floor1).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
  assert (pin1:pin first tp).
  { rewrite thread in pinned |- *.
    eapply (GzipRuntimePinA.across_stack C.gzc_RATPA loc ltac:(apply LocPin0InstSA.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity) m first q top pinned).
    - unfold q,top. change (ATOP+4096<=lo) in above. lia.
    - split;[exact wm|]. intros x out;apply changed;exact (conj out I). }
  destruct (GzipReadCallFrameA.status_fields first _ p g (proj1 (proj1 present))) as (ranges & b1 & _ & er & ag & hv).
  pose proof (proj1 ((proj1 (proj2 (proj1 present))) mode)) as rh.
  pose proof (GzipReadCallFrameA.have_range g rh) as hwidth.
  assert (bool:gz_again g=1) by (destruct rh as (_ & _ & _ & _ & _ & _ & _ & _ & [ag'|ag'] & _);lia).
  pose proof (CharNativeRepresentationA.footprint L R _ first d lb lib fk p g present heap) as hfp.
  eapply evtF_cut.
  { eapply Status.inspect; first [exact b1|exact hfp|exact imgfp|exact er|exact ag|exact hv|exact hwidth|exact (GzRdOpsWalkKitP.rdk_ranges_err g ranges)|rewrite bool;lia]. }
  intros ms (v3 & ->). assert (destination:Status.destination (gz_err g) (gz_again g) (gz_have g)=188) by
    (unfold Status.destination;rewrite bool;change (negb (1=?0)) with true;rewrite Bool.orb_true_r;reflexivity).
  rewrite destination. eapply evtF_cut;[eapply W.clear;first [eassumption|rewrite bool;lia]|]. intros ms ->. apply evtF_done.
  set (E:=fun r sx Rx mx=>fst r=cleared g /\ GzipErrorResultA.result (pc 236) (wz q) gp tp (wz (-1)) (wz (p+120)) (wz (p+76))
       (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) (wz io) (wz n) s9 s10 s11 fr fc L R first d lb lib fk
       p g 0 [] lo B r sx Rx mx /\ d_sched32 (snd r)=d_sched32 d /\ d_cfg (snd r)=d_cfg d /\ d_alloc_n (snd r)=d_alloc_n d /\
       DslZlibS.zt_sys (d_t (snd r))=DslZlibS.zt_sys (d_t d) /\ DslZlibS.zt_errno (d_t (snd r))=DslZlibS.zt_errno (d_t d)).
  eapply (Seq.enter resv R first d lib p g n f sf st _ (fun r sx Rx mx=>E r sx Rx mx /\ GzipReadRetryFactsA.fresh d (snd r) /\
        exists b,fst r=gz_error_m g 0 None b) Q);try eassumption.
  - eapply GzipReadRetryFactsA.outcome with (m:=first)(lib:=lib)(p:=p);first [exact present|exact mode|exact wf|exact low|unfold tc in budget;lia|
        exact unique|intros txt impossible;discriminate|idtac].
    eapply GzipGetcRetryA.clear_at;first [exact pin1|exact present|exact positive|exact mode|idtac].
    + exact (GzipReadRetryInputA.restrict resv (D-80) tc dp GzOpenS.GZERROR_TICKS L R first st d lb lib fk (pc 236) (pc 236) (wz q) tp fc lo B ltac:(unfold dp in *;lia) ltac:(unfold tc,GzOpenS.GZERROR_TICKS;lia) eq_refl child).
    + intros dx sx Rx mx call sch cfg ticks syst erno. exact (conj eq_refl (conj call (conj sch (conj cfg (conj ticks (conj syst erno)))))).
  - intros h d1 sA R1 ms1 [(same & call & sch & cfg & ticks & syst & erno) [fresh _]]. cbn [fst snd] in *. subst h.
    destruct call as (fr1 & fc1 & _ & i0 & i1 & i2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 &
      now & lib1 & -> & errpost & blocks & keep & rep & owned & lookup).
    assert (align:(bv_unsigned (wz q)-dp) mod 8=0) by (unfold dp;Z.div_mod_to_equations;lia).
    destruct (GzipGetcRetryStateA.reenter resv (D-80) tc dp L R R1 first st d lb lib fk (pc 236) (wz q) tp fc lo B p g
      sA d1 now lib1 fc1 ltac:(split;[unfold dp;lia|exact fit]) align child pin1 mode present sch cfg ticks errpost rep owned) as (resume & pin' & updated & whole).
    replace (ret_pc (pc 236)) with (pc 236) by (apply bv_eq;vm_compute;reflexivity).
    apply A_zallocA.implMDA_prefix. eapply evtF_cut.
    pose proof resume as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & img' & _) & _) _].
    { eapply W.read;[exact img'|rewrite Shadow.signed_lit_small64 by lia;lia]. }
    intros ms ->;apply evtF_done. eapply next with (first:=first)(lib1:=lib1);try eassumption.
    + eapply GzipReadRetryInputA.buffers; eassumption.
Qed.
End ReadCall.
