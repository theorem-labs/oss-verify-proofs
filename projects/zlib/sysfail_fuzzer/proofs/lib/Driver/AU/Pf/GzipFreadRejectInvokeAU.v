(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation img := psegsAUS.
Local Notation io := AddrAUS.d_sc_io.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation impl := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFreadBufferEnterAU
  GzipReadCallFrameAU GzipReadNestedFrameAU GzRdOpsNrPfAU GzRdOpsNrLeafPfAU CharNativeRepresentationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFreadRetryEnterAU GzipGetcRetryAU GzipGetcRetryStateAU
  GzipGetcRetryComposeAU GzipReadRetryInputAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU.
Local Notation cleared g := (gz_error_m g 0 None None).
Local Notation errdepth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation errlink := (wz (AddrAUS.f_gzfread+0xec)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFreadRejectEnterAU GzipFreadRejectWalkAU GzipFreadRejectModelAU
  GzipFreadRejectCallAU PublicWriteFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
Local Notation reportlink := (wz (AddrAUS.f_gzfread+0x130)).
Section ReadCall.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := (@GzCallAU.gz_call_preA rc img AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI) GzCallInstSAU.gzc_sched_repA
  GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc img (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
  GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).

Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.
Local Notation window d lib p g n := (fun a=>gzfpA (table d lib) p g a \/ GzReadP.in_buf io n a).
Local Notation error_post := (@GzOpenSAU.gz_error_postDA rc (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA
  GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA gd gi errdepth).
Theorem run D L R m st d lb lib fk lo B p g size count
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  errdepth<=D-64 -> 0<size<2^64 -> 0<=count<2^64 -> 2^64<=size*count -> 0<p<2^64 ->
  pre D ticks L R m st d lb lib fk ra sp tp fc lo B -> sbufs_cellsA m -> GzipRuntimePinAU.pin img loc m tp ->
  handle m d lib p g -> gz_mode g=GZ_READ -> (gz_again g=0 -> GzReadM.gz_serious g=false \/ 0<gz_have g) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  (forall h dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mf lib',
    post D sp tp L R lb lib fk (window d lib p g 0) lo m sx dx mf lib' fc' B Rx ->
    GzCallAU.gz_lkeepA d dx lib lib' -> handle mf dx lib' p h ->
    Q ((0,[]:list Z,h),dx) sx Rx
      (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz 0) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           i3 i4 i5 i6) fr' (ret_pc ra) fc' None mf (seg_rom img))) ->
  impl R (GzipFreadModel.read resv size count g d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz io) (wz size) (wz count) (wz p) a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gzfread) fc None m (seg_rom img)).
Proof.
  intros deep sw cw high ptr orig sbuf pin hand mode status wf finish. set (top:=bv_unsigned sp).
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) mode)) as rh.
  destruct (GzipReadFieldsAU.status_fields m _ p g (proj1 (proj1 hand))) as (ranges & block & mode_cell & err & ag & have).
  rewrite mode in mode_cell. pose proof (GzRdOpsWalkKitP.rdk_ranges_err g ranges) as err_range.
  assert (depth:64<D) by (unfold errdepth in deep;lia).
  assert (owned:gz_in_heapA (table d lib) g (lb++lib)) by (apply GzWriteIdlePfAU.gzwi_in_heap_app;exact (proj2 hand)).
  destruct (GzRdOpsNrPfAU.nr_entryA (GzCallInstSAU.gzc_AHEAPA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv) gd gi ltac:(apply GzCallInstSAU.gzc_sys_pre_lawA)
    ltac:(apply GzCallInstSAU.gzc_aheap_below_lawA) ltac:(apply GzCallInstSAU.gzc_aheap_fp_lawA) ltac:(apply GzCallInstSAU.gzc_rt_shbase_lawA)
    D ticks 64 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) orig (proj1 (proj1 hand)) owned)
    as (valid & stack & geo & foot & apart & shadow & _).
  destruct shadow as [null|[shadow hfp]];[lia|].
  pose proof (CharNativeRepresentationAU.footprint L R _ m d lb lib fk p g hand (proj1 (proj1 orig))) as gzfp.
  fold top in valid,stack,geo,foot,apart. pose proof geo as (room & align & maximum & floor & image_lo).
  assert (sp1:bv_unsigned (wz (top-64))=top-64) by (apply unsigned_lit;unfold HIGHMEM_LO in floor;lia).
  pose proof orig as [(_ & _ & _ & _ & _ & sys & _ & _ & bottom & _) (thread & _)].
  change (ATOP+4096<=lo) in bottom.
  set (q:=wz (top-64)) in *.
  assert (stack_pin:forall first, munch [(top-64,top)] m first -> wmono img m first -> GzipRuntimePinAU.pin img loc first tp).
  { intros first entered wm1. rewrite thread in pin |- *. eapply (GzipRuntimePinAU.across_stack GzCallInstSAU.gzc_RATPA loc
      ltac:(apply LocPin0InstSAU.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity) m first (top-64) top pin).
    - lia.
    - split;[exact wm1|]. intros x away;apply entered;exact (conj away I). }
  assert (pop:forall first junk, munch [(top-64,top)] m first -> wmono img m first ->
    rw_cells img first (top-64) (GzipFreadBufferEnterAU.saved ra s0 s1 s2 s3 s4 s5 junk) -> forall dx sx Rx mf lib' fc',post (D-64) q tp L R lb lib fk (window d lib p g 0) lo first sx dx mf lib' fc' B Rx ->
    rw_cells img mf (top-64) (GzipFreadBufferEnterAU.saved ra s0 s1 s2 s3 s4 s5 junk) /\
    post D sp tp L R lb lib fk (window d lib p g 0) lo m sx dx mf lib' fc' B Rx /\
    mem_inv img mf /\ stk img mf lo (top-64) /\ GzRdOpsNrLeafPfAU.nrl_fpA Rx 64 top).
  { intros first junk entered wm1 saved dx sx Rx mf lib' fc' combined.
    destruct (GzipReadNestedFrameAU.pop resv 64 D ticks L R Rx m first mf st sx d dx lb lib lib' fk ra sp tp fc fc' lo B
      (GzipFreadBufferEnterAU.saved ra s0 s1 s2 s3 s4 s5 junk) p g 0 ltac:(lia) eq_refl ltac:(lia) eq_refl orig hand entered wm1 saved combined)
      as (saved' & outer). fold top in saved'.
    pose proof combined as [(pk & final_inv & final_stack & _) _]. fold top in final_stack;rewrite sp1 in final_stack.
    assert (foot':GzRdOpsNrLeafPfAU.nrl_fpA Rx 64 top).
    { destruct foot as [img_fp stk_fp]. split.
      - eapply AFpZone.rng_fpk;[exact pk|exact img_fp|apply AFpZone.zapart_img;unfold ABase.AIMG_HI;lia].
      - eapply AFpZone.rng_fpk;[exact pk|exact stk_fp|apply AFpZone.zapart_atop;lia]. }
    exact (conj saved' (conj outer (conj final_inv (conj final_stack foot')))). }
  assert (leave:forall first junk dx sx Rx mf lib' fc' h fr' lr i0 i1 i2 x0 x1 v0 v1 v2 v3 v4 v5 v6 v7 x2 x3 x4 x5 i3 i4 i5 i6,
    munch [(top-64,top)] m first -> wmono img m first ->
    rw_cells img first (top-64) (GzipFreadBufferEnterAU.saved ra s0 s1 s2 s3 s4 s5 junk) ->
    post (D-64) q tp L R lb lib fk (window d lib p g 0) lo first sx dx mf lib' fc' B Rx ->
    GzCallAU.gz_lkeepA d dx lib lib' -> handle mf dx lib' p h ->
    evtF img Rx (Q ((0,[]:list Z,h),dx) sx Rx)
      (MS (mkR lr q gp tp i0 i1 i2 x0 x1 v0 v1 v2 v3 v4 v5 v6 v7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6)
         fr' (wz (AddrAUS.f_gzfread+0x15c)) fc' None mf (seg_rom img))).
  { intros first junk dx sx Rx mf lib' fc' h fr' lr i0 i1 i2 x0 x1 v0 v1 v2 v3 v4 v5 v6 v7 x2 x3 x4 x5 i3 i4 i5 i6 entered wm1 saved after keep hand'.
    destruct (pop first junk entered wm1 saved dx sx Rx mf lib' fc' after) as (saved' & outer & mi & stk' & fp').
    unfold q. eapply GzipFreadRejectWalkAU.leave with (lo:=lo)(junk:=junk);try eassumption.
    replace (wz top) with sp by (unfold top;now rewrite Z_to_bv_bv_unsigned). eapply finish;eassumption. }
  destruct (Z.eq_dec (gz_again g) 0) as [idle|again].
  - rewrite idle in ag. assert (domain:GzipFreadBufferEnterAU.enter_domain (gz_err g) (gz_have g)).
    { split;[exact (GzipReadFieldsAU.have_range g rh)|].
      destruct (status idle) as [normal|pending];[|tauto]. unfold GzReadM.gz_serious in normal.
      apply Bool.negb_false_iff,Bool.orb_true_iff in normal. destruct normal as [ok|ok];apply Z.eqb_eq in ok;tauto. }
    apply A_zallocA.implMDA_prefix. lazymatch goal with |-evtF _ _ ?pred _=>set (target:=pred) end.
    rewrite <- (Z_to_bv_bv_unsigned sp) at 1;fold top.
    eapply GzipFreadRejectEnterAU.call with (p:=p)(lo:=lo)(err:=gz_err g)(have:=gz_have g);try solve [eassumption|lia|left;lia].
    intros first junk b5 b6 b7 y0 saved entered mi stk' wm1. unfold target.
    destruct (GzipReadCallFrameAU.push_at resv D ticks 64 reportlink ticks L R m first st d lb lib fk ra sp tp fc lo B p g
      ltac:(lia) eq_refl eq_refl ltac:(lia) orig hand sbuf entered wm1 mi stk') as (child & installed & _).
    apply GzipFreadRejectModelAU.enter_idle;try solve [eassumption|lia].
    eapply GzipFreadRejectCallAU.reject;try solve [eassumption|apply stack_pin;assumption].
    intros h dx sx Rx i0 i1 i2 v0 v1 v2 v3 v4 v5 v6 v7 i3 i4 i5 i6 fr' fc' mf lib' lr post' blocks keep fresh updated.
    eapply leave;first [exact entered|exact wm1|exact saved|exact keep|exact updated|idtac].
    eapply GzDpostMonoAU.gz_call_post_monoA;[apply GzCallInstSAU.gzc_apres_monoA|exact post'|].
    intros a hit. left;eapply PublicWriteFrameAU.w0_errx_fpA;[exact (proj1 (proj2 installed))|exact hit].
  - assert (again1:gz_again g=1) by (destruct rh as (_ & _ & _ & _ & _ & _ & _ & _ & [zero|one] & _);lia).
    rewrite again1 in ag. apply A_zallocA.implMDA_prefix. lazymatch goal with |-evtF _ _ ?pred _=>set (target:=pred) end.
    rewrite <- (Z_to_bv_bv_unsigned sp) at 1;fold top.
    eapply GzipFreadRetryEnterAU.call with (p:=p)(lo:=lo)(err:=gz_err g);try solve [eassumption|lia|left;lia].
    intros first junk b4 b5 b6 b7 v0 saved entered valid1 stack1 wm1. unfold target.
    destruct (GzipReadCallFrameAU.push_at resv D ticks 64 errlink ticks L R m first st d lb lib fk ra sp tp fc lo B p g
      ltac:(lia) eq_refl eq_refl ltac:(lia) orig hand sbuf entered wm1 valid1 stack1) as (child & present & ready).
    fold top q in child. pose proof (stack_pin first entered wm1) as pin1.
    pose proof (GzipReadRetryInputAU.restrict resv (D-64) ticks errdepth GzOpenS.GZERROR_TICKS L R first st d lb lib fk
      errlink errlink q tp fc lo B ltac:(split;[unfold errdepth;lia|exact deep]) ltac:(unfold ticks,GzOpenS.GZERROR_TICKS;lia) eq_refl child) as errpre.
  set (E:=fun r sx Rx mx=>fst r=cleared g /\
    error_post errlink q gp tp (wz (p+120)) (wz (shadow_of (p+120))) (wz io) (wz size) (wz count) (wz p)
      s6 s7 s8 s9 s10 s11 fr fc L R lb lib fk lo B p g (table d lib) first d r sx Rx mx /\
    DState.d_sched32 (snd r)=DState.d_sched32 d /\ DState.d_cfg (snd r)=DState.d_cfg d /\ DState.d_alloc_n (snd r)=DState.d_alloc_n d /\
    DslZlibS.zt_sys (DState.d_t (snd r))=DslZlibS.zt_sys (DState.d_t d) /\ DslZlibS.zt_errno (DState.d_t (snd r))=DslZlibS.zt_errno (DState.d_t d)).
  eapply (GzipFreadRejectModelAU.enter_retry resv R first d lib p g size count st _ E Q);try solve [eassumption|lia].
    + eapply GzipGetcRetryAU.clear_at;try eassumption. intros;unfold E;repeat first [eassumption|reflexivity|split].
    + intros h d1 st1 R1 ms1 (same & errcall & schedule & config & allocation & sys1 & errno1).
    cbn [fst snd] in *. subst h.
    destruct errcall as (fr1 & fc1 & _ & u0 & u1 & u2 & a0 & a1 & a2 & a3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 &
      now & lib1 & -> & errpost & _ & keep1 & rep1 & own1 & lookup1).
    assert (aligned:(bv_unsigned q-errdepth) mod 8=0) by (rewrite sp1;unfold errdepth;Z.div_mod_to_equations;lia).
    destruct (GzipGetcRetryStateAU.reenter resv (D-64) ticks errdepth L R R1 first st d lb lib fk errlink q tp fc lo B p g
      st1 d1 now lib1 fc1 ltac:(split;[unfold errdepth;lia|exact deep]) aligned child pin1 mode present schedule config allocation errpost rep1 own1)
      as (before & pinned & updated & whole).
    replace (ret_pc errlink) with errlink by (apply bv_eq;vm_compute;reflexivity).
    pose proof before as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & imagefp & _) & _) _].
    apply A_zallocA.implMDA_prefix. apply GzipFreadRejectWalkAU.resume;[exact imagefp|].
    pose proof (GzipReadRetryInputAU.restrict resv (D-64) ticks (D-64) ticks L R1 now st1 d1 lb lib1 fk errlink reportlink q tp fc1 lo B
      ltac:(lia) ltac:(lia) eq_refl before) as call_pre.
    eapply GzipFreadRejectCallAU.reject;try solve [exact call_pre|eassumption|rewrite sys1;exact wf|change (gz_mode g=GZ_READ);exact mode].
    intros h dx sx Rx i0 i1 i2 w0 w1 w2 w3 w4 w5 w6 w7 i3 i4 i5 i6 fr' fc' mf lib' lr last blocks keep fresh hand'.
    assert (next:post (D-64) q tp L R1 lb lib1 fk (window d1 lib1 p (cleared g) 0) lo now sx dx mf lib' fc' B Rx).
    { eapply GzDpostMonoAU.gz_call_post_monoA;[apply GzCallInstSAU.gzc_apres_monoA|exact last|].
      intros a hit. left;eapply PublicWriteFrameAU.w0_errx_fpA;[exact (proj1 (proj2 updated))|exact hit]. }
    destruct (GzipGetcRetryComposeAU.compose_for resv (D-64) ticks L R R1 Rx first now mf st st1 sx d d1 dx lb lib lib1 lib'
      fk errlink q tp fc fc1 fc' lo B p g (GzReadP.in_buf io 0) child present whole keep1 lookup1 allocation next keep fresh)
      as (combined & kept).
    eapply leave;eassumption.
Qed.
End ReadCall.
