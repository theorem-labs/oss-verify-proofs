(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzReadSAW2 GzRepsCA GzWriteSA GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcInvokeA GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module S := GzReadSAW2.
Module Invoke := GzipGetcInvokeA.
Local Notation wz := (Z_to_bv 64).
Local Notation img := psegsAS.
Local Notation io := AddrAS.d_sc_io.
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation impl := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadReadResultA GzipFreadBufferEnterA GzipFreadBufferExitA GzipReadStaticCallA
  GzipReadCallFrameA GzipReadNestedFrameA GzRdOpsNrPfA GzRdOpsNrLeafPfA CharNativeRepresentationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadRetryEnterA GzipFreadRetryModelA GzipGetcRetryA
  GzipGetcRetryStateA GzipGetcRetryComposeA GzipReadRetryInputA GzipGetcReadTraceA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzOpenSA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostMonoA ZliftSKitA.
Local Notation cleared g := (gz_error_m g 0 None None).
Local Notation errdepth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation errlink := (wz (AddrAS.f_gzfread+0xe4)).
Section ReadCall.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := (@GzCallA.gz_call_preA rc img AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallA.gz_call_postA rc img (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.
Local Notation link := (wz (AddrAS.f_gzfread+0x150)).
Local Notation window d lib p g n := (fun a=>gzfpA (table d lib) p g a \/ GzReadP.in_buf io n a).
Local Notation error_post := (@GzOpenSA.gz_error_postDA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA gd gi errdepth).
Definition request_for (child:Z->gzst->Z->Prop) :=
  forall F D L R m st d lb lib fk lo B p g size count
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop),
  let n:=size*count in let top:=bv_unsigned sp in
  (0<n -> child (D-64) (cleared g) n) -> errdepth<=D-64 -> 0<=size<=16 -> 0<=count<=4096 -> n<=32768 ->
  0<p<2^64 -> pre D ticks L R m st d lb lib fk ra sp tp fc lo B -> (forall R1, AFpZone.fpk L R R1 -> fpA F R1) -> sbufs_cellsA m ->
  GzipRuntimePinA.pin img loc m tp -> handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g<>0 ->
  Invoke.conditions g -> GzBoundS.gz_bndU g -> S.rd_f2sA g d ->
  (forall bytes g' d' st' R' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' final lib',
    post D sp tp L R lb lib fk (window d lib p g n) lo m st' d' final lib' fc' B R' ->
    GzCallA.gz_lkeepA d d' lib lib' -> gz_in_heapA (table d' lib') g' lib' ->
    S.rd_hpostW2A gd gi snd p (bytes,g') final (table d' lib') ->
    GzReadSA.buf_bytesA io bytes final ->
    (exists junk,rw_cells img final io [CB (Z.to_nat n) junk]) -> Z.of_nat (length bytes)<=n ->
    Q ((Z.of_nat (length bytes)/size,bytes,g'),d') st' R'
      (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (Z.of_nat (length bytes)/size)) y1 y2 y3 y4 y5 y6 y7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr' (ret_pc ra) fc' None final (seg_rom img))) ->
  impl R (GzipFreadModel.read resv size count g d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz io) (wz size) (wz count) (wz p) a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gzfread) fc None m (seg_rom img)).
Theorem request_pinned : request_for (GzipReadStaticCallA.at_handle_pinned resv).
Proof.
  intros F D L R m st d lb lib fk lo B p g size count
    ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q n top spec deep sw cw width ptr orig transfer sbuf pin hand mode retry condition bounded dpre next.
  assert (size_ok:0<=n<2^64) by (unfold n in *;nia).
  destruct (GzipReadCallFrameA.status_fields m _ p g (proj1 (proj1 hand))) as (ranges & block & mode_cell & err & ag & have).
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) mode)) as rh.
  assert (again:gz_again g=1) by (destruct rh as (_ & _ & _ & _ & _ & _ & _ & _ & [ag0|ag1] & _);lia).
  rewrite mode in mode_cell. rewrite again in ag.
  pose proof (GzRdOpsWalkKitP.rdk_ranges_err g ranges) as err_range.
  assert (depth:64<D) by (unfold errdepth in deep;lia).
  assert (owned:gz_in_heapA (table d lib) g (lb++lib)) by (apply GzWriteIdlePfA.gzwi_in_heap_app;exact (proj2 hand)).
  destruct (GzRdOpsNrPfA.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv) gd gi ltac:(apply C.gzc_sys_pre_lawA)
    ltac:(apply C.gzc_aheap_below_lawA) ltac:(apply C.gzc_aheap_fp_lawA) ltac:(apply C.gzc_rt_shbase_lawA)
    D ticks 64 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) orig (proj1 (proj1 hand)) owned)
    as (valid & stack & geo & foot & apart & shadow & _).
  destruct shadow as [null|[shadow hfp]];[lia|].
  pose proof (CharNativeRepresentationA.footprint L R _ m d lb lib fk p g hand (proj1 (proj1 orig))) as gzfp.
  fold top in valid,stack,geo,foot,apart. pose proof geo as (room & align & maximum & floor & image_lo).
  assert (sp1:bv_unsigned (wz (top-64))=top-64) by (apply unsigned_lit;unfold HIGHMEM_LO in floor;lia).
  pose proof orig as [(_ & _ & _ & _ & _ & sys & _ & _ & bottom & _) (thread & _)].
  change (ATOP+4096<=lo) in bottom.
  apply A_zallocA.implMDA_prefix. lazymatch goal with |-evtF _ _ ?q _=>set (target:=q) end.
  rewrite <- (Z_to_bv_bv_unsigned sp) at 1;fold top.
  eapply GzipFreadRetryEnterA.call with (p:=p) (lo:=lo) (err:=gz_err g);try solve [eassumption|lia|left;lia].
  intros first junk b4 b5 b6 b7 v0 saved entered valid1 stack1 wm1. unfold target.
  set (q:=wz (top-64)) in *.
  destruct (GzipReadCallFrameA.push_at resv D ticks 64 errlink ticks L R m first st d lb lib fk ra sp tp fc lo B p g
    ltac:(lia) eq_refl eq_refl ltac:(lia) orig hand sbuf entered wm1 valid1 stack1) as (child & present & ready).
  fold top q in child. assert (pin1:GzipRuntimePinA.pin img loc first tp).
  { rewrite thread in pin |- *. eapply (GzipRuntimePinA.across_stack C.gzc_RATPA loc
      ltac:(apply LocPin0InstSA.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity) m first (top-64) top pin).
    - lia.
    - split;[exact wm1|]. intros x away;apply entered;exact (conj away I). }
  pose proof (GzipReadRetryInputA.restrict resv (D-64) ticks errdepth GzOpenS.GZERROR_TICKS L R first st d lb lib fk
    errlink errlink q tp fc lo B ltac:(split;[unfold errdepth;lia|exact deep]) ltac:(unfold ticks,GzOpenS.GZERROR_TICKS;lia) eq_refl child) as errpre.
  assert (pop:forall dx sx Rx mf lib' fc',post (D-64) q tp L R lb lib fk (window d lib p g n) lo first sx dx mf lib' fc' B Rx ->
    rw_cells img mf (top-64) (GzipFreadBufferEnterA.saved ra s0 s1 s2 s3 s4 s5 junk) /\
    post D sp tp L R lb lib fk (window d lib p g n) lo m sx dx mf lib' fc' B Rx /\
    mem_inv img mf /\ stk img mf lo (top-64) /\ GzRdOpsNrLeafPfA.nrl_fpA Rx 64 top).
  { intros dx sx Rx mf lib' fc' combined.
    destruct (GzipReadNestedFrameA.pop resv 64 D ticks L R Rx m first mf st sx d dx lb lib lib' fk ra sp tp fc fc' lo B
      (GzipFreadBufferEnterA.saved ra s0 s1 s2 s3 s4 s5 junk) p g n ltac:(lia) eq_refl ltac:(lia) eq_refl orig hand entered wm1 saved combined)
      as (saved' & outer). fold top in saved'.
    pose proof combined as [(pk & final_inv & final_stack & _) _]. fold top in final_stack;rewrite sp1 in final_stack.
    assert (foot':GzRdOpsNrLeafPfA.nrl_fpA Rx 64 top).
    { destruct foot as [img_fp stk_fp]. split.
      - eapply AFpZone.rng_fpk;[exact pk|exact img_fp|apply AFpZone.zapart_img;unfold ABase.AIMG_HI;lia].
      - eapply AFpZone.rng_fpk;[exact pk|exact stk_fp|apply AFpZone.zapart_atop;lia]. }
    exact (conj saved' (conj outer (conj final_inv (conj final_stack foot')))). }
  set (E:=fun r sx Rx mx=>fst r=cleared g /\
    error_post errlink q gp tp (wz (p+120)) (wz (shadow_of (p+120))) (wz io) (wz size) (wz count) (wz p)
      s6 s7 s8 s9 s10 s11 fr fc L R lb lib fk lo B p g (table d lib) first d r sx Rx mx /\
    DState.d_sched32 (snd r)=DState.d_sched32 d /\ DState.d_cfg (snd r)=DState.d_cfg d /\ DState.d_alloc_n (snd r)=DState.d_alloc_n d /\
    DslZlibS.zt_sys (DState.d_t (snd r))=DslZlibS.zt_sys (DState.d_t d) /\ DslZlibS.zt_errno (DState.d_t (snd r))=DslZlibS.zt_errno (DState.d_t d)).
  eapply (GzipFreadRetryModelA.enter_request resv R first d lib p g size count st _ E Q);try solve [eassumption|exact (proj1 (proj2 dpre))].
  - eapply GzipGetcRetryA.clear_at;try eassumption. intros;unfold E;repeat first [eassumption|reflexivity|split].
  - intros h d1 st1 R1 ms1 (same & errcall & schedule & config & allocation & sys1 & errno1).
    cbn [fst snd] in *. subst h.
    destruct errcall as (fr1 & fc1 & _ & u0 & u1 & u2 & a0 & a1 & a2 & a3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 &
      now & lib1 & -> & errpost & _ & keep1 & rep1 & own1 & lookup1).
    assert (aligned:(bv_unsigned q-errdepth) mod 8=0) by (rewrite sp1;unfold errdepth;Z.div_mod_to_equations;lia).
    destruct (GzipGetcRetryStateA.reenter resv (D-64) ticks errdepth L R R1 first st d lb lib fk errlink q tp fc lo B p g
      st1 d1 now lib1 fc1 ltac:(split;[unfold errdepth;lia|exact deep]) aligned child pin1 mode present schedule config allocation errpost rep1 own1)
      as (before & pinned & updated & whole).
    replace (ret_pc errlink) with errlink by (apply bv_eq;vm_compute;reflexivity).
    unfold GzipFreadRetryModelA.after_clear;fold n. destruct (Z.eqb_spec n 0) as [empty|live].
    + assert (after:post (D-64) q tp L R lb lib fk (window d lib p g n) lo first st1 d1 now lib1 fc1 B R1).
      { eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact whole|intros a touched;now left]. }
      destruct (pop d1 st1 R1 now lib1 fc1 after) as (saved' & outer & final_inv & final_stack & foot').
      apply (proj2 (ZliftSKitA.zliftS_retA (ModelA.amallocD resv) ModelA.afreeD R1 _ ZHooksD.G0 _ d1 st1 Q _)).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. unfold q.
      eapply GzipFreadRetryEnterA.empty with (lo:=lo)(junk:=junk);try solve [eassumption|lia].
      intros w4 restored. replace (wz top) with sp by (unfold top;now rewrite Z_to_bv_bv_unsigned).
      assert (bytes:rw_cells img now io [CB 0 []]).
      { split;[split;[cbn;tauto|apply bytes_at_nil;split;apply Z.leb_le || apply Z.ltb_lt;reflexivity]|].
        unfold wr_at. split;[change (0<=io);apply Z.leb_le;reflexivity|].
        split;[change (io+0<=2^64);apply Z.leb_le;reflexivity|]. intros j within;cbn in within;lia. }
      destruct ((proj1 (proj2 (proj1 updated))) mode) as (rh1 & wq1 & ui1 & wb1 & copy1).
      pose proof (next [] (cleared g) d1 st1 R1 u0 u1 u2 (wz size) (wz 0) (wz p) w4 v5 v6 v7 u3 u4 u5 u6 fr1 fc1 now lib1) as finish.
      assert (zero_items:Z.of_nat (length (@nil Z))/size=0) by (destruct size;reflexivity).
      rewrite zero_items in finish. apply finish;try eassumption.
      * exact (conj (conj rep1 rh1) (conj wq1 (conj ui1 copy1))).
      * rewrite empty;now exists [].
      * cbn;lia.
    + specialize (spec ltac:(lia)).
      pose proof (GzipReadRetryInputA.restrict resv (D-64) ticks (D-64) ticks L R1 now st1 d1 lb lib1 fk errlink link q tp fc1 lo B
        ltac:(lia) ltac:(lia) eq_refl before) as resumed.
      pose proof (GzipReadRetryInputA.buffers (D-64) L R first _ d lb lib fk p g q tp lo st1 d1 now lib1 fc1 B R1
        (proj1 (proj1 child)) present thread whole ready) as buffers.
      pose proof (GzipReadRetryInputA.read_state g d d1 sys1 errno1 dpre) as env.
      pose proof (transfer R1 (proj1 (proj1 whole))) as fp1.
      pose proof resumed as [(_ & _ & unique & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & image1 & _) & _)
        (_ & _ & _ & _ & _ & _ & _ & low & limit & _)].
      apply A_zallocA.implMDA_prefix. eapply GzipFreadRetryEnterA.resume;[unfold n in live;nia|unfold n in live;nia|exact image1|].
      apply GzipFreadRetryModelA.read. apply D_DISPATCH_proofSA.implMDA_evtF_postSA.
      set (fresh:=fun dx:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj=>forall x e,ZHooksD.blk_lookup x (DState.d_blocks dx)=Some e ->
         ZHooksD.blk_lookup x (DState.d_blocks d1)=Some e \/ DState.d_alloc_n d1<=Z.of_N x).
      lazymatch goal with |-impl _ _ _ ?postcond _=>set (outcome:=postcond) end.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono
        with (Q:=fun r sx Rx mx=>(fresh (snd r) -> outcome r sx Rx mx) /\ fresh (snd r)).
      2: { intros r sx Rx mx [done new];exact (done new). }
      eapply (GzipGetcReadTraceA.fresh_at resv n R1 now d1 lib1 p (cleared g) GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
        st1 _ (fun r sx Rx mx=>fresh (snd r) -> outcome r sx Rx mx));try solve [eassumption|exact mode|unfold ticks in limit;lia].
      eapply (GzipReadStaticCallA.run_pinned resv F (D-64) L R1 now st1 d1 lb lib1 fk lo B p (cleared g) n GzReadM.GZ_RD_FUEL
        (GzRdSFuel.GZ_RD_SFUEL g));try solve [eassumption|exact pinned|exact mode|apply Invoke.clear;exact condition|exact bounded|lia|apply Nat.le_refl].
      intros bytes g' dx sx Rx i0 i1 i2 x1 x2 x3 x4 x5 x6 x7 i3 i4 i5 i6 fr' fc' mf lib' after kept owned' _ fields data _ prefix count_ok fresh2.
      unfold outcome.
      destruct (GzipGetcRetryComposeA.compose_for resv (D-64) ticks L R R1 Rx first now mf st st1 sx d d1 dx lb lib lib1 lib' fk
        errlink q tp fc fc1 fc' lo B p g (GzReadP.in_buf io n) child present whole keep1 lookup1 allocation after kept fresh2) as (combined & keep).
      destruct (pop dx sx Rx mf lib' fc' combined) as (saved' & outer & final_inv & final_stack & foot').
      unfold q in *. replace (ret_pc link) with link by (apply bv_eq;vm_compute;reflexivity).
      eapply GzipFreadBufferExitA.finish with (lo:=lo) (junk:=junk);try solve [eassumption|lia].
      intros restored. replace (wz top) with sp by (unfold top;now rewrite Z_to_bv_bv_unsigned).
      eapply next;eassumption.
Qed.
Theorem request : request_for (GzipReadStaticCallA.at_handle resv).
Proof.
  intros F D L R m st d lb lib fk lo B p g size count
    ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q n top child.
  apply (request_pinned F D L R m st d lb lib fk lo B p g size count
    ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q).
  intros live. apply GzipReadStaticCallA.add_runtime,child;exact live.
Qed.
Theorem public F D L R m st d lb lib fk lo B p g size count
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop) :
  let n:=size*count in let top:=bv_unsigned sp in
  GzipReadStaticCallA.at_handle resv (D-64) (cleared g) n -> errdepth<=D-64 -> 0<size<=16 -> 0<count<=4096 -> n<=32768 ->
  0<p<2^64 -> pre D ticks L R m st d lb lib fk ra sp tp fc lo B -> (forall R1, AFpZone.fpk L R R1 -> fpA F R1) -> sbufs_cellsA m ->
  GzipRuntimePinA.pin img loc m tp -> handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g<>0 ->
  Invoke.conditions g -> GzBoundS.gz_bndU g -> S.rd_f2sA g d ->
  (forall bytes g' d' st' R' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' final lib',
    post D sp tp L R lb lib fk (window d lib p g n) lo m st' d' final lib' fc' B R' ->
    GzCallA.gz_lkeepA d d' lib lib' -> gz_in_heapA (table d' lib') g' lib' ->
    S.rd_hpostW2A gd gi snd p (bytes,g') final (table d' lib') ->
    GzReadSA.buf_bytesA io bytes final ->
    (exists junk,rw_cells img final io [CB (Z.to_nat n) junk]) -> Z.of_nat (length bytes)<=n ->
    Q ((Z.of_nat (length bytes)/size,bytes,g'),d') st' R'
      (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (Z.of_nat (length bytes)/size)) y1 y2 y3 y4 y5 y6 y7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr' (ret_pc ra) fc' None final (seg_rom img))) ->
  impl R (GzipFreadModel.read resv size count g d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz io) (wz size) (wz count) (wz p) a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gzfread) fc None m (seg_rom img)).
Proof.
  cbv zeta. intros spec deep sw cw. eapply request;first [exact (fun _=>spec)|assumption|lia].
Qed.
End ReadCall.
