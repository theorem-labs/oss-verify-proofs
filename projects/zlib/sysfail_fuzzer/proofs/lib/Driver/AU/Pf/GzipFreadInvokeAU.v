(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzReadSAU GzReadSAUW2 GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module S := GzReadSAUW2.
Module Invoke := GzipGetcInvokeAU.
Local Notation wz := (Z_to_bv 64).
Local Notation img := psegsAUS.
Local Notation io := AddrAUS.d_sc_io.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation impl := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFreadReadResultAU GzipFreadBufferEnterAU GzipFreadBufferExitAU GzipReadStaticCallAU
  GzipReadCallFrameAU GzipReadNestedFrameAU GzipRuntimePinAU GzRdOpsNrPfAU GzRdOpsNrLeafPfAU CharNativeRepresentationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require D_DISPATCH_proofSAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU ShadowA.
Section ReadCall.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := (@GzCallAU.gz_call_preA rc img AddrAUS.img_lo AddrAUS.img_hi (H.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc img (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).

Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.
Local Notation link := (wz (AddrAUS.f_gzfread+0x150)).
Local Notation window d lib p g n := (fun a=>gzfpA (table d lib) p g a \/ GzReadP.in_buf io n a).
Definition call_for (runtime:(word->option byte)->word->Prop) (child:Z->gzst->Z->Prop) :=
  forall F D L R m st d lb lib fk lo B p g size count
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) (Q:_ -> _ -> _ -> _ -> Prop),
  let n:=size*count in let top:=bv_unsigned sp in
  child (D-64) g n -> 64<D -> 0<size<=16 -> 0<count<=4096 -> n<=32768 ->
  0<p<2^64 -> pre D ticks L R m st d lb lib fk ra sp tp fc lo B -> fpA F R -> sbufs_cellsA m ->
  runtime m tp -> handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g=0 ->
  (GzReadM.gz_serious g=false \/ 0<gz_have g) -> Invoke.conditions g -> GzBoundS.gz_bndU g -> S.rd_f2sA g d ->
  (forall bytes g' d' st' R' i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' final lib',
    post D sp tp L R lb lib fk (window d lib p g n) lo m st' d' final lib' fc' B R' ->
    GzCallAU.gz_lkeepA d d' lib lib' -> gz_in_heapA (table d' lib') g' lib' ->
    GzCallAU.gz_bkeepA d d' lib (gzfpA (table d lib) p g) ->
    S.rd_hpostW2A gd gi snd p (bytes,g') final (table d' lib') ->
    GzReadSAU.buf_bytesA io bytes final -> S.blk_mkeepA g g' (table d lib) (table d' lib') ->
    (exists junk,rw_cells img final io [CB (Z.to_nat n) junk]) -> Z.of_nat (length bytes)<=n ->
    Q ((Z.of_nat (length bytes)/size,bytes,g'),d') st' R'
      (MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (Z.of_nat (length bytes)/size)) y1 y2 y3 y4 y5 y6 y7
          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr' (ret_pc ra) fc' None final (seg_rom img))) ->
  impl R (GzipFreadModel.read resv size count g d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz io) (wz size) (wz count) (wz p) a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gzfread) fc None m (seg_rom img)).
Local Lemma enter_read runtime child :
  (forall m m' bottom top, runtime m (wz C.gzc_RATPA) -> ATOP<=bottom ->
    GzCallAU.gz_stk_chgA img bottom top m m' -> runtime m' (wz C.gzc_RATPA)) ->
  GzipReadStaticCallAU.call_for resv runtime child -> call_for runtime child.
Proof.
  intros stack_pin read F D L R m st d lb lib fk lo B p g size count
    ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc Q n top spec deep sw cw width ptr orig fp sbuf pin hand mode idle status condition bounded dpre next.
  assert (size_ok:0<n<2^64) by (unfold n in *;nia).
  destruct (GzipReadFieldsAU.status_fields m _ p g (proj1 (proj1 hand))) as (ranges & block & mode_cell & err & ag & have).
  rewrite mode in mode_cell. rewrite idle in ag.
  pose proof (GzipReadFieldsAU.have_range g (proj1 ((proj1 (proj2 (proj1 hand))) mode))) as have_range.
  pose proof (GzRdOpsWalkKitP.rdk_ranges_err g ranges) as err_range.
  assert (domain:GzipFreadBufferEnterAU.enter_domain (gz_err g) (gz_have g)).
  { split;[exact have_range|]. destruct status as [normal|pending];[|tauto].
    unfold GzReadM.gz_serious in normal. apply Bool.negb_false_iff,Bool.orb_true_iff in normal.
    destruct normal as [ok|eof];apply Z.eqb_eq in ok || apply Z.eqb_eq in eof;tauto. }
  assert (owned:gz_in_heapA (table d lib) g (lb++lib)) by (apply GzWriteIdlePfAU.gzwi_in_heap_app;exact (proj2 hand)).
  destruct (GzRdOpsNrPfAU.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun l=>H.aresv_ok l resv) gd gi ltac:(apply C.gzc_sys_pre_lawA)
    ltac:(apply C.gzc_aheap_below_lawA) ltac:(apply C.gzc_aheap_fp_lawA) ltac:(apply C.gzc_rt_shbase_lawA)
    D ticks 64 L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) orig (proj1 (proj1 hand)) owned)
    as (valid & stack & geo & foot & apart & shadow & _).
  destruct shadow as [null|[shadow hfp]];[lia|].
  pose proof (CharNativeRepresentationAU.footprint L R _ m d lb lib fk p g hand (proj1 (proj1 orig))) as gzfp.
  fold top in valid,stack,geo,foot,apart. pose proof geo as (room & align & maximum & floor & image_lo).
  assert (sp1:bv_unsigned (wz (top-64))=top-64) by (apply unsigned_lit;unfold HIGHMEM_LO in floor;lia).
  pose proof orig as [(_ & _ & _ & _ & _ & sys & _ & _ & bottom & _) (thread & _)].
  change (ATOP+4096<=lo) in bottom.
  eapply GzipFreadReadResultAU.result;[exact mode|exact idle|exact status|exact size_ok|].
  apply A_zallocA.implMDA_prefix. lazymatch goal with |-evtF _ _ ?q _=>set (target:=q) end.
  rewrite <- (Z_to_bv_bv_unsigned sp) at 1;fold top.
  eapply GzipFreadBufferEnterAU.call with (p:=p) (lo:=lo) (have:=gz_have g) (err:=gz_err g);
    try solve [eassumption|lia|left;lia].
  intros m1 junk b5 b6 b7 y0 saved entered mi1 st1 wm1. unfold target;fold n.
  destruct (GzipReadCallFrameAU.push_at resv D ticks 64 link ticks L R m m1 st d lb lib fk ra sp tp fc lo B p g
    ltac:(lia) eq_refl eq_refl ltac:(lia) orig hand sbuf entered wm1 mi1 st1) as (inner & hand1 & sbuf1).
  assert (pin1:runtime m1 tp).
  { rewrite thread in pin |- *. eapply (stack_pin m m1 (top-64) top);[exact pin|lia|].
    split;[exact wm1|]. intros a out. apply entered;cbn [outside];intuition lia. }
  apply D_DISPATCH_proofSAU.implMDA_evtF_postSAU.
  eapply (read F (D-64) L R m1 st d lb lib fk lo B p g n GzReadM.GZ_RD_FUEL
    (GzRdSFuel.GZ_RD_SFUEL g));try solve [eassumption|lia|apply Nat.le_refl].
  intros bytes g' dx sx Rx i0 i1 i2 x1 x2 x3 x4 x5 x6 x7 i3 i4 i5 i6 fr' fc' mf lib' after kept owned' blocks fields data ids prefix count_ok.
  destruct (GzipReadNestedFrameAU.pop resv 64 D ticks L R Rx m m1 mf st sx d dx lb lib lib' fk ra sp tp fc fc' lo B
    (GzipFreadBufferEnterAU.saved ra s0 s1 s2 s3 s4 s5 junk) p g n ltac:(lia) eq_refl ltac:(lia) eq_refl orig hand entered wm1 saved after)
    as (saved' & outer). fold top in saved'.
  pose proof after as [(pk & final_inv & final_stack & _) _]. fold top in final_stack;rewrite sp1 in final_stack.
  assert (foot':GzRdOpsNrLeafPfAU.nrl_fpA Rx 64 top).
  { destruct foot as [img_fp stk_fp]. split.
    - eapply AFpZone.rng_fpk;[exact pk|exact img_fp|apply AFpZone.zapart_img;unfold ABase.AIMG_HI;lia].
    - eapply AFpZone.rng_fpk;[exact pk|exact stk_fp|apply AFpZone.zapart_atop;lia]. }
  replace (ret_pc link) with link by (apply bv_eq;vm_compute;reflexivity).
  eapply GzipFreadBufferExitAU.finish with (lo:=lo) (junk:=junk);try solve [eassumption|lia].
  intros restored. replace (wz top) with sp by (unfold top;now rewrite Z_to_bv_bv_unsigned).
  eapply next;eassumption.
Qed.
Theorem public : call_for (GzCallAU.gz_locale_pinA img loc) (GzipReadStaticCallAU.at_handle resv).
Proof.
  apply enter_read;[apply C.gzc_locpin_frameA;split;apply Z.leb_le;reflexivity|exact (GzipReadStaticCallAU.run_handle resv)].
Qed.
Theorem public_pinned : call_for (GzipRuntimePinAU.pin img loc) (GzipReadStaticCallAU.at_handle_pinned resv).
Proof.
  apply enter_read;[apply GzipRuntimePinAU.across_stack,LocPin0InstSAU.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity|
    exact (GzipReadStaticCallAU.run_pinned resv)].
Qed.
End ReadCall.
