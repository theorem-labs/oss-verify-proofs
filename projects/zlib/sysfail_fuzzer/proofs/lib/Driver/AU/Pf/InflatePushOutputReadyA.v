(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_ipushPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateParamsBufferA QueryAccessA
  InflatePushHeaderReadyA InflatePushSeparateA InflatePushInputReadyA InflatePushStageResultA
  InflatePushGuardA InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ZtRepA ZtRepLawsA LayoutA stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt A_irwStmt A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Import ListNotations.
Local Open Scope Z_scope.
Section Output.
Context {rc : runConstT}.

Definition ready F R (d : DS) m la lbl ha pv ist input n outp cap lo (sp : word) hp :=
  let hd := DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist) in
  exists junk, rw_cells psegsAUS m outp [CB (Z.to_nat cap) junk] /\
    0 <= cap < 2^31 /\ 0 < outp /\ AddrAUS.img_hi <= outp /\ (outp+cap <= lo \/ bv_unsigned sp <= outp) /\
    rng R outp cap /\ LayoutA.amem_rng outp cap /\
    (0 < cap -> LayoutA.amem_rng outp cap /\ A_infwStmt.in_blocksA ((ac_lb F++la)++lbl) outp cap /\
      A_irwStmt.slice_okIA R m outp cap) /\
    (forall a, outp <= a < outp+cap ->
      ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) lbl) (LibRepA.inf_blksA ist) a /\
      ~ (input-4 <= a < input+n) /\ (hp <> 0 -> ~ A_infwStmt.hfpA ha (is_head ist) hd a) /\ ~ A_hookStmt.hook_XA a) /\
    (cap = 0 -> ~ (pv < outp < pv+112) /\ ~ (input-4 < outp < input+n) /\
      ~ exists key blk, In key (LibRepA.inf_blksA ist) /\ LibRepA.bmapA (d_blocks d) lbl key = Some blk /\
        ab3_addr blk < outp < ab3_addr blk + ab3_size blk).

Theorem from_opened F R stage_d s m c la lbl err d ha slot z ist pv input n outp cap lo sp hp :
  A_minvA.MemInvAo LR HP AI F R stage_d s m c la lbl err ->
  LibRepFullA.librepFullAH ha m d (pws c) la lbl -> (slot < 16)%N ->
  h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist) -> nth (N.to_nat slot) (pws c) 0 = pv ->
  0 < input < 2^64 -> 0 < outp < 2^64 ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz input)] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] ->
  n <= 8192 -> 0 <= cap <= 16384 -> ATOP <= lo -> A_infwStmt.head_atA ha ist hp ->
  ready F R d m la lbl ha pv ist input n outp cap lo sp hp.
Proof.
  intros opened library small selected word ip op get_in get_out length capacity floor pointer.
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  destruct (DeflateParamsBufferA.buffer F R stage_d s m c la lbl err outp cap opened op get_out capacity)
    as (out & junk & tail & listed & cells & _ & image_lo & end_lo & extent).
  pose proof (DeflateParamsBufferA.apart F R stage_d s m c la lbl err outp out opened listed) as separate.
  assert (member : In (out,outp-16,16400) (ac_lb F++la++lbl)) by
    (apply in_or_app;right;apply in_or_app;left;now apply A_minvA.In_scr_tailA).
  pose proof (QueryAccessA.slice F R (psa_m s) m la lbl heap _ (A_minvA.In_LBa_l _ _ _ _ member)) as slice.
  change (A_irwStmt.slice_okIA R m (outp-16) 16400) in slice.
  destruct (slice outp 16384 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & window & grant & _).
  assert (memory : LayoutA.amem_rng outp cap).
  { pose proof (proj1 window) as area. change (LayoutA.amem_rng outp (16384+8)) in area.
    unfold LayoutA.amem_rng in *; lia. }
  destruct (InflatePushHeaderReadyA.input_tail F R (psa_m s) m la lbl heap stage_d input scratch get_in ltac:(lia))
    as (ib & ilisted).
  assert (imember : In (ib,input-16,8208) (ac_lb F++la++lbl)) by
    (apply in_or_app;right;apply in_or_app;left;now apply A_minvA.In_scr_tailA).
  pose proof (A_minvA.blkA_disjoint AI _ _ _ _ _ _ _ _ _ heap
    (A_minvA.In_LBa_l _ _ _ _ member) (A_minvA.In_LBa_l _ _ _ _ imember) ltac:(discriminate)) as in_order.
  change (outp-16+16400 <= input-16 \/ input-16+8208 <= outp-16) in in_order.
  pose proof library as (_ & [table slots] & _ & _ & _ & _ & hsize & _ & _ & invariant & _).
  pose proof (slots (N.to_nat slot) ltac:(lia)) as stream. unfold LibRepA.slot_repA in stream.
  rewrite word, <- KitFacts.nthN_nth, selected in stream. destruct stream as (_ & _ & (b & pay & address & bound) & _).
  pose proof (separate b (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (LibRepAP.pay_arenaA_sub _ _ pay)))))) as so.
  assert (blocks : forall a, outp <= a < outp+16384 ->
    ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) lbl) (LibRepA.inf_blksA ist) a).
  { intros a hit (key & blk & _ & mapped & in_blk).
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ mapped) as present.
    pose proof (separate blk (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror present))))). lia. }
  unfold ready. exists junk. split;[exact cells|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[left;lia|].
  split;[eapply ExecF.rng_sub;[exact grant|lia|lia]|]. split;[exact memory|]. split.
  - intros positive. split;[exact memory|]. split.
    + exists (out,outp-16,16400). rewrite <- app_assoc. split;[exact member|change (outp-16 <= outp /\ outp+cap <= outp-16+16400);lia].
    + intros p k low high pos. apply slice;lia.
  - split.
    + intros a hit. split;[unfold LibRepA.fp_strmA;lia|]. split;[apply blocks;lia|]. split;[lia|]. split.
      * intros nonnull (r & range & inside).
        assert (live : is_head ist <> 0).
        { intro zero. unfold A_infwStmt.head_atA in pointer. rewrite zero,Z.eqb_refl in pointer. contradiction. }
        pose proof invariant as (_ & _ & _ & ids & _).
        assert (e : In (nthN slot (d_h d) h_empty) (d_h d)) by (rewrite KitFacts.nthN_nth;apply nth_In;rewrite hsize;lia).
        destruct (ids _ _ _ e selected) as [dead|present]; [contradiction|].
        pose proof (A_ipushPA.hd_lookup_In20 _ _ present) as record.
        pose proof table as (_ & _ & all & _).
        destruct (ZtRepLawsA.head_rangeA_arena m la ha _ r a (proj1 (Forall_forall _ _) all _ record) range inside)
          as (blk & arena & in_blk).
        pose proof (separate blk (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl arena))))). lia.
      * apply InflatePushSeparateA.hook_outside. right. unfold ABase.AIMG_HI. lia.
    + intros zero. split;[lia|]. split;[lia|]. intros (key & blk & used & mapped & interior).
      apply (blocks outp ltac:(lia)). exists key, blk. split;[exact used|]. split;[exact mapped|lia].
Qed.

 
Theorem from_stage resv F FB dx cx mx sv hw slot hn z ist pv input outp s8 fr fc
    sx Rx bytes dy sy Ry msy cap fl dc lo sp :
  InflateCopyBodyA.ctx23 resv F FB sv -> InflateCopyBodyA.st23c LR HP AI F FB Rx dx sx mx cx sv hw ->
  InflateCopyBodyA.src23 dx cx slot hn z ist pv hw -> 0<input<2^64 -> 0<outp<2^64 ->
  rw_cells psegsAUS mx AddrAUS.d_sc_in [C8 (wz input)] ->
  rw_cells psegsAUS mx AddrAUS.d_sc_out [C8 (wz outp)] ->
  (exists la lbl err,
    stage_siteSA_stmt.stageA_post LR HP AI (arm_ctxA F FB) dx cx mx (ac_s1 F) input 8192 la lbl err
      (wz InflatePushGuardA.stage_return) (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz pv) (wz InflatePushGuardA.input_base)
      s8 (wz Guard.output_base) (wz SHB) (wz (V_A F)) fr fc sx Rx (bytes,dy) sy Ry msy) ->
  InflatePushModel.operands dy = ((cap,fl),dc) -> ATOP <= lo ->
  let G := arm_ctxA F FB in let m := ms_mem msy in
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] /\
  exists la lbl err cy ha hp,
    A_minvA.MemInvAo LR HP AI G Ry dy sy m cy la lbl err /\ LibRepFullA.librepFullAH ha m dc (pws cy) la lbl /\
    InflatePushHeaderReadyA.ready G Ry m la lbl dc ha pv ist input (zlength bytes) lo sp hp /\
    ready G Ry dc m la lbl ha pv ist input (zlength bytes) outp (Z.of_N cap) lo sp hp.
Proof.
  intros ctx old source ip op in_before out_before post draws floor G m.
  destruct (InflatePushInputReadyA.from_stage resv F FB dx cx mx sv hw pv input s8 fr fc
    sx Rx bytes dy sy Ry msy ctx old ip in_before post) as (in_after & _ & _ & _ & _ & _ & _ & image_lo & _).
  assert (out_after : rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)]).
  { destruct post as (la & lbl & err & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31
      & returned & cy & registers & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & frame & mono & _).
    unfold m. rewrite registers. destruct ctx as (context & stack & _). pose proof context as (_ & low & depth & _).
    assert (vm : AddrAUS.img_hi <= V_A F) by (unfold actx_okA in context; tauto).
    assert (static : AddrAUS.d_sc_out+8 <= AddrAUS.img_hi) by (apply Z.leb_le; reflexivity).
    eapply rw_cells_transport; [exact out_before|exact frame|exact mono|].
    change (disjoint_from (stage_siteSA_stmt.stageWA (arm_ctxA F FB) (ac_s1 F) input 8192) AddrAUS.d_sc_out 8).
    unfold stage_siteSA_stmt.stageWA,stage_siteSA_stmt.STAGE_DEPTH_A. change (V_A (arm_ctxA F FB)) with (V_A F).
    unfold ARM_STACK_A,SAU_DS_FRAME in depth,stack. cbn [disjoint_from].
    repeat split; first [exact I|left;lia|right;lia]. }
  split; [exact out_after|].
  destruct (InflatePushStageResultA.from_stage F FB dx cx mx hw pv slot hn z ist input s8 fr fc
    sx Rx bytes dy sy Ry msy cap fl dc source post draws)
    as (_ & length & _ & _ & _ & la & lbl & err & cy & ha & opened & _ & _ & selected & heap & _ & library & scratch).
  destruct selected as (_ & _ & small & _ & handle & word).
  assert (live : h_p (nthN slot (d_h dc) h_empty) = Some (ZO_inf z ist)) by now rewrite handle.
  rewrite KitFacts.nthN_nth in word.
  destruct (InflatePushHeaderReadyA.from_driver G Ry (psa_m sy) m la lbl heap dc (pws cy) ha slot z ist pv
    input (zlength bytes) lo sp library small live word scratch in_after ltac:(lia) length floor) as (hp & header).
  exists la,lbl,err,cy,ha,hp. split;[exact opened|]. split;[exact library|]. split;[exact header|].
  pose proof (InflatePushModel.after_input_equation resv slot hn z ist bytes dy sy) as equation.
  rewrite draws in equation. destruct equation as (_ & capacity & _).
  eapply from_opened; first [exact opened|exact library|exact small|exact live|exact word|exact ip|exact op|
    exact in_after|exact out_after|exact length|exact capacity|exact floor|exact (proj1 header)].
Qed.
End Output.
