(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require UncompressBuffersA InflatePushGuardA InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA BlkFactsKA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
Import ListNotations.
Local Open Scope Z_scope.
Module Site := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.

Section Input.
Context {rc : runConstT}.

Definition ready F R m la lbl input n :=
  bytes_at psegsAUS m (input-4) (Stdio.to_bytes [0;0;0;0]) /\
  AddrAUS.img_hi <= input-4 /\ input+8192 <= ATOP /\
  (exists p, In (p,input-16,8208) la) /\
  LayoutA.amem_rng (input-4) (n+4) /\
  A_infwStmt.in_blocksA ((ac_lb F ++ la) ++ lbl) (input-4) (n+4) /\
  A_irwStmt.slice_okIA R m (input-4) (n+4).

Theorem from_opened F R d s m c la lbl err input n :
  A_minvA.MemInvAo LR HP AI F R d s m c la lbl err ->
  0 < input < 2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz input)] ->
  0 <= n <= 8192 -> ready F R m la lbl input n.
Proof.
  intros (_ & _ & _ & chain & scratch & heap & _) range cell length.
  destruct scratch as (_ & _ & _ & _ & tail & p1 & p2 & p3 & p4 & a & a2 & a3 & a4
                       & j1 & j2 & j3 & layout & cin & _).
  assert (listed : In (p1,a,8208) la) by (rewrite layout; apply in_or_app; right; cbn; tauto).
  assert (full : In (p1,a,8208) (ac_lb F ++ la ++ lbl))
    by (apply in_or_app; right; apply in_or_app; now left).
  destruct (A_minvA.blkA_range AI _ _ _ F la lbl m _ heap full) as (block & _).
  change (Block.ablk a (a+8208)) in block.
  destruct (Block.ablk_lin _ _ block) as (image & low & top & high). unfold Block.AIMG_HI in image.
  pose proof (f_equal bv_unsigned (UncompressBuffersA.pointer_agrees _ _ _ _ cell cin)) as pointer.
  rewrite !MState.unsigned_lit in pointer by lia. subst input.
  destruct (UncompressBuffersA.chain_header _ _ _ _ _ _ _ chain listed) as (next & header).
  unfold ready. split; [exact (UncompressBuffersA.input_prefix _ _ _ header)|].
  split; [lia|]. split; [lia|].
  split; [exists p1; now replace (a+16-16) with a by lia|].
  pose proof (A_minvA.In_LBa_l F la lbl _ full) as member.
  assert (slice : A_irwStmt.slice_okIA R m (a+16-4) (n+4)).
  { intros address count begin finish positive.
    apply (BlkFactsKA.blk_factsK AI _ _ _ _ m p1 a 8208 address count heap member); lia. }
  split.
  - destruct (slice (a+16-4) (n+4) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & window & _).
    pose proof (proj1 window) as enough.
    change (LayoutA.amem_rng (a+16-4) (n+4+8)) in enough. unfold LayoutA.amem_rng in enough |- *. lia.
  - split; [|exact slice]. exists (p1,a,8208). split; [apply in_or_app; left; apply in_or_app; now right|].
    change (a <= a+16-4 /\ a+16-4+(n+4) <= a+8208). lia.
Qed.

Theorem from_stage resv F FB dx cx mx sv hw pv input s8 fr fc sx Rx bytes dy sy Ry msy :
  C.ctx23 resv F FB sv -> C.st23c LR HP AI F FB Rx dx sx mx cx sv hw ->
  0 < input < 2^64 -> rw_cells psegsAUS mx AddrAUS.d_sc_in [C8 (wz input)] ->
  (exists la lbl err,
    Site.stageA_post LR HP AI (arm_ctxA F FB) dx cx mx (ac_s1 F) input 8192 la lbl err
      (wz Guard.stage_return) (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz pv) (wz Guard.input_base)
      s8 (wz Guard.output_base) (wz SHB) (wz (V_A F)) fr fc sx Rx (bytes,dy) sy Ry msy) ->
  let m := ms_mem msy in
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz input)] /\
  exists la lbl err cy, A_minvA.MemInvAo LR HP AI (arm_ctxA F FB) Ry dy sy m cy la lbl err /\
    ready (arm_ctxA F FB) Ry m la lbl input (zlength bytes).
Proof.
  intros (ctx & sp & _) (_ & inv & _) range cell (la & lbl & err & post) m.
  destruct (proj1 (A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv) as (old & libs & error & before).
  destruct (from_opened _ _ _ _ _ _ _ _ _ input 0 before range cell ltac:(lia)) as (_ & floor & top & _).
  destruct post as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31
    & returned & cy & regs & _ & _ & opened & _ & _ & _ & _ & _ & size & _ & _ & frame & mono & _).
  assert (memory : m = returned) by (unfold m; now rewrite regs). rewrite memory.
  assert (kept : rw_cells psegsAUS returned AddrAUS.d_sc_in [C8 (wz input)]).
  { pose proof ctx as (_ & low & depth & _).
    assert (vm : AddrAUS.img_hi <= V_A F) by (unfold actx_okA in ctx; tauto).
    assert (static : AddrAUS.d_sc_in+8 <= AddrAUS.img_hi) by (apply Z.leb_le; reflexivity).
    eapply rw_cells_transport; [exact cell|exact frame|exact mono|].
    change (disjoint_from (Site.stageWA (arm_ctxA F FB) (ac_s1 F) input 8192) AddrAUS.d_sc_in 8).
    unfold Site.stageWA,Site.STAGE_DEPTH_A. change (V_A (arm_ctxA F FB)) with (V_A F).
    unfold ARM_STACK_A,SAU_DS_FRAME in depth,sp. cbn [disjoint_from]. repeat split; first [exact I|left;lia|right;lia]. }
  split; [exact kept|]. exists la,lbl,err,cy. split; [exact opened|].
  apply (from_opened _ _ _ _ _ _ _ _ _ _ _ opened range kept).
  split; [unfold zlength; lia|exact size].
Qed.
End Input.
