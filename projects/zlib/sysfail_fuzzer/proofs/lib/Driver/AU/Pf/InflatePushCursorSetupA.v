(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushCursorFrameA InflatePushStreamReadyA
  InflatePushInputA CoreCallsAU SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA ArmFrameKitSA LibRepAP A_minvA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require AU_A20_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Section Setup.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R:footprint)
  (d:DS) (s:PStateA) (m mx:mem) (c:vmc) (slot:N) (hn:Z) (z:zstrm) (ist:inflate_state)
  (pv inp outp:Z) (hw:word) (input:list Z) (cap ceiling:Z).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Definition writes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.writes pv ++ [(sp,ceiling)].

Theorem restore :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv -> MemInvAc LR HP AI G R d s m c -> dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushInputA.buffers F m inp outp input -> sp<=ceiling<=ac_sp F -> munch writes m mx -> wmono psegsAUS m mx ->
  mem_inv psegsAUS mx -> rw_cells psegsAUS mx pv [C8 (wz inp);C4 (wz (zlength input))] ->
  rw_cells psegsAUS mx (pv+24) [C8 (wz outp);C4 (wz cap)] ->
  MemInvAc LR HP AI G R d s mx c /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushInputA.buffers F mx inp outp input /\
  presFA AI G (winVA G) m mx /\
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.zi_cursorsA mx pv inp (zlength input) outp cap.
Proof.
  intros (ctx & top & block & _) (la & lbl & err & opened) valid (_ & _ & small & _ & handle & pointer)
    (ip & op & image & extent & separate & in_cell & out_cell & size & values & contents) limit changes mono final_ok in_pair out_pair.
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx block)) as site.
  pose proof opened as (_ & _ & _ & _ & scratch & heap & (ha & library) & _ & _ & _ & _ & _ & _ & _ & _ & _ & memory & _).
  pose proof ctx as (_ & floor & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  assert (floor_sp:ATOP<=ac_lo G /\ ac_lo F<=sp) by (unfold G,sp;change (ATOP<=ac_lo F /\ ac_lo F<=ac_s1 F);lia).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushStreamReadyA.from_driver G R d s m c la lbl ha slot z ist hn pv inp
    (zlength input) (ac_lo G) (wz sp) heap library (proj1 floor_sp) small handle pointer scratch in_cell ltac:(lia) size)
    as (_ & _ & (b & member & base & hi) & _).
  rewrite <-app_assoc in member.
  pose proof (proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ G la lbl m b heap member))) as below.
  assert (low:pv+112<=sp) by (change (ATOP<=ac_lo F /\ ac_lo F<=sp) in floor_sp;lia).
  destruct (AU_A20_proof.munch_split20 psegsAUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.writes pv)
    [(sp,ceiling)] m mx changes mono memory final_ok) as (mid & low_writes & stack_writes & reverse_stack & low_mono & stack_mono & mid_ok).
  assert (fields:forall a cs,a+Z.of_nat (cells_size cs)<=sp -> rw_cells psegsAUS mx a cs -> rw_cells psegsAUS mid a cs).
  { intros a cs upper cells. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA;[exact cells|].
    intros x bound in_cells. apply reverse_stack;rewrite Mem.wa_unsigned by exact bound;cbn [outside];intuition lia. }
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.restore G R d s m mid c la lbl err ha slot z ist hn pv inp outp input cap site opened valid library small
    handle pointer ltac:(lia) size in_cell out_cell contents low_writes low_mono mid_ok
    (fields pv [C8 (wz inp);C4 (wz (zlength input))] ltac:(change (pv+12<=sp);lia) in_pair)
    (fields (pv+24) [C8 (wz outp);C4 (wz cap)] ltac:(change (pv+24+12<=sp);lia) out_pair))
    as (half & rep & kept_low & in_mid & out_mid & bytes_mid & _).
  pose proof half as (vat & rel & wf & _).
  pose proof (SAU_A16_sites.v_below16 F (actx_okA_site F ctx)) as vm_below.
  assert (vat_final:VAT psegsAUS mx (V_A F) c).
  { eapply rw_cells_transport;[exact vat|exact stack_writes|exact stack_mono|]. rewrite vcells_size.
    cbn [disjoint_from];change ((V_A F+VSIZE<=sp \/ ceiling<=V_A F) /\ True);unfold VSIZE,SAU_V_SIZE in *;intuition lia. }
  assert (stack_region:munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes_to F 0 ceiling) mid mx).
  { eapply munch_weaken;[|exact stack_writes]. intros x outside_writes;cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes_to outside] in *;intuition lia. }
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_region LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_frame)
    ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell]) ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell]) F FB R d d s mid mx c c
    0 ceiling la lbl err ctx top block half ltac:(lia) limit vat_final rel wf eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    eq_refl eq_refl eq_refl eq_refl eq_refl stack_region stack_mono final_ok) as (final_open & _ & _ & kept_stack).
  assert (static:forall a word,a+8<=AddrAUS.img_hi -> rw_cells psegsAUS mid a [C8 word] -> rw_cells psegsAUS mx a [C8 word]).
  { intros a w upper cell;eapply rw_cells_transport;[exact cell|exact stack_writes|exact stack_mono|].
    cbn [cells_size csize disjoint_from];intuition lia. }
  split;[now exists la,lbl,err|]. split.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushInputA.buffers. split;[exact ip|]. split;[exact op|]. split;[exact image|]. split;[exact extent|]. split;[exact separate|].
    split;[eapply static;[vm_compute;easy|exact in_mid]|]. split;[eapply static;[vm_compute;easy|exact out_mid]|].
    split;[exact size|]. split;[exact values|]. eapply bytes_at_transport;[exact bytes_mid|exact stack_writes|].
    unfold to_bytes;rewrite length_map;cbn [disjoint_from];change ((inp+zlength input<=sp \/ ceiling<=inp) /\ True);intuition lia.
  - split;[|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.fields mx pv inp (zlength input) outp cap in_pair out_pair)].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.presFA_trans23;[exact kept_low|exact kept_stack].
Qed.
Theorem writable_from_driver fs :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  MemInvAc LR HP AI G R d s m c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  sp<=ceiling<=ac_sp F -> Forall (fun f=>cell_wf (snd f)) fs ->
  (forall f,In f fs ->
    In f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.cursor_fields pv inp (zlength input) outp cap) \/
    sp<=fst f /\ fst f+Z.of_nat (csize (snd f))<=ceiling) ->
  pv+36<=sp /\ Forall (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.writable m) fs /\ mem_inv psegsAUS m.
Proof.
  intros (ctx & top & _) (la & lbl & err & opened) (_ & _ & small & _ & handle & ptr) limit fits layout.
  pose proof opened as (_ & _ & _ & _ & _ & heap & (ha & library) & _ & _ & _ & _ & _ & _ & _ & _ & _ & valid & stack & _).
  pose proof library as (_ & [_ slots] & _). specialize (slots (N.to_nat slot) ltac:(lia)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in slots;rewrite <-!nthN_nth,handle,ptr in slots.
  destruct slots as (_ & _ & (b & pay & base & hi) & (ist0 & seq & rec & win & hdr & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & (_ & _ & stream_writable) & _)).
  assert (listed:In b (ac_lb G++la++lbl)).
  { apply in_or_app;right;apply in_or_app;left. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_lib_arenaA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.pay_arenaA_sub;exact pay. }
  pose proof (proj2 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ G la lbl m b heap listed))) as ceiling_block.
  pose proof ctx as (_ & floor & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  assert (stack_lo:ac_lo F<=sp) by (unfold sp;lia).
  split;[lia|]. split;[|exact valid].
  apply Forall_forall. intros f member. split;[apply (proj1 (Forall_forall _ _) fits);exact member|].
  destruct (layout f member) as [cursor|bounds].
  - destruct cursor as [<-|[<-|[<-|[<-|[]]]]];cbn [fst snd csize].
    all: eapply InitMem.wr_at_sub;[exact stream_writable|lia|lia].
  - destruct f as [a v]. cbn [fst snd] in *. destruct stack as (low & high & access).
    change (0<=ac_lo F) in low;change (ac_sp F<=2^64) in high.
    split;[lia|]. split;[lia|]. intros i inside;apply (proj1 (access (a+i) ltac:(change (ac_lo F<=a+i<ac_sp F);lia))).
Qed.

Theorem effects fs :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  MemInvAc LR HP AI G R d s m c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  sp<=ceiling<=ac_sp F -> Forall (fun f=>cell_wf (snd f)) fs ->
  incl (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.cursor_fields pv inp (zlength input) outp cap) fs ->
  (forall f,In f fs ->
    In f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.cursor_fields pv inp (zlength input) outp cap) \/
    sp<=fst f /\ fst f+Z.of_nat (csize (snd f))<=ceiling) ->
  let dst:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.write_fields fs m in
  munch writes m dst /\ wmono psegsAUS m dst /\ mem_inv psegsAUS dst /\
  rw_cells psegsAUS dst pv [C8 (wz inp);C4 (wz (zlength input))] /\
  rw_cells psegsAUS dst (pv+24) [C8 (wz outp);C4 (wz cap)].
Proof.
  intros ctx opened src limit fits complete layout.
  destruct (writable_from_driver fs ctx opened src limit fits layout) as (below & writable & valid).
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.mixed fs m pv inp (zlength input) outp cap sp ceiling
    below complete layout writable valid).
Qed.
End Setup.
