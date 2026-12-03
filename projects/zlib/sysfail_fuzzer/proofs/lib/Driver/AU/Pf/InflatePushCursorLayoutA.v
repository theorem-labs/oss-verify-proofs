(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushCursorFrameA InflatePushCursorSetupA
  InflatePushReportEntryA InflatePushGuardA InflatePushFlushTableA InflateCopyBodyA InflatePushFlushA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation Store := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.write_fields.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushFlushTableA.

Section Layout.
Context {rc:runConstT} (F:actxA) (pv inp outp:Z) (bytes:list Z) (cap:N).
Let sp:=ac_s1 F. Let count:=Z.of_N cap. Let size:=zlength bytes.
Definition writes : list (Z*cell) := [(pv,C8 (wz inp));(sp+72,C8 (wz (shadow_of (pv+8))));(pv+8,C4 (wz size));
    (sp+24,C8 (wz size));(sp+32,C8 (wz (shadow_of (pv+24))));(sp+40,C8 (wz (shadow_of pv)));
    (sp+48,C8 (wz (pv+24)));(pv+24,C8 (wz outp));(sp+64,C8 (wz (shadow_of (pv+32))));
    (sp+56,C8 (wz (pv+8)));(pv+32,C4 (wz count))].
Definition prefix := removelast writes.
Lemma with_avail_out m : Store writes m = write_to_mem (Store prefix m) (wa (pv+32)) (cbytes (C4 (wz count))).
Proof. reflexivity. Qed.
Let cursors:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.cursor_fields pv inp size outp count.

Local Ltac cases member :=
  repeat match type of member with _ \/ _ => destruct member as [<-|member] | False => contradiction end.
Lemma fits : Forall (fun f=>cell_wf (snd f)) writes.
Proof. repeat constructor. Qed.
Lemma complete : incl cursors writes.
Proof. intros f member. cbn [cursors OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.cursor_fields In] in member.
  cases member;cbn [writes In];tauto. Qed.
Lemma layout f : In f writes -> In f cursors \/ sp<=fst f /\ fst f+Z.of_nat (csize (snd f))<=sp+88.
Proof. intro member;cbn [writes In] in member. cases member;
  first [left;cbn [cursors OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.cursor_fields In];tauto
        |right;cbn [fst snd csize];lia]. Qed.

Context (FB:Z) (sv:list word) (resv:list (Z*Z)) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
    (slot fl:N) (hn:Z) (z:zstrm) (ist:inflate_state) (hw:word).
Let dst:=Store writes m.

Local Ltac capture trace :=
  match goal with |- rw_cells _ _ ?address [?value] =>
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.stored writes m dst (address,value) trace);
    [first [right;assumption|left;cbn [writes In];tauto]
    |intros f member;cbn [writes In] in member;cases member;
     first [now left|right;cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.window fst snd csize];lia]]
  end.
Theorem saved :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.st23c LR HP AI F FB R d s m c sv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  (fl<5)%N -> InflatePushFlushA.spills F cap m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportEntryA.saved F hn pv bytes cap (wz (Table.element fl)) dst /\ wz Guard.output_base=wz Guard.output_base.
Proof.
  intros ctx (_ & opened & (_ & handle) & _) src bound spilled.
  pose proof (proj1 (proj2 src)) as hw_eq. rewrite hw_eq in handle.
  pose proof (proj1 (proj2 ctx)) as top. unfold SAU_DS_FRAME in top.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorSetupA.writable_from_driver resv F FB sv R d s m c
    slot hn z ist pv inp outp hw bytes count (sp+88) writes ctx opened src ltac:(unfold sp;lia) fits layout)
    as (below & writable & valid).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.execute writes m writable valid)) as trace.
  fold dst in trace. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportEntryA.saved.
  destruct spilled as (old_cap & old_vm). split;[|reflexivity].
  split;[capture trace|]. split;[capture trace|]. split;[|split;[|split;[|split]];capture trace].
  unfold Table.element,Table.table;rewrite MState.unsigned_lit;lia.
Qed.
End Layout.
