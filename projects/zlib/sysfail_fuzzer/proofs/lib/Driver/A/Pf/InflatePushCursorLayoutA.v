(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflatePushCursorFrameA InflatePushCursorSetupA
  InflatePushReportEntryA InflatePushGuardA InflatePushFlushTableA InflateCopyBodyA HeaderFrameA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation Store := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorFrameA.write_fields.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushGuardA.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushFlushTableA.

Section Layout.
Context {rc:runConstT} (F:actxA) (pv inp outp:Z) (bytes:list Z) (cap:N).
Let sp:=ac_s1 F. Let count:=Z.of_N cap. Let size:=zlength bytes.
Definition writes : list (Z*cell) := [(pv,C8 (wz inp));(pv+8,C4 (wz size));(sp+24,C8 (wz size));(pv+24,C8 (wz outp));
    (sp+40,C8 (wz (shadow_of (pv+24))));(sp+56,C8 (wz (shadow_of pv)));(sp+64,C8 (wz (pv+24)));
    (sp+80,C8 (wz (pv+8)));(sp+72,C8 (wz Guard.output_base));(pv+32,C4 (wz count))].
Definition prefix := removelast writes.
Lemma with_avail_out m : Store writes m = write_to_mem (Store prefix m) (wa (pv+32)) (cbytes (C4 (wz count))).
Proof. reflexivity. Qed.
Let cursors:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorFrameA.cursor_fields pv inp size outp count.

Local Ltac cases member :=
  repeat match type of member with _ \/ _ => destruct member as [<-|member] | False => contradiction end.
Lemma fits : Forall (fun f=>cell_wf (snd f)) writes.
Proof. repeat constructor. Qed.
Lemma complete : incl cursors writes.
Proof. intros f member. cbn [cursors OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorFrameA.cursor_fields In] in member.
  cases member;cbn [writes In];tauto. Qed.
Lemma layout f : In f writes -> In f cursors \/ sp<=fst f /\ fst f+Z.of_nat (csize (snd f))<=sp+88.
Proof. intro member;cbn [writes In] in member. cases member;
  first [left;cbn [cursors OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorFrameA.cursor_fields In];tauto
        |right;cbn [fst snd csize];lia]. Qed.

Context (FB:Z) (sv:list word) (resv:list (Z*Z)) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
    (slot fl:N) (hn:Z) (z:zstrm) (ist:inflate_state) (hw:word).
Let dst:=Store writes m.

Local Ltac capture trace :=
  match goal with |- rw_cells _ _ ?address [?value] =>
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorFrameA.stored writes m dst (address,value) trace);
    [first [right;assumption|left;cbn [writes In];tauto]
    |intros f member;cbn [writes In] in member;cases member;
     first [now left|right;cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorFrameA.window fst snd csize];lia]]
  end.
Theorem saved :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateCopyBodyA.st23c LR HP AI F FB R d s m c sv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  (fl<5)%N -> True ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushReportEntryA.saved F hn bytes dst /\ rw_cells psegsAS dst (sp+72) [C8 (wz Guard.output_base)].
Proof.
  intros ctx (_ & opened & (_ & handle) & _) src bound spilled.
  pose proof (proj1 (proj2 src)) as hw_eq. rewrite hw_eq in handle.
  pose proof (proj1 (proj2 ctx)) as top. unfold SA_DS_FRAME in top.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorSetupA.writable_from_driver resv F FB sv R d s m c
    slot hn z ist pv inp outp hw bytes count (sp+88) writes ctx opened src ltac:(unfold sp;lia) fits layout)
    as (below & writable & valid).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorFrameA.execute writes m writable valid)) as trace.
  fold dst in trace. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushReportEntryA.saved.
  destruct (HeaderFrameA.word_slot F FB R d s m c 32 (proj1 ctx) (proj1 (proj2 ctx)) opened ltac:(lia)) as [x oldx].
  destruct (HeaderFrameA.word_slot F FB R d s m c 48 (proj1 ctx) (proj1 (proj2 ctx)) opened ltac:(lia)) as [y oldy].
  split;[split;[|split;[|exists x,y;split]]|];capture trace.
Qed.
End Layout.
