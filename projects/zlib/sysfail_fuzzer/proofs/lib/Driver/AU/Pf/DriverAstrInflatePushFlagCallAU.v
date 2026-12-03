(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushCursorAU DriverAstrInflatePushFlushAU DriverAstrInflatePushInputAU DriverAstrInflatePushReportJoinAU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyBodyA InflatePushCursorLayoutA
  DriverAstrInflatePushCursorAU InflatePushCursorFrameA InflatePushFlushTableA InflatePushFlagLoadA
  DriverAstrInflatePushReportJoinAU InflatePushKeepFrameA DriverAstrInflatePushInputAU DriverAstrInflatePushFlushAU InflatePushGuardA DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel.
Import ListNotations.
Local Open Scope Z_scope.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module Table := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushFlushTableA.
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R:footprint)
  (d0 dy d:DS) (s:PStateA) (m:mem) (c:vmc) (slot:N) (hn:Z) (z:zstrm) (ist:inflate_state)
  (pv inp outp:Z) (hw:word) (bytes:list Z) (cap fl:N) (s0 s2 s3 s5:word).
Let sp:=ac_s1 F. Let vm:=V_A F. Let s4:=wz FB. Let elem:=Table.element fl.
Let seq:=InflatePushCursorLayoutA.writes F pv inp outp bytes cap.
Let dst:=InflatePushCursorFrameA.write_fields seq m.
Let G:=arm_ctxA F FB.
Variable Q:Z*DS->PStateA->footprint->machine_state->Prop.

Definition next := presFA AI G (winVA G) m dst ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushReportJoinAU.at_keep resv F FB sv R d0 dst c slot hn pv outp bytes
    cap fl s0 s2 s3 s4 Q.

Theorem run (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) fr fc :
  InflateCopyBodyA.ctx23 resv F FB sv -> InflateCopyBodyA.room23 d0 21 d ->
  InflateCopyBodyA.st23c LR HP AI F FB R d s m c sv hw -> InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F m inp outp bytes ->
  InflatePushModel.operands dy=((cap,fl),d) -> (fl<5)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushFlushAU.spills F cap m -> frm0 fc -> next ->
  implMDA R (bindD (InflatePushModel.public_call resv z ist bytes cap fl (DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist)))
    (InflatePushModel.filed_report resv slot hn ist bytes cap fl) d) s Q
    (InflatePushFlagLoadA.at_table F dst pv fl s0 s2 s3 s4 s5 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros ctx room state src buffers draw small spilled rounding later.
  destruct (InflatePushCursorLayoutA.saved F pv inp outp bytes cap FB sv resv R d s m c slot fl hn z ist hw
    ctx ltac:(first [exact state|destruct state as (fp' & strong & rest);apply DriverAstrRepAU.cells in strong as [ordinary _];exact (conj fp' (conj ordinary rest))]) src small spilled) as (saved & base).
  pose proof (proj1 state) as fp. pose proof (proj1 (proj2 state)) as opened.
  pose proof (proj1 (proj2 ctx)) as top;unfold SAU_DS_FRAME in top.
  assert (limit:sp<=sp+88<=ac_sp F) by (unfold sp;lia).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushCursorAU.effects resv F FB sv R d s m c slot hn z ist pv inp outp hw
    bytes (Z.of_N cap) (sp+88) seq ctx opened src limit (InflatePushCursorLayoutA.fits _ _ _ _ _ _)
    (InflatePushCursorLayoutA.complete _ _ _ _ _ _) (InflatePushCursorLayoutA.layout _ _ _ _ _ _))
    as (changed & mono & valid & input_cursor & output_cursor).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushCursorAU.restore resv F FB sv R d s m dst c slot hn z ist pv inp outp hw bytes
    (Z.of_N cap) (sp+88) ctx opened (proj2 (proj2 (proj2 room))) src buffers limit changed mono valid input_cursor output_cursor)
    as (current & staged & kept & cursor).
  apply InflateCopyBodyA.implMDA_prefix23. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushFlagLoadA.enter
    F R _ dst pv fl s0 s2 s3 s4 s5 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc small).
  - eapply Table.selected;[exact small|exact fp|exact valid|].
    exact (InflateCopyBodyA.minvc_glob23 LR HP AI G R d s dst c current).
  - intro x12. apply ExecF.evtF_done. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushReportJoinAU.run;
      [exact ctx|exact room|exact fp|exact current|exact src|exact staged|exact draw|exact saved|exact cursor|exact rounding|].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepFrameA.at_call
      resv F FB sv R d s m c slot hn z ist pv inp outp hw bytes cap ctx ltac:(first [exact state|destruct state as (fp' & strong & rest);apply DriverAstrRepAU.cells in strong as [ordinary _];exact (conj fp' (conj ordinary rest))]) src) as [frame early].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushReportJoinAU.header;
      first [exact ctx|exact room|exact fp|exact src|exact staged|exact draw|exact base|reflexivity|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushReportJoinAU.keep_from_header;first [eassumption|exact (later kept)]].
Qed.
End Call.
