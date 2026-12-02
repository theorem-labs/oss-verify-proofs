(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateCopyBodyA InflatePushKeepFrameA InflatePushKeepPayloadA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
Import ListNotations. Local Open Scope Z_scope.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateCopyBodyA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushKeepFrameA.
Module Move := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushKeepPayloadA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.

Lemma note_effects {rc:runConstT} F d c line m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r sx Rx ms :
  Note.note_postA LR HP AI F d c line m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r sx Rx ms ->
  snd r=Note.vnote_dA true line d /\ presFA AI F (winVA F) m (ms_mem ms) /\ Move.changes (Note.noteWA F sp) m (ms_mem ms).
Proof.
  intros (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & mx &
    -> & _ & result & _ & client & changes & mono & _). exact (conj result (conj client (conj changes mono))).
Qed.
Arguments note_effects {rc F d c line m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r sx Rx ms} _.
Section Caller.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (pv:Z) (resv:list (Z*Z)) (R:footprint) (m:mem).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let W:=Note.noteWA G sp.
Definition state Rx mx := Zone.fpk (ac_L F) R Rx /\ presFA AI G (winVA G) m mx /\
  Frame.saved F FB sv mx /\ Frame.complete F pv mx.

Lemma spill Rr mr mx :
  C.ctx23 resv F FB sv -> Frame.saved F FB sv m -> Frame.early F pv m ->
  Frame.above F m mr -> Zone.fpk (ac_L F) R Rr -> presFA AI G (winVA G) m mr ->
  munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushReportWalkA.writes sp) mr mx ->
  wmono psegsAS mr mx -> presFA AI G (winVA G) mr mx -> rw_cells psegsAS mx (sp+32) [C8 (wz (shadow_of (pv+32)))] -> rw_cells psegsAS mx (sp+48) [C8 (wz (shadow_of (pv+8)))] -> state Rr mx.
Proof.
  intros (_ & top & _ & len & _) saved early native grown before changed mono stored out_shadow in_shadow.
  split;[exact grown|]. split;[eapply C.presFA_trans23;eassumption|].
  eapply Frame.prepared;eassumption.
Qed.

Lemma advance Ra ma Rb mb :
  C.ctx23 resv F FB sv -> state Ra ma -> Zone.fpk (ac_L F) Ra Rb -> presFA AI G (winVA G) ma mb ->
  Move.changes W ma mb -> state Rb mb.
Proof.
  intros ctx (prior & client & saved & spills) growth writes [changed writable].
  pose proof ctx as (_ & top & _ & len & _).
  split;[eapply Zone.fpk_trans;eassumption|]. split;[eapply C.presFA_trans23;eassumption|].
  eapply Frame.transport;[exact top|exact len|eapply Frame.keep_above;eassumption|exact saved|exact spills].
Qed.
End Caller.
