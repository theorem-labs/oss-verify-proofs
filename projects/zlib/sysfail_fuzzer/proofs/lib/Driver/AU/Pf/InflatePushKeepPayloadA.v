(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushCountersA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS.
Import ListNotations.
Local Open Scope Z_scope.
Module Counters := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCountersA.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.

Definition changes W m mx := munch W m mx /\ wmono psegsAUS m mx.
Lemma compose W m1 m2 m3 : changes W m1 m2 -> changes W m2 m3 -> changes W m1 m3.
Proof. intros [a b] [c d];split;[eapply munch_trans|eapply wmono_trans];eassumption. Qed.

Lemma note_changes {rc:runConstT} F d c line m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r sx R ms :
  Note.note_postA LR HP AI F d c line m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r sx R ms ->
  changes (Note.noteWA F sp) m (ms_mem ms).
Proof.
  intros (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & mx &
    -> & _ & _ & _ & _ & altered & mono & _). exact (conj altered mono).
Qed.

Section Reports.
Context {rc:runConstT} (F:actxA) (FB:Z) (c:vmc) (hn pv:Z) (input:list Z) (cap fl:N) (s0 s2 s3 s4_other:word)
  (zr:ZRet) (dout:DS) (Ro:footprint) (mso:machine_state)
  (dc:DS) (sc:PStateA) (Rc:footprint) (mc:machine_state).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Let W:=Note.noteWA G sp.
Theorem counter_changes :
  ac_lo F<=sp-16 ->
  Counters.counter_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dout Ro mso (tt,dc) sc Rc mc ->
  changes W (ms_mem mso) (ms_mem mc).
Proof.
  intros floor (mx & spill & w & _ & _ & counted).
  eapply compose with (m2:=mx).
  - split;[|exact w]. eapply munch_weaken;[|exact spill]. intros x away.
    unfold W,Note.noteWA in away;cbn [outside] in *. change (ac_lo G) with (ac_lo F) in away;intuition lia.
  - eapply note_changes;exact counted.
Qed.
End Reports.
