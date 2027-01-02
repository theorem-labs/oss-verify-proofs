(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyBodyA InflatePushKeepFrameA InflatePushKeepPayloadA InflatePushKeepCarryA InflatePushKeepProgressA
  InflatePushReportEntryA InflatePushReportOutputA InflatePushCountersA InflatePushMessageA InflatePushHeaderDoneA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflatePushResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RihLinesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
Import ListNotations. Local Open Scope Z_scope.
Definition facts {rc:runConstT} (F:actxA) FB sv pv R m d0 dh Rh mh :=
  InflatePushKeepCarryA.state F FB sv pv R m Rh (ms_mem mh) /\
  mfSA 30 d0 dh /\ dinv dh /\ 0<zlength (d_prog dh) /\ d_alloc_n dh+15<2^31.

Section Reports.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (R:footprint) (m:mem)
  (d0 d:DS) (c:vmc) (slot:N) (hn:Z) (ist:inflate_state) (pv:Z) (input:list Z) (cap fl:N)
  (s0 s2 s3 s4_other s8_other s9_other s10_other s11_other:word).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let W:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.noteWA G sp.
Variables (st':inflate_state) (zr:ZRet) (hd':GzHeader.gz_header) (dr:DS) (Rr:footprint) (msr:machine_state).
Let final:=InflatePushResult.file dr slot hn (zr_strm zr) st' (is_head ist) hd'.
Variables (dn dout dc dm dh:DS) (sn sout sc sm sh:PStateA) (Rn Ro Rc Rm Rh:footprint)
  (mn mo mc mm mh:machine_state).


Theorem after_header :
  InflateCopyBodyA.ctx23 resv F FB sv -> InflateCopyBodyA.room23 d0 21 d -> InflatePushKeepFrameA.saved F FB sv m -> InflatePushKeepFrameA.early F pv m ->
  InflatePushKeepFrameA.above F m (ms_mem msr) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rr -> presFA AI G (winVA G) m (ms_mem msr) ->
  (exists blocks,dr=sd_alloc_n (sd_blocks d blocks) (d_alloc_n dr)) -> d_alloc_n d<=d_alloc_n dr<=d_alloc_n d+1 -> dinv final ->
  InflatePushReportEntryA.report_post F FB c slot hn ist pv input cap fl s0 s2 s3 s4_other s9_other st' zr hd' dr Rr msr (tt,dn) sn Rn mn ->
  InflatePushReportOutputA.report_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dn Rn mn (tt,dout) sout Ro mo ->
  InflatePushCountersA.counter_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dout Ro mo (tt,dc) sc Rc mc ->
  InflatePushMessageA.message_post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dc Rc mc (tt,dm) sm Rm mm ->
  InflatePushHeaderDoneA.post F FB c hn pv input cap fl s0 s2 s3 s4_other zr dm Rm mm (tt,dh) sh Rh mh -> facts F FB sv pv R m d0 dh Rh mh /\
  exists mx, InflatePushKeepPayloadA.changes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportWalkA.writes )
    (ms_mem msr) mx /\ InflatePushKeepPayloadA.changes W mx (ms_mem mh).
Proof.
  intros ctx (room & _ & start & _) saved early native grow client [blocks allocation] ticks valid
    (mx & changes & mono & _ &  stored & g1 & first) [g2 second] counted [g4 fourth] done.
  pose proof ctx as ((aligned & floor & depth & height & ceiling & _) & top & _).
  destruct (InflatePushKeepCarryA.note_effects first) as (status & p1 & c1).
  destruct (InflatePushKeepCarryA.note_effects second) as (output & p2 & c2).
  pose proof counted as (my & short & wm & before_count & g3 & third).
  destruct (InflatePushKeepCarryA.note_effects third) as (counter & p3 & _).
  destruct (InflatePushKeepCarryA.note_effects fourth) as (message & p4 & c4).
  pose proof (InflatePushKeepPayloadA.counter_changes F FB c hn pv input cap fl s0 s2 s3 s4_other zr dout Ro mo dc sc Rc mc
    ltac:(unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia) counted) as c3.
  destruct done as (last & _ & _ & header_changes & header_mono & _ & (g5 & p5 & _) & _).
  split.
  2: { exists mx;split;[exact (conj changes mono)|].
       eapply InflatePushKeepPayloadA.compose;[exact c1|]. eapply InflatePushKeepPayloadA.compose;[exact c2|]. eapply InflatePushKeepPayloadA.compose;[exact c3|].
       eapply InflatePushKeepPayloadA.compose;[exact c4|exact (conj header_changes header_mono)]. }
  unfold facts. split.
  - assert (begin:InflatePushKeepCarryA.state F FB sv pv R m Rr mx).
    { eapply (InflatePushKeepCarryA.spill F FB sv pv resv R m Rr (ms_mem msr) mx);eassumption. }
    eapply (InflatePushKeepCarryA.advance F FB sv pv resv R m Rm (ms_mem mm));[exact ctx| |exact g5|exact p5|exact (conj header_changes header_mono)].
    eapply (InflatePushKeepCarryA.advance F FB sv pv resv R m Rc (ms_mem mc));[exact ctx| |exact g4|exact p4|exact c4].
    eapply (InflatePushKeepCarryA.advance F FB sv pv resv R m Ro (ms_mem mo));[exact ctx| |exact g3|eapply InflateCopyBodyA.presFA_trans23;eassumption|exact c3].
    eapply (InflatePushKeepCarryA.advance F FB sv pv resv R m Rn (ms_mem mn));[exact ctx| |exact g2|exact p2|exact c2].
    eapply (InflatePushKeepCarryA.advance F FB sv pv resv R m Rr mx);eassumption.
  - destruct fourth as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & mem & _ & _ & _ & inv & _).
    assert (bounds:Forall (fun l=>zlength l<=239) (RihLinesS.rih_lines (d_t dm)) /\ zlength (RihLinesS.rih_lines (d_t dm))<=4)
      by (eapply InflatePushHeaderDoneA.line_bounds;exact inv). destruct bounds as [bounded count].
    eapply (InflatePushKeepProgressA.after_header d0 d dr blocks slot hn input cap fl zr st' (is_head ist) hd' dn dout dc dm dh);
      eassumption.
Qed.
End Reports.
