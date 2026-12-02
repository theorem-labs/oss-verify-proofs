(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrImageAU DriverAstrInflatePushCursorAU DriverAstrInflatePushInputAU DriverAstrInflatePushInvokeAU DriverAstrSerializationFrameAU GzipPrintfPreservationAU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushInputAU DriverAstrInflatePushInvokeAU
  InflatePushKeepFrameA InflatePushKeepPayloadA InflatePushKeepNativeA InflatePushKeepReportsA InflatePushStreamReadyA InflatePushReportEntryA InflatePushReportOutputA InflatePushCountersA InflatePushMessageA InflatePushHeaderDoneA DriverAstrInflatePushCursorAU InflatePushCursorFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
Import ListNotations.
Local Open Scope Z_scope.

Section Join.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R:footprint)
    (d0 dy d:DS) (s:PStateA) (m:mem) (c:vmc) (slot:N) (hn:Z) (z:zstrm) (ist:inflate_state)
    (pv inp outp:Z) (hw:word) (input:list Z) (cap fl:N).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F. Let count:=Z.of_N cap.
Let flush:=ZArmsGen.inf_flushes fl. Let hd:=DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist).
Let sh_in:=shadow_of (pv+8). Let sh_out:=shadow_of (pv+32).
Variables (s0 s2 s3 s4_other s8_other s9_other s10_other s11_other :word).
Let public_post la lbl ha err := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInvokeAU.post F FB R d s m c la lbl ha err slot hn ist pv inp outp input cap
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportWalkA.native_return (wz (ac_gp F)) s0 (wz sp) s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) s8_other s9_other s10_other s11_other.
Let note_post := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportEntryA.report_post F FB c slot hn ist pv input cap fl s0 s2 s3 s4_other s9_other.
Variable Q:Z*DS->PStateA->footprint->machine_state->Prop.

Definition after_status : Prop :=
  forall la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI G R d s m c la lbl err ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) la lbl ->
    public_post la lbl ha err (((st',zr),hd'),dr) sr Rr msr ->
    note_post st' zr hd' dr Rr msr (tt,dn) sn Rn msn ->
    implMDA Rn (InflatePushModel.after_note resv zr dn) sn Q msn.

 
Definition rest_of_output (zr:ZRet) : DS -> Monad.M PStateA (Z*DS) :=
  ltac:(let body := eval unfold InflatePushModel.after_note in (InflatePushModel.after_note resv zr) in
        let body := eval cbv zeta in body in lazymatch body with bindD _ ?k => exact (k tt) end).

Definition output_continuation (tail:inflate_state->ZRet->DS->footprint->DS->PStateA->footprint->machine_state->Prop) : Prop :=
  forall la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI G R d s m c la lbl err ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) la lbl ->
    public_post la lbl ha err (((st',zr),hd'),dr) sr Rr msr ->
    note_post st' zr hd' dr Rr msr (tt,dn) sn Rn msn ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportOutputA.report_post F FB c hn pv input cap fl
      s0 s2 s3 s4_other zr dn Rn msn (tt,dout) sout Ro mso ->
    tail st' zr dn Rn dout sout Ro mso.

Definition after_output := output_continuation (fun _ zr _ _ dout sout Ro mso=>implMDA Ro (rest_of_output zr dout) sout Q mso).

Let W:=InflatePushReportOutputA.Note.noteWA G sp.
Local Definition report_context (st':inflate_state) (zr:ZRet) (dn:DS) Rn live budget := fpA F Rn /\
  h_p (nthN slot (d_h dn) h_empty)=Some (ZO_inf (zr_strm zr) st') /\ d_out_bytes dn+budget<2^63 /\ InflatePushReportOutputA.payload W (ms_mem live) outp (zr_output zr).

Local Theorem output_ready : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.room23 d0 21 d -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F m inp outp input ->
  InflatePushModel.operands dy=((cap,fl),d) -> s9_other=wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.output_base ->
  output_continuation (fun st' zr dn Rn dout sout Ro mso=>report_context st' zr dn Rn mso ARM_OUT_MAX ->
    implMDA Ro (rest_of_output zr dout) sout Q mso) -> after_status.
Proof.
  intros ctx room fp (_ & _ & small & _ & handle & pointer) (_ & op & _ & _ & _ & _ & out_cell & _) draw base next.
  pose proof (InflatePushModel.after_input_equation resv slot hn z ist input dy s) as relation.
  rewrite draw in relation. destruct relation as (_ & cap_bound & _).
  assert (selected:h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist)) by now rewrite handle.
  intros la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn opened library returned note.
  pose proof returned as ((hp & native) & native_frame & valid & (nl & filed & represented)).
    pose proof (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) opened) as [ordinary _].
    apply DriverAstrSerializationFrameAU.opened in filed as [filed retained].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportOutputA.after_note_with_payload F FB sv resv d0 d s m c la lbl ha err
      slot hn z ist pv inp outp input cap fl s0 s2 s3 s4_other s9_other R st' zr hd' dr sr Rr msr dn sn Rn msn ARM_OUT_MAX nl hp
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportWalkA.native_return (wz (ac_gp F)) (wz RATP_A)
      s0 (wz sp) s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) s8_other s9_other s10_other s11_other
      ltac:(unfold ARM_OUT_MAX,ARM_NOTES_MAX;lia) ctx room fp ltac:(eassumption) op out_cell (proj2 cap_bound) small selected pointer library native ltac:(eassumption) base note)
    as (data & frame & filed_slot & space & report).
  unfold InflatePushModel.after_note. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.implMDA_bindD23.
  - exact report.
  - intros [] dout sout Ro mso emitted. apply (next la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn
      dout sout Ro mso opened library returned note emitted).
    split;[exact frame|]. split;[exact filed_slot|]. split;[exact space|].
    assert (moved:InflatePushKeepPayloadA.changes W (ms_mem msn) (ms_mem mso)) by (eapply InflatePushKeepPayloadA.note_changes;exact (proj2 emitted)).
    destruct moved as [changes writes].
    eapply InflatePushReportOutputA.payload_keep;eassumption.
Qed.

Definition output ctx room fp src buffers draw base (next:after_output) : after_status :=
  output_ready ctx room fp src buffers draw base
    (fun la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso opened library returned note emitted _ =>
      next la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso opened library returned note emitted).

Definition rest_of_counters (zr:ZRet) : DS -> Monad.M PStateA (Z*DS) :=
  ltac:(let body := eval unfold rest_of_output in (rest_of_output zr) in
        let body := eval cbv beta iota zeta in body in lazymatch body with bindD _ ?k => exact (k tt) end).

Definition counter_continuation (tail:inflate_state->ZRet->DS->footprint->DS->PStateA->footprint->machine_state->Prop) :=
  output_continuation (fun st' zr _ _ dout _ Ro mso=>forall dc sc Rc mc,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCountersA.counter_post F FB c hn pv input cap fl
      s0 s2 s3 s4_other zr dout Ro mso (tt,dc) sc Rc mc -> tail st' zr dout Ro dc sc Rc mc).

Definition after_counters := counter_continuation (fun _ zr _ _ dc sc Rc mc=>implMDA Rc (rest_of_counters zr dc) sc Q mc).

Local Theorem counters_ready : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.room23 d0 21 d -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F m inp outp input ->
  InflatePushModel.operands dy=((cap,fl),d) -> s9_other=wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.output_base -> 
  counter_continuation (fun st' zr dout Ro dc sc Rc mc=>report_context st' zr dout Ro mc (ARM_OUT_MAX-239) ->
    implMDA Rc (rest_of_counters zr dc) sc Q mc) -> after_status.
Proof.
  intros ctx room fp src buffers draw base  next. apply (output_ready ctx room fp src buffers draw base).
  intros la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso opened library returned note emitted
    (frame & filed & space & data).
  pose proof src as (_ & _ & small & _ & handle & pointer).
  pose proof emitted as original. 
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCountersA.after_output_ready F FB sv resv c slot hn pv
      input cap fl s0 s2 s3 s4_other zr st' dn Rn msn dout sout Ro mso ctx frame small pointer filed
      ltac:(unfold ARM_OUT_MAX,ARM_NOTES_MAX in space;lia) emitted) as (frame' & filed' & volume & run_counters).
  assert (remaining:d_out_bytes dout+(ARM_OUT_MAX-239)<2^63) by lia.
  unfold rest_of_output. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.implMDA_bindD23.
  - exact run_counters.
  - intros [] dc sc Rc mc counted. apply (next la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso
      opened library returned note original dc sc Rc mc counted).
    split;[exact frame'|]. split;[exact filed'|]. split;[exact remaining|].
    pose proof ctx as ((_ & _ & depth & _) & top & _).
    assert (floor:ac_lo F<=sp-16) by (unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia).
    destruct (InflatePushKeepPayloadA.counter_changes F FB c hn pv input cap fl s0 s2 s3 s4_other zr dout Ro mso dc sc Rc mc floor counted)
      as [changes writes]. eapply InflatePushReportOutputA.payload_keep;eassumption.
Qed.

Definition counters ctx room fp src buffers draw base  (next:after_counters) : after_status :=
  counters_ready ctx room fp src buffers draw base 
    (fun la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso opened library returned note emitted
      dc sc Rc mc counted _ => next la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso
      opened library returned note emitted dc sc Rc mc counted).

Definition rest_of_message (zr:ZRet) : DS -> Monad.M PStateA (Z*DS) :=
  ltac:(let body := eval unfold rest_of_counters in (rest_of_counters zr) in
        let body := eval cbv beta iota zeta in body in lazymatch body with bindD _ ?k => exact (k tt) end).

Definition message_continuation (tail:inflate_state->ZRet->DS->footprint->DS->PStateA->footprint->machine_state->
    DS->PStateA->footprint->machine_state->Prop) :=
  counter_continuation (fun st' zr dout Ro dc sc Rc mc=>forall dm sm Rm mm,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushMessageA.message_post F FB c hn pv input cap fl
    s0 s2 s3 s4_other zr dc Rc mc (tt,dm) sm Rm mm -> tail st' zr dout Ro dc sc Rc mc dm sm Rm mm).

Definition after_message := message_continuation (fun _ zr _ _ _ _ _ _ dm sm Rm mm=>implMDA Rm (rest_of_message zr dm) sm Q mm).

Local Theorem message_ready : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.room23 d0 21 d -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F m inp outp input ->
  InflatePushModel.operands dy=((cap,fl),d) -> s9_other=wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.output_base -> 
  message_continuation (fun st' zr dout Ro _ _ _ _ dm sm Rm mm=>report_context st' zr dout Ro mm (ARM_OUT_MAX-239) ->
    implMDA Rm (rest_of_message zr dm) sm Q mm) -> after_status.
Proof.
  intros ctx room fp src buffers draw base  next.
  apply (counters_ready ctx room fp src buffers draw base ).
  intros la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso opened library returned note emitted
    dc sc Rc mc counted (frame & selected & budget & data).
  destruct src as (_ & _ & small & _ & _ & pointer).
  unfold rest_of_counters. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.implMDA_bindD23.
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushMessageA.after_counters F FB sv resv c slot hn pv
      input cap fl s0 s2 s3 s4_other zr st' dout Ro mso dc sc Rc mc ctx frame small pointer selected
      ltac:(unfold ARM_OUT_MAX,ARM_NOTES_MAX in budget;lia) counted).
  - intros [] dm sm Rm mm reported. apply (next la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso
      opened library returned note emitted dc sc Rc mc counted dm sm Rm mm reported).
    split;[exact frame|]. split;[exact selected|]. split;[exact budget|].
    assert (moved:InflatePushKeepPayloadA.changes W (ms_mem mc) (ms_mem mm)) by (eapply InflatePushKeepPayloadA.note_changes;exact (proj2 reported)).
    destruct moved as [changes writes]. eapply InflatePushReportOutputA.payload_keep;eassumption.
Qed.

Definition message ctx room fp src buffers draw base  (next:after_message) : after_status :=
  message_ready ctx room fp src buffers draw base 
    (fun la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso opened library returned note emitted
      dc sc Rc mc counted dm sm Rm mm reported _=>next la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso
      opened library returned note emitted dc sc Rc mc counted dm sm Rm mm reported).

Definition rest_of_header (zr:ZRet) : DS -> Monad.M PStateA (Z*DS) :=
  ltac:(let body := eval unfold rest_of_message in (rest_of_message zr) in
        let body := eval cbv beta iota zeta in body in lazymatch body with bindD _ ?k => exact (k tt) end).

Definition after_header := message_continuation (fun st' zr _ _ _ _ _ _ dm _ Rm mm=>forall dh sh Rh mh,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderDoneA.post F FB c hn pv input cap fl
    s0 s2 s3 s4_other zr dm Rm mm (tt,dh) sh Rh mh ->
  report_context st' zr dh Rh mh (ARM_OUT_MAX-7*239) -> implMDA Rh (rest_of_header zr dh) sh Q mh).

Theorem header : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.room23 d0 21 d -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F m inp outp input ->
  InflatePushModel.operands dy=((cap,fl),d) -> s9_other=wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.output_base ->  after_header -> after_status.
Proof.
  intros ctx room fp src buffers draw base  next.
  apply (message_ready ctx room fp src buffers draw base ).
  intros la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso opened library returned note emitted
    dc sc Rc mc counted dm sm Rm mm reported (frame & selected & budget & data).
  destruct ctx as (context & top & fake & _).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderDoneA.after_counted_ready F FB c hn pv input cap fl
    s0 s2 s3 s4_other zr dc Rc mc dm sm Rm mm dout Ro mso sc context top fake frame
    ltac:(unfold ARM_OUT_MAX,ARM_NOTES_MAX in budget;lia) counted reported) as (handles & volume & run_header).
  unfold rest_of_message. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.implMDA_bindD23.
  - exact run_header.
  - intros [] dh sh Rh mh finished.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderDoneA.effects F FB c hn pv input cap fl
      s0 s2 s3 s4_other zr dc Rc mc dm sm Rm mm dh sh Rh mh reported finished) as (footprint & kept & used).
    apply (next la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso opened library returned note emitted
      dc sc Rc mc counted dm sm Rm mm reported dh sh Rh mh finished).
    split;[exact footprint|]. split;[now rewrite kept,handles|]. split;[lia|].
    destruct finished as (_ & _ & _ & changes & writes & _). eapply InflatePushReportOutputA.payload_keep;eassumption.
Qed.

Definition at_keep := forall st' zr dm Rm mm dh sh Rh mh,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderDoneA.post F FB c hn pv input cap fl
    s0 s2 s3 s4_other zr dm Rm mm (tt,dh) sh Rh mh ->
  report_context st' zr dh Rh mh (ARM_OUT_MAX-7*239) ->
  InflatePushKeepReportsA.facts F FB sv pv R m d0 dh Rh mh -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KeepDefsSAU.astr_okSAU (ms_mem mh) -> -2^31<=zr_rc zr<2^31 ->
  implMDA Rh (rest_of_header zr dh) sh Q mh.

Theorem keep_from_header :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.room23 d0 21 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F m inp outp input ->
  InflatePushModel.operands dy=((cap,fl),d) ->
  InflatePushKeepFrameA.saved F FB sv m -> InflatePushKeepFrameA.early F pv m -> at_keep -> after_header.
Proof.
  intros ctx room (_ & _ & small & _ & handle & pointer) (_ & op & _ & _ & _ & _ & out_cell & _) draw saved early next.
  pose proof (InflatePushModel.after_input_equation resv slot hn z ist input dy s) as bounds.
  rewrite draw in bounds. destruct bounds as (_ & capacity & _).
  assert (selected:h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist)) by now rewrite handle.
  intros la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn dout sout Ro mso opened library returned note emitted
    dc sc Rc mc counted dm sm Rm mm reported dh sh Rh mh finished payload.
  pose proof returned as ((hp & native) & native_frame & valid & (nl & filed & represented)).
    pose proof (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) opened) as [ordinary _].
    apply DriverAstrSerializationFrameAU.opened in filed as [filed retained].
  destruct (InflatePushKeepNativeA.effects F FB sv resv R d s m c la lbl ha err slot z ist pv inp outp count hp input
    st' zr hd' dr sr Rr msr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ctx ltac:(eassumption) library small selected pointer op out_cell ltac:(unfold count;lia) native)
    as (above & grew & signed & blocks & ticks).
  destruct (InflatePushKeepReportsA.after_header F FB sv resv R m d0 d c slot hn ist pv input cap fl s0 s2 s3 s4_other s9_other
    st' zr hd' dr Rr msr dn dout dc dm dh sn sout sc sm sh Rn Ro Rc Rm Rh msn mso mc mm mh
    ctx room saved early above grew native_frame blocks ticks valid note emitted counted reported finished) as [resources writes].
  destruct writes as (mx & [spill writable] & [reported_bytes reported_writable]).
  assert (saved_string:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KeepDefsSAU.astr_okSAU mx).
  { eapply DriverAstrImageAU.preserved;[exact spill|exact writable|exact I|exact retained]. }
  pose proof (GzipPrintfPreservationAU.after_note F FB mx (ms_mem mh) (proj1 ctx) reported_bytes reported_writable saved_string) as final_string.
  exact (next st' zr dm Rm mm dh sh Rh mh finished payload resources final_string signed).
Qed.

Definition at_inflate t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :=
  MS (mkR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportWalkA.native_return (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz sp)
        (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) s8_other s9_other s10_other s11_other
        t3 t4 t5 t6) fr (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.A_INFLATE) fc None m (seg_rom psegsAUS).

Theorem run t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.room23 d0 21 d -> fpA F R -> MemInvAc LR HP AI G R d s m c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F m inp outp input ->
  InflatePushModel.operands dy=((cap,fl),d) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportEntryA.saved F hn pv input cap s8_other m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.zi_cursorsA m pv inp (zlength input) outp count -> frm0 fc -> after_status ->
  implMDA R (bindD (InflatePushModel.public_call resv z ist input cap fl hd)
    (InflatePushModel.filed_report resv slot hn ist input cap fl) d) s Q
    (at_inflate t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  unfold at_inflate.
  intros ctx room fp (la & lbl & err & opened) src buffers draw saved cursors rounding next.
  pose proof opened as (_ & _ & _ & _ & scratch & heap & [(ha & library) _] & _).
  pose proof src as (_ & _ & small & _ & handle & pointer).
  destruct buffers as (ip & op & _ & _ & _ & in_cell & out_cell & size & values & contents).
  pose proof ctx as (context & _). pose proof context as (_ & floor & _).
  assert (lo:ATOP<=ac_lo G) by (change (ATOP<=ac_lo F);lia).
  pose proof (InflatePushStreamReadyA.from_driver G R d s m c la lbl ha slot z ist hn pv inp (zlength input)
    (ac_lo G) (wz sp) heap library lo small handle pointer scratch in_cell ltac:(lia) size) as (_ & aligned & _).
  assert (obj:h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist)) by now rewrite handle.
  pose proof (InflatePushModel.after_input_equation resv slot hn z ist input dy s) as operands.
  rewrite draw in operands. destruct operands as (_ & bounded & flag & _).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.implMDA_bindD23.
  - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInvokeAU.call resv F FB sv R d0 d d s m c la lbl ha err slot hn z ist pv inp outp hw input cap fl
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportWalkA.native_return (wz (ac_gp F)) t0 t1 t2 s0 (wz sp) a2 a3 a4 a5 a6 a7 s2 s3 s4_other (wz flush)
        (wz pv) (wz (pv+32)) s8_other s9_other s10_other s11_other t3 t4 t5 t6 fr fc);
      first [eassumption | reflexivity | exact (proj2 (proj2 (proj2 room))) | lia | vm_compute;easy].
  - intros [[st' zr] hd'] dr sr Rr msr returned.
    pose proof returned as ((hp & native) & native_frame & valid & (nl & filed & represented)).
    pose proof (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) opened) as [ordinary _].
    apply DriverAstrSerializationFrameAU.opened in filed as [filed retained].
    cbn [InflatePushModel.filed_report]. unfold InflatePushModel.report.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.implMDA_bindD23.
    + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportEntryA.from_public F FB sv resv d0 dy d s m c la lbl ha err slot hn z ist pv inp outp input cap fl
        s0 s2 s3 s4_other s8_other s9_other s10_other s11_other R st' zr hd' dr sr Rr msr nl hp);eassumption.
    + intros [] dn sn Rn msn note. apply (next la lbl ha err st' zr hd' dr sr Rr msr dn sn Rn msn opened library returned note).
Qed.
Local Theorem from_stores_ready before ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.room23 d0 21 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.st23c LR HP AI F FB R d s before c sv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F before inp outp input ->
  sp<=ceiling<=ac_sp F -> munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushCursorAU.writes F pv ceiling) before m ->
  wmono psegsAUS before m -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m pv [C8 (wz inp);C4 (wz (zlength input))] ->
  rw_cells psegsAUS m (pv+24) [C8 (wz outp);C4 (wz count)] ->
  InflatePushModel.operands dy=((cap,fl),d) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportEntryA.saved F hn pv input cap s8_other m ->
  frm0 fc -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F m inp outp input ->
    presFA AI G (winArmSAU F FB) before m -> after_status) ->
  implMDA R (bindD (InflatePushModel.public_call resv z ist input cap fl hd)
    (InflatePushModel.filed_report resv slot hn ist input cap fl) d) s Q
    (at_inflate t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros ctx room (fp & opened & _) selected buffers limit changes mono valid input_cells output_cells draw saved rounding next.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushCursorAU.restore resv F FB sv R d s before m c slot hn z ist
    pv inp outp hw input count ceiling ctx opened (proj2 (proj2 (proj2 room))) selected buffers limit changes mono valid input_cells output_cells)
    as (current & staged & narrow & cursors).
  assert (kept:presFA AI G (winArmSAU F FB) before m).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken;[exact narrow|intros a p;now right]. }
  exact (run t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx room fp current selected staged draw saved cursors rounding (next staged kept)).
Qed.

Definition from_stores before ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx room state src buffers limit writes mono valid input_fields output_fields draw saved rounding
    (next:presFA AI G (winArmSAU F FB) before m -> after_status) :=
  from_stores_ready before ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx room state src buffers
    limit writes mono valid input_fields output_fields draw saved rounding (fun _ kept=>next kept).

Definition from_stores_through_output before ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx room state src buffers limit writes mono valid input_fields output_fields draw saved rounding base
    (next:presFA AI G (winArmSAU F FB) before m -> after_output) :=
  from_stores_ready before ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx room state src buffers
    limit writes mono valid input_fields output_fields draw saved rounding
    (fun staged kept=>output ctx room (proj1 state) src staged draw base (next kept)).

Local Theorem from_writes_ready before fs ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.room23 d0 21 d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.st23c LR HP AI F FB R d s before c sv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F before inp outp input ->
  sp<=ceiling<=ac_sp F -> Forall (fun f=>cell_wf (snd f)) fs ->
  incl (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.cursor_fields pv inp (zlength input) outp count) fs ->
  (forall f,In f fs ->
    In f (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.cursor_fields pv inp (zlength input) outp count) \/
    sp<=fst f /\ fst f+Z.of_nat (csize (snd f))<=ceiling) ->
  m=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.write_fields fs before ->
  InflatePushModel.operands dy=((cap,fl),d) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportEntryA.saved F hn pv input cap s8_other m ->
  frm0 fc -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.buffers F m inp outp input ->
    presFA AI G (winArmSAU F FB) before m -> after_status) ->
  implMDA R (bindD (InflatePushModel.public_call resv z ist input cap fl hd)
    (InflatePushModel.filed_report resv slot hn ist input cap fl) d) s Q
    (at_inflate t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
  intros ctx room state selected buffers limit fits complete layout machine draw saved rounding next.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushCursorAU.effects resv F FB sv R d s before c slot hn z ist
    pv inp outp hw input count ceiling fs ctx (proj1 (proj2 state)) selected limit fits complete layout)
    as (writes & mono & valid & input_fields & output_fields).
  rewrite <-machine in writes,mono,valid,input_fields,output_fields.
  exact (from_stores_ready before ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx room state selected buffers
    limit writes mono valid input_fields output_fields draw saved rounding next).
Qed.

Definition from_writes_through_output before fs ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx room state src buffers limit fits complete layout machine draw saved rounding base
    (next:presFA AI G (winArmSAU F FB) before m -> after_output) :=
  from_writes_ready before fs ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx room state src buffers
    limit fits complete layout machine draw saved rounding
    (fun staged kept=>output ctx room (proj1 state) src staged draw base (next kept)).

Definition from_writes_through_counters before fs ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx room state src buffers limit fits complete layout machine draw saved rounding base 
    (next:presFA AI G (winArmSAU F FB) before m -> after_counters) :=
  from_writes_ready before fs ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx room state src buffers
    limit fits complete layout machine draw saved rounding
    (fun staged kept=>counters ctx room (proj1 state) src staged draw base  (next kept)).

Definition from_writes_through_message before fs ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx room state src buffers limit fits complete layout machine draw saved rounding base 
    (next:presFA AI G (winArmSAU F FB) before m -> after_message) :=
  from_writes_ready before fs ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx room state src buffers
    limit fits complete layout machine draw saved rounding
    (fun staged kept=>message ctx room (proj1 state) src staged draw base  (next kept)).
Definition from_writes_through_header before fs ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx room state src buffers limit fits complete layout machine draw saved rounding base 
    (next:presFA AI G (winArmSAU F FB) before m -> after_header) :=
  from_writes_ready before fs ceiling t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx room state src buffers
    limit fits complete layout machine draw saved rounding
    (fun staged kept=>header ctx room (proj1 state) src staged draw base  (next kept)).
End Join.
