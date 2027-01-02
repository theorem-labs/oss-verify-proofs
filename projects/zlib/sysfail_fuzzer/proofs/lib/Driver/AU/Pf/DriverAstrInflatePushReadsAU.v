(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushFlushAU DriverAstrOperationsAU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushFlushAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseSiteA DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel InflatePushOperandModel DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BoundedRunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
Import ListNotations.
Open Scope Z_scope.
Module Flush := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushFlushAU.
Module Capacity := Flush.Capacity.
Module Input := Capacity.Input.
Module C := Input.C.
Module E := Input.E.
Module Guard := Input.Guard.

Section Reads.
Context {rc:runConstT}.
Variable resv:list (Z*Z).

Local Lemma pure_result {A} R (action:M PStateA A) s Q ms result :
  action s=mret result s -> implMDA R action s Q ms -> evtFA psegsAUS R (Q result s R) ms.
Proof.
  intros pure proof.
  change (implS psegsAUS R (action s) (ITreeAU2.epostF (fun p rr => Q (fst p) (snd p) rr)) ms) in proof.
  rewrite pure in proof. exact proof.
Qed.
Definition remaining : Prop :=
  forall F FB R0 d0 m0 sv R d s m hw pv slot hn z ist input output bytes s8 fc
    raw cap fl dc mx cx ms,
    C.ctx23 resv F FB sv -> Input.Zone.fpk (ac_L F) R0 R -> frm0 fc ->
    InflatePushModel.operands d=((cap,fl),dc) -> Capacity.relation raw cap ->
    Flush.ready F FB pv bytes  s8 fc fl dc mx ms -> Flush.spills F cap mx ->
    C.st23c LR HP AI F FB R dc s mx cx sv hw -> C.room23 d0 21 dc -> C.src23 dc cx slot hn z ist pv hw ->
    Input.buffers F mx input output bytes -> DriverRuntimeKitA.kit mx ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
    implMDA R (bindD (InflatePushModel.public_call resv z ist bytes cap fl
       (DslZlib.hd_lookup (zt_heads (d_t dc)) (is_head ist)))
       (InflatePushModel.filed_report resv slot hn ist bytes cap fl) dc) s (E.final F FB R0 d0 m0 sv) ms.

Lemma through : remaining -> Input.operands resv.
Proof.
  intros next F FB R0 d0 m0 sv R d s m c hw pv slot hn z ist input output bytes
    s8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ctx grow state keep room round kit src buffers.
  pose proof (Capacity.read resv F FB R d0 d s m c sv hw slot hn z ist pv input output bytes
    s8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx state room kit src buffers) as first.
  apply (pure_result _ _ _ _ _ _ (BoundedRunA.dsl_bounded_evalSA DslZlib.SC_OUT d s)) in first.
  change DslZlib.SC_OUT with 16384%N in first.
  destruct (BoundedRunA.boundedDA 16384 d) as (cap & di) eqn:bnd.
  destruct (DeflateNewModel.choice 5 di) as (fl & dc) eqn:draw.
  assert (model : InflatePushModel.operands d=((cap,fl),dc)).
  { rewrite InflatePushOperandModel.sequence,bnd,draw;reflexivity. }
  pose proof (InflatePushModel.after_input_equation resv slot hn z ist bytes d s) as equation.
  rewrite model in equation. destruct equation as (cursor & _ & _ & call).
  apply C.implMDA_prefix23.
  eapply ExecF.evtF_cut;[exact first|].
  intros ms1 (_ & _ & raw & m1 & c1 & value & returned & state1 & room1 & kit1 & source1 & buffers1 & kept1).
  pose proof (Flush.read resv F FB R d0 di s sv hw slot hn z ist pv input output bytes raw cap
    s8 fc m1 c1 ms1 ctx state1 room1 source1 buffers1 kit1 value returned) as second.
  assert (choice : dsl_choice 5 di s=mret (fl,dc) s).
  { change (dsl_choice 5 di s=mret (fst (fl,dc),snd (fl,dc)) s).
    rewrite <-draw. unfold dsl_choice,dsl_u8,DeflateNewModel.choice,DeflateNewModel.draw,bindD,pureD,retD,mbind,mret.
    destruct (d_fe di<=?d_pc di);reflexivity. }
  apply (pure_result _ _ _ _ _ _ choice) in second.
  eapply ExecF.evtF_cut;[exact second|].
  intros ms (_ & _ & mx & cx & ready & saved & state2 & room2 & source2 & buffers2 & kept2 & kit2).
  apply ExecF.evtF_done.
  unfold Input.S.after_stage.
  lazymatch goal with |- implMDA _ ?action _ ?q _ =>
   change (implS psegsAUS R (action s) (ITreeAU2.epostF (fun p rr => q (fst p) (snd p) rr)) ms)
  end. rewrite call.
  assert (table : d_t dc=d_t d) by (rewrite cursor;reflexivity).
  rewrite <-table. eapply (next F FB R0 d0 m0 sv R d s m hw pv slot hn z ist input output bytes s8 fc
    raw cap fl dc mx cx ms);try eassumption.
  eapply C.presFA_trans23;[exact kept1|exact kept2].
Qed.

Theorem operation : DriverCloseSiteA.close_spec resv -> remaining -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrOperationsAU.operation resv 20%N.
Proof. intros close tail. apply Input.operation;[exact close|exact (through tail)]. Qed.
End Reads.
