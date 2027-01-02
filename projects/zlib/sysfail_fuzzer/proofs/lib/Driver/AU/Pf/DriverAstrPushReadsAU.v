(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushFlushAU DriverAstrPushStageAU DriverAstrPushArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushModel DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BoundedRunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vop_libA.
Import ListNotations. Local Open Scope Z_scope.
Module Flush := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushFlushAU.
Module Capacity := Flush.Capacity.
Module Input := Capacity.Input.
Module C := Input.C.
Section Operands.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Lemma sequence d : PushModel.operands d =
  let '(cap,di):=BoundedRunA.boundedDA 16384 d in let '(fl,dc):=DeflateNewModel.choice 7 di in ((cap,fl),dc).
Proof.
  unfold PushModel.operands,BoundedRunA.boundedDA,A_vop_libA.u16DSA.
  change A_vop_libA.u8DSA with DeflateNewModel.draw.
  destruct (DeflateNewModel.draw d) as (lo & d1). destruct (DeflateNewModel.draw d1) as (hi & di).
  destruct (DeflateNewModel.choice 7 di);reflexivity.
Qed.
Local Lemma pure_result {A} R (action:M PStateA A) s Q ms result :
  action s=mret result s -> implMDA R action s Q ms -> evtFA psegsAUS R (Q result s R) ms.
Proof.
  intros pure proof. change (implS psegsAUS R (action s) (ITreeAU2.epostF (fun p rr=>Q (fst p) (snd p) rr)) ms) in proof.
  rewrite pure in proof. exact proof.
Qed.
Definition remaining := forall F FB R0 d0 m0 sv slot hn z ds pv input output R d s bytes s8 fc
  raw cap fl dc mx cx ms,
  B.ctx13 resv F FB sv -> Input.Zone.fpk (ac_L F) R0 R -> frm0 fc ->
  PushModel.public_result d slot hn z ds bytes -> PushModel.operands d=((cap,fl),dc) -> Capacity.relation raw cap ->
  Flush.ready F FB pv bytes  s8 fc fl dc mx ms -> Flush.spills F cap mx ->
  B.st13c LR HP AI F FB R dc s mx cx sv (wz hn) -> B.room13 d0 21 dc -> B.src13 dc cx slot hn z ds pv (wz hn) ->
  Input.buffers F mx input output bytes -> DriverRuntimeKitA.kit mx ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 mx ->
  implMDA R (PushModel.after_operands resv slot hn z ds bytes cap fl dc) s (DriverAstrPushArmAU.returned F FB R0 d0 m0 sv) ms.

Theorem through : remaining -> DriverAstrPushStageAU.read_capacity resv.
Proof.
  intros next. apply DriverAstrPushStageAU.use_model.
  intros F FB R0 d0 m0 sv slot hn z ds pv input output R d s m c bytes
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 fr fc
    ctx kit grown state room kept src frm ip op cin cout data typed size facts.
  destruct (proj1 (proj2 state)) as (la & lbl & er & opened).
  destruct (Input.input_geometry resv F FB R d s m c sv la lbl er input ctx opened ip cin) as (img & low & apart).
  assert (buffers:Input.buffers F m input output bytes) by
    exact (conj ip (conj op (conj img (conj low (conj apart (conj cin (conj cout (conj size (conj typed data))))))))).
  assert (kit':DriverRuntimeKitA.kit m) by (eapply DriverDispatchA.exit_kit_keep;[exact kit|exact kept|eapply C.minvc_glob23;exact (proj1 (proj2 state))]).
  pose proof (Capacity.read resv F FB R d0 d s m c sv (wz hn) slot hn z ds pv input output bytes
    s8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc ctx state room kit' src buffers) as first.
  apply (pure_result _ _ _ _ _ _ (BoundedRunA.dsl_bounded_evalSA DslZlib.SC_OUT d s)) in first.
  change DslZlib.SC_OUT with 16384%N in first. destruct (BoundedRunA.boundedDA 16384 d) as (cap & di) eqn:bnd.
  destruct (DeflateNewModel.choice 7 di) as (fl & dc) eqn:draw.
  assert (model:PushModel.operands d=((cap,fl),dc)) by (rewrite sequence,bnd,draw;reflexivity).
  apply C.implMDA_prefix23. eapply ExecF.evtF_cut;[exact first|].
  intros ms1 (_ & _ & raw & m1 & c1 & value & returned & state1 & room1 & kit1 & source1 & buffers1 & kept1).
  pose proof (Flush.read resv F FB R d0 di s sv (wz hn) slot hn z ds pv input output bytes raw cap
    s8 fc m1 c1 ms1 ctx state1 room1 source1 buffers1 kit1 value returned) as second.
  assert (choice:dsl_choice 7 di s=mret (fl,dc) s).
  { change (dsl_choice 7 di s=mret (fst (fl,dc),snd (fl,dc)) s). rewrite <-draw.
    unfold dsl_choice,dsl_u8,DeflateNewModel.choice,DeflateNewModel.draw,bindD,pureD,retD,mbind,mret.
    destruct (d_fe di<=?d_pc di);reflexivity. }
  apply (pure_result _ _ _ _ _ _ choice) in second. eapply ExecF.evtF_cut;[exact second|].
  intros ms (_ & _ & mx & cx & ready & saved & state2 & room2 & source2 & buffers2 & kept2 & kit2).
  apply ExecF.evtF_done.
  lazymatch goal with |- implMDA _ ?action _ ?q _ =>
    change (implS psegsAUS R (action s) (ITreeAU2.epostF (fun p rr=>q (fst p) (snd p) rr)) ms)
  end. rewrite (PushModel.resume resv slot hn z ds bytes d cap fl dc s model).
  eapply (next F FB R0 d0 m0 sv slot hn z ds pv input output R d s bytes s8 fc raw cap fl dc mx cx ms);try eassumption.
  eapply C.presFA_trans23;[exact kept|eapply C.presFA_trans23;[exact kept1|exact kept2]].
Qed.
End Operands.
