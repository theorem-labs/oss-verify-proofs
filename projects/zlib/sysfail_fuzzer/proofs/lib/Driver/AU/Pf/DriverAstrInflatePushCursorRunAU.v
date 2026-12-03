(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushFlagCallAU DriverAstrInflatePushReadsAU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushReadsAU InflatePushCursorPrefixA
  InflatePushCursorAccessA InflatePushCursorLayoutA InflatePushLastStoreA DriverAstrInflatePushFlagCallAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel.
Import ListNotations.
Local Open Scope Z_scope.
Module Reads := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushReadsAU.
Module Call := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushFlagCallAU.
Module C := Reads.C.
Module Input := Reads.Input.
Module E := Input.E.
Section Run.
Context {rc:runConstT} (resv:list (Z*Z)).

Definition remaining : Prop := forall F FB R0 d0 m0 sv R d s m hw pv slot hn z ist inp outp bytes cap fl dc mx cx,
  C.ctx23 resv F FB sv -> Input.Zone.fpk (ac_L F) R0 R ->
  C.st23c LR HP AI F FB R dc s mx cx sv hw -> C.room23 d0 21 dc -> C.src23 dc cx slot hn z ist pv hw ->
  Input.buffers F mx inp outp bytes -> InflatePushModel.operands d=((cap,fl),dc) -> DriverRuntimeKitA.kit mx ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
  Call.next resv F FB sv R d0 mx cx slot hn pv inp outp bytes cap fl (wz (ac_sp F)) (wz FB)
    (wz (shadow_of FB)) (E.final F FB R0 d0 m0 sv).

Theorem through : remaining -> Reads.remaining resv.
Proof.
  intros next F FB R0 d0 m0 sv R d s m hw pv slot hn z ist inp outp bytes s8 fc raw cap fl dc mx cx ms
    ctx grow rounding draw (raw_range & capacity & cap_value)
    (b & byte_range & fl_value & ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->)
    spilled state room src buffers kit kept before.
  pose proof (Z.mod_pos_bound b 5 ltac:(lia)). assert (small:(fl<5)%N) by lia.
  pose proof state as (fp & opened & frame & fake).
  pose proof src as (_ & _ & valid_slot & _ & handle & pointer).
  assert (access:InflatePushCursorAccessA.ready R mx pv).
  { eapply (InflatePushCursorAccessA.stream (arm_ctxA F FB) R dc s mx cx slot ist z pv).
    - first [exact opened|apply DriverAstrRepAU.cells in opened as [ordinary _];exact ordinary].
    - exact valid_slot.
    - now rewrite handle.
    - exact pointer. }
  pose proof (proj1 access) as region.
  pose proof (InflatePushCursorAccessA.Block.ablk_lin _ _ region) as (_ & positive & atop & limit).
  pose proof (proj1 (proj2 (proj2 access))) as full_stream.
  pose proof ctx as ((align & floor & depth & height & ceiling & _ & _ & layout & _) & top & _).
  unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  pose proof fp as (stack_range & _ & image & _).
  pose proof opened as (la & lbl & err & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _).
  change (stk psegsAUS mx (ac_lo F) (ac_sp F)) in stack.
  destruct (stk_split psegsAUS mx (ac_lo F) (ac_s1 F) (ac_sp F) stack ltac:(lia)) as [_ upper].
  destruct (stk_split psegsAUS mx (ac_s1 F) (ac_s1 F+120) (ac_sp F) upper ltac:(lia)) as [local _].
  assert (frame_range:rng R (ac_s1 F) 120).
  { eapply ExecF.rng_sub;[exact stack_range| |];change (ac_lo (arm_ctxA F FB)) with (ac_lo F);
    change (ac_L (arm_ctxA F FB)) with (ac_L F);lia. }
  pose proof buffers as (_ & _ & _ & _ & _ & g_in & g_out & _).
  pose proof (@ATOP_lo rc);unfold ATOP_MIN in *.
  apply C.implMDA_prefix23. 
  eapply InflatePushCursorPrefixA.walk with (inp:=inp) (outp:=outp) (cap:=cap) ;
    first [exact access|exact mi|exact local|exact frame_range|exact image|exact g_in|exact g_out|exact (proj1 spilled)|lia|idtac].
  intros old y1 y2 y3 y4 y5 y6 y7 last saved_cap.
  eapply InflatePushLastStoreA.calculate with (cap:=cap) (fl:=fl);
    first [exact raw_range|exact cap_value|exact byte_range|exact fl_value|exact small|exact saved_cap|solve [eapply ExecF.rng_sub;[exact frame_range|lia|lia]]|idtac].
  intros call_arg call_tmp.
  eapply InflatePushLastStoreA.to_table with (old:=old) (cap:=cap) (fl:=fl);
    [exact positive|lia|exact small|lia|exact last|eapply ExecF.rng_sub;[exact full_stream|lia|lia]|].
  apply ExecF.evtF_done. rewrite <- InflatePushCursorLayoutA.with_avail_out.
  eapply Call.run;[exact ctx|exact room|exact state|exact src|exact buffers|exact draw|exact small|exact spilled|exact rounding|].
  eapply next;eassumption.
Qed.
End Run.
