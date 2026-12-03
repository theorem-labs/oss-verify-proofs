(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushReadsAU DriverAstrPushPrepareAU PushCursorPrefixA PushFlagA DriverAstrPushArmAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushModel.
Import ListNotations. Local Open Scope Z_scope.
Module Reads := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushReadsAU.
Module Prep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushPrepareAU.
Module Flag := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushFlagA.
Module Prefix := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushCursorPrefixA.
Module Layout := Prep.Layout.
Module Frame := Layout.Frame.
Module Access := Prep.Access.
Module C := Reads.C.
Module Input := Reads.Input.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition remaining := forall F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy d s m c bytes cap fl
  t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 fr fc y2 y3 y4,
 let fs:=Layout.writes F pv inp outp bytes cap in let dst:=Frame.write_fields fs m in
 B.ctx13 resv F FB sv -> Input.Zone.fpk (ac_L F) R0 R -> frm0 fc -> PushModel.public_result dy slot hn z ds bytes ->
 PushModel.operands dy=((cap,fl),d) -> B.st13c LR HP AI F FB R d s m c sv (wz hn) -> B.room13 d0 21 d ->
 B.src13 d c slot hn z ds pv (wz hn) -> Reads.Flush.spills F cap m -> MemInvAc LR HP AI (arm_ctxA F FB) R d s dst c ->
 Input.buffers F dst inp outp bytes -> Frame.stores fs m dst -> wmono psegsAUS m dst ->
 munch (Frame.writes pv++[(ac_s1 F,ac_s1 F+88)]) m dst ->
 rw_cells psegsAUS dst pv [C8 (wz inp);C4 (wz (zlength bytes))] ->
 rw_cells psegsAUS dst (pv+24) [C8 (wz outp);C4 (wz (Z.of_N cap))] ->
 DriverRuntimeKitA.kit dst -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 dst ->
 implMDA R (PushModel.after_operands resv slot hn z ds bytes cap fl d) s (DriverAstrPushArmAU.returned F FB R0 d0 m0 sv)
   (Flag.native F FB dst pv fl t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 fr fc y2 y3 y4).
Theorem through : remaining -> Reads.remaining resv.
Proof.
 intros next F FB R0 d0 m0 sv slot hn z ds pv inp outp R dy s bytes s8 fc raw cap fl d mx cx ms
  ctx growth rounding facts draw (raw_range & capacity & cap_value)
  (b & byte_range & fl_value & ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->)
  spilled state room src buffers kit before.
 pose proof (Z.mod_pos_bound b 7 ltac:(lia)). assert (small:(fl<7)%N) by lia.
 pose proof state as (fp & opened & frame & fake). pose proof src as (_ & _ & valid_slot & _ & handle & pointer).
 assert (ordinary:MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI (arm_ctxA F FB) R d s mx cx) by (exact (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) opened))).
 pose proof (Access.stream (arm_ctxA F FB) R d s mx cx slot ds z pv ordinary valid_slot ltac:(now rewrite handle) pointer) as access.
 destruct (Access.Block.ablk_lin _ _ (proj1 access)) as (_ & positive & atop & limit).
 pose proof (proj1 (proj2 (proj2 access))) as full_stream.
 pose proof ctx as (ok & top & fake_block & _). pose proof ok as (align & floor & depth & height & ceiling & _ & _ & layout & _).
 unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. pose proof fp as (stack_range & _ & image & _).
 pose proof opened as (la & lbl & err & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _).
 change (stk psegsAUS mx (ac_lo F) (ac_sp F)) in stack.
 destruct (stk_split psegsAUS mx (ac_lo F) (ac_s1 F) (ac_sp F) stack ltac:(lia)) as [_ upper].
 destruct (stk_split psegsAUS mx (ac_s1 F) (ac_s1 F+120) (ac_sp F) upper ltac:(lia)) as [local _].
 assert (frame_range:rng R (ac_s1 F) 120).
 { eapply ExecF.rng_sub;[exact stack_range| |];change (ac_lo (arm_ctxA F FB)) with (ac_lo F);
   change (ac_L (arm_ctxA F FB)) with (ac_L F);lia. }
 pose proof buffers as (_ & _ & _ & _ & _ & g_in & g_out & _). pose proof (@ATOP_lo rc);unfold ATOP_MIN in *.
 destruct (Prep.effects F FB R d s mx cx slot hn z ds pv inp outp bytes cap ok (proj1 (proj2 ctx)) (actx_site_pushA F FB ok fake_block) fp opened (proj2 (proj2 (proj2 room))) src buffers)
 as (new_inv & preserve & new_input & mid_ok & trace & changed & mono & verified & first_pair & second_pair).
 apply C.implMDA_prefix23. 
 eapply Prefix.walk with (inp:=inp) (outp:=outp) (cap:=cap);
   first [exact access|exact mi|exact local|exact frame_range|exact image|exact g_in|exact g_out|exact (proj1 spilled)|lia|idtac].
 intros old slot_word v1 v2 v4 v5 v6 v7 last stack_slot saved_cap.
 eapply Flag.Calc.advance with (old:=old) (slot:=slot_word) (cap:=cap) (fl:=fl);
   first [exact raw_range|exact cap_value|exact byte_range|exact fl_value|exact small|exact mid_ok|exact full_stream|exact frame_range|exact last|exact stack_slot|exact saved_cap|lia|idtac].
 intros y0 y1 y2 y4 y5 y6 y7. rewrite <-Layout.append.
 eapply Flag.enter with (cap:=cap) (fl:=fl);[exact small|eapply Flag.Table.selected;[exact small|exact fp|exact verified|exact (C.minvc_glob23 LR HP AI _ _ _ _ _ _ new_inv)]|].
 intros y2' y3' y4'. apply ExecF.evtF_done.
 eapply next;first [eassumption|idtac].
 - eapply DriverDispatchA.exit_kit_keep;[exact kit|exact preserve|exact (C.minvc_glob23 LR HP AI _ _ _ _ _ _ new_inv)].
 - eapply C.presFA_trans23;[exact before|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact preserve]. intros a hit;now right.
Qed.
End Driver.
