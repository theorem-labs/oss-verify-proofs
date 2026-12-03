(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrPushTakeAU DriverAstrPushFinishAU DriverAstrPushOutputAU DriverAstrPushCounterCallAU DriverAstrPushMessageAU DriverAstrPushArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PushReportModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Take:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushTakeAU. Module S:=Take.Carry. Module M:=PushReportModel.
Module Finish:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrPushFinishAU. Module Entry:=Finish.Entry.
Section Tail.
Context {rc:runConstT} (resv:list (Z*Z)) (native:DriverCloseSiteA.close_spec resv) (F:actxA) (FB:Z) (sv:list word)
 (R0:footprint) (d0:DS) (m0:mem) (slot:N) (pv outp:Z) (ds:deflate_state) (cap fl:N) (zr:ZRet).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let bytes:=zr_output zr. Let code:=zr_rc zr.
Let target:=DriverAstrPushArmAU.returned F FB R0 d0 m0 sv.
Let state:=S.state F FB sv R0 d0 m0 slot pv outp ds zr.
Let regs:=Take.at_pc F FB pv  fl zr.
Let advance:=Take.step resv F FB sv R0 d0 m0 slot pv outp ds  fl zr.
Context (ctx:B.ctx13 resv F FB sv) (room:arm_roomA d0) (small:(slot<16)%N) (signed:-2^31<=code<2^31).
Let bounds:=S.budget F FB sv R0 d0 m0 slot pv outp ds zr.
Lemma retain R d s m c ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
 state 25 R d s m c -> frm0 fc -> implMDA R (M.retain resv zr d) s target
 (regs DriverAstrPushMessageAU.returned m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
 intros st round. destruct (bounds 25 R d s m c room ltac:(lia) st) as (_ & ticks & prog).
 destruct st as (fp & closed & selected & pointer & progress & valid & growth & prior & links & spills & fake & kit & payload).
 pose proof closed as (la & lbl & er & opened). pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & all_stack & _).
 pose proof ctx as (ok & top & _). pose proof ok as (_ & floor & depth & _). change (stk psegsAUS m (ac_lo F) (ac_sp F)) in all_stack.
 destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) all_stack ltac:(unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia)) as [_ upper].
 destruct (S.Frame.join_frame F FB sv m upper ltac:(unfold sp,SAU_DS_FRAME in *;lia) links) as (lo & mid & frame).
 eapply (Entry.run F FB sv resv native R d s m c lo mid pv outp cap fl zr target slot ds);
 first [exact ctx|exact fp|exact closed|exact small|exact selected|exact pointer|exact valid|exact prog|exact ticks|exact frame|exact kit|exact payload|exact round|idtac].
 intros dx sx Rx mx post. eapply (Finish.complete F FB sv resv R0 R d0 d m0 m s c lo mid pv cap fl zr 25 dx sx Rx mx);first [eassumption|lia].
Qed.
Lemma message R d s m c ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
 state 24 R d s m c -> frm0 fc -> implMDA R (M.message resv zr d) s target
 (regs DriverAstrPushCounterCallAU.Counter.counter_return m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
 intros st round. pose proof st as (fp & closed & selected & pointer & _). pose proof (proj1 (bounds 24 R d s m c room ltac:(lia) st)) as budget.
 unfold M.message. eapply S.C.implMDA_bindD23 with (Q1:=DriverAstrPushMessageAU.post F FB R d m c pv  fl zr).
 - eapply (DriverAstrPushMessageAU.emit F FB R d s m c pv cap fl zr resv sv slot ds);eassumption.
 - intros [] dn sn Rn mn (grown & noted). eapply (advance 24 R d s m c (DriverAstrPushMessageAU.Msg.nm_lineSA (zr_strm zr)) dn sn Rn mn DriverAstrPushMessageAU.returned).
   + exact ctx.
   + exact room.
   + lia.
   + unfold DriverAstrPushMessageAU.Msg.nm_lineSA,note_msg_siteOSU.nm_linePSU. destruct (zs_msg (zr_strm zr)=?MSG_NULL);[change (11<=239);lia|exact (proj1 (Nat2Z.inj_le _ _) (firstn_le_length 239 _))].
   + apply MState.ret_pc_even;vm_compute;easy.
   + exact st.
   + exact grown.
   + exact noted.
   + intros mx q5 q6 q7 q10 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fx f0 rounding current. eapply retain;eassumption.
Qed.
Lemma counters R d s m c ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
 state 23 R d s m c -> frm0 fc -> implMDA R (M.counters resv zr d) s target
 (regs (wz DriverAstrPushOutputAU.returned) m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
 intros st round. pose proof st as (fp & closed & selected & pointer & _). pose proof (proj1 (bounds 23 R d s m c room ltac:(lia) st)) as budget.
 unfold M.counters. eapply S.C.implMDA_bindD23 with (Q1:=DriverAstrPushCounterCallAU.post F FB R d s m c pv  fl zr).
 - eapply (DriverAstrPushCounterCallAU.emit F FB R d s m c pv cap fl zr resv sv slot ds);eassumption.
 - intros [] dn sn Rn mn (local_m & move & mono & preserve & local_inv & grown & noted).
   pose proof (S.carry_local_frame resv F FB sv R0 d0 m0 slot pv outp ds zr 23 R d s m c local_m ctx st move mono preserve local_inv) as current.
   eapply (advance 23 R d s local_m c (DriverAstrPushCounterCallAU.Counter.line (zr_strm zr)) dn sn Rn mn DriverAstrPushCounterCallAU.Counter.counter_return);
   first [exact ctx|exact room|lia|apply DriverAstrPushCounterCallAU.Counter.Lines.tin_line_len|apply MState.ret_pc_even;vm_compute;easy|exact current|exact grown|exact noted|idtac].
   intros mx q5 q6 q7 q10 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fx f0 rounding carried. eapply message;eassumption.
Qed.
Lemma output R d s m c ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
 state 22 R d s m c -> frm0 fc -> implMDA R (M.output resv zr d) s target
 (regs (wz Take.Walk.note_return) m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc).
Proof.
 intros st round. pose proof st as (fp & closed & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & payload).
 pose proof (proj1 (bounds 22 R d s m c room ltac:(lia) st)) as budget.
 unfold M.output. eapply S.C.implMDA_bindD23 with (Q1:=DriverAstrPushOutputAU.post F FB R d m c pv  fl zr).
 - eapply (DriverAstrPushOutputAU.emit F FB R d s m c pv outp cap fl zr resv sv);eassumption.
 - intros [] dn sn Rn mn (grown & noted). eapply (advance 22 R d s m c (firstn 239 (DslState.report_line M.what code bytes)) dn sn Rn mn (wz DriverAstrPushOutputAU.returned));
   first [exact ctx|exact room|lia|exact (proj1 (Nat2Z.inj_le _ _) (firstn_le_length 239 _))|apply MState.ret_pc_even;vm_compute;easy|exact st|exact grown|exact noted|idtac].
   intros mx q5 q6 q7 q10 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 fx f0 rounding carried. eapply counters;eassumption.
Qed.
End Tail.
