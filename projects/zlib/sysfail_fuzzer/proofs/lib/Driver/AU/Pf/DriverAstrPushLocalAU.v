(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushStatusWalkA SAU_A16_sites DriverAstrCallsAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Walk:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushStatusWalkA.
Module LocalFrame:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module Laws:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.
Section Stack.
Context {rc:runConstT}.
Lemma stored resv F FB sv R d s m c mx : B.ctx13 resv F FB sv -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
 munch (Walk.writes F) m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 MemInvAc LR HP AI (arm_ctxA F FB) R d s mx c /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m mx.
Proof.
 intros (ctx & top & fake & _) (la & lbl & er & opened) changed mono valid. pose proof opened as (vat & rel & wf & _).
 pose proof ctx as (_ & bottom & reserve & _). pose proof (SAU_A16_sites.v_below16 F (actx_okA_site F ctx)) as below.
 assert (vat':VAT psegsAUS mx (V_A F) c).
 { eapply rw_cells_transport;[exact vat|exact changed|exact mono|]. rewrite VmCells.vcells_size.
   unfold Walk.writes;cbn [disjoint_from];unfold VSIZE,SAU_V_SIZE,SAU_DS_FRAME,ARM_STACK_A in *;intuition lia. }
 assert (larger:munch (LocalFrame.operand_writes_to F 0 (ac_s1 F+64)) m mx).
 { eapply munch_weaken;[|exact changed]. intros a outside_stack. unfold Walk.writes,LocalFrame.operand_writes_to in *;cbn [outside] in *;intuition lia. }
 destruct (LocalFrame.operand_region LR HP AI ltac:(Laws.operation_frame) ltac:(Laws.operation_frame) ltac:(Laws.operation_frame)
    ltac:(first [Laws.operation_frame|CoreCallsAU.operation_cell]) ltac:(first [Laws.operation_frame|CoreCallsAU.operation_cell])
    F FB R d d s m mx c c 0 (ac_s1 F+64) la lbl er ctx top fake opened ltac:(lia) ltac:(unfold SAU_DS_FRAME in top;lia) vat' rel wf
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl larger mono valid) as (now_open & _ & _ & kept).
 split;[exists la,lbl,er;exact now_open|exact kept].
Qed.
End Stack.
