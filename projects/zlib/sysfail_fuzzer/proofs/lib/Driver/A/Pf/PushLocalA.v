(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushStatusWalkA SA_A16_sites CoreCallsA CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LocalCursorA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Walk:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushStatusWalkA.
Module LocalFrame:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LocalCursorA.
Module Laws:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.CoreCallsA.
Section Stack.
Context {rc:runConstT}.
Lemma stored resv F FB sv R d s m c mx : B.ctx13 resv F FB sv -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
 munch (Walk.writes F) m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
 MemInvAc LR HP AI (arm_ctxA F FB) R d s mx c /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m mx.
Proof.
 intros (ctx & top & fake & _) (la & lbl & er & opened) changed mono valid. pose proof opened as (vat & rel & wf & _).
 pose proof ctx as (_ & bottom & reserve & _). pose proof (SA_A16_sites.v_below16 F (actx_okA_site F ctx)) as below.
 assert (vat':VAT psegsAS mx (V_A F) c).
 { eapply rw_cells_transport;[exact vat|exact changed|exact mono|]. rewrite VmCells.vcells_size.
   unfold Walk.writes;cbn [disjoint_from];unfold VSIZE,SA_V_SIZE,SA_DS_FRAME,ARM_STACK_A in *;intuition lia. }
 assert (larger:munch (LocalFrame.operand_writes_to F 0 (ac_s1 F+64)) m mx).
 { eapply munch_weaken;[|exact changed]. intros a outside_stack. unfold Walk.writes,LocalFrame.operand_writes_to in *;cbn [outside] in *;intuition lia. }
 destruct (LocalFrame.operand_region LR HP AI ltac:(Laws.operation_frame) ltac:(Laws.operation_frame) ltac:(Laws.operation_frame)
    ltac:(first [Laws.operation_frame|CoreCallsA.operation_cell]) ltac:(first [Laws.operation_frame|CoreCallsA.operation_cell])
    F FB R d d s m mx c c 0 (ac_s1 F+64) la lbl er ctx top fake opened ltac:(lia) ltac:(unfold SA_DS_FRAME in top;lia) vat' rel wf
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl larger mono valid) as (now_open & _ & _ & kept).
 split;[exists la,lbl,er;exact now_open|exact kept].
Qed.
End Stack.
