(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA LocalCursorA A_sitesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Frame.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m mx:mem)(c:vmc)(sv:list word)(hw:word).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Let ready:=B.st13c LR HP AI F FB R.
Let kept:=presFA AI G (winArmSAU F FB) m mx.
Hypotheses (ctx:actx_okA F)(top:ac_sp F=sp+SAU_DS_FRAME)
 (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024))(len:length sv=13%nat)
 (old:ready d s m c sv hw).
Lemma public Rx dx sx cx : fpA F Rx -> MemInvAc LR HP AI G Rx dx sx mx cx -> presFA AI G (winVA G) m mx ->
 (forall a,sp<=a<2^47 -> mx (Mem.wa a)=m (Mem.wa a) /\
    (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS mx (Mem.wa a)<>None)) ->
 B.st13c LR HP AI F FB Rx dx sx mx cx sv hw /\ kept.
Proof.
 intros fps current preserve above. destruct old as (fp & inv & ((lo & mid & frame) & slot) & fk).
 assert (cells:DriverAstrDeflateNewFrameAU.above F m mx).
 { intros a cs lower upper previous. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep;[exact previous|].
   intros x inside. destruct (above x ltac:(unfold sp in *;lia)) as [same writable]. split;[unfold mrd;now rewrite same|exact writable]. }
 destruct (DriverAstrDeflateNewFrameAU.keep F FB R d s m mx c LR lo mid sv ctx top fake len inv frame fk cells preserve) as (frame' & fk' & hist).
 pose proof ctx as (_ & floor & depth & ceiling & bound & _).
 assert (slot':rw_cells psegsAUS mx (sp+112) [C8 hw]) by (apply cells;[unfold sp;lia|cbn;unfold SAU_DS_FRAME in top;lia|exact slot]).
 split;[|exact hist]. exact (conj fps (conj current (conj (conj (ex_intro _ lo (ex_intro _ mid frame')) slot') fk'))).
Qed.
Lemma store :
 munch [(sp-16,sp-16+8)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 ready d s mx c sv hw /\ kept.
Proof.
 intros writes mono valid. destruct old as (fp & inv & ((lo & mid & frame) & slot) & fk).
 destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI G R d s m c) inv) as (la & lb & err & opened).
 pose proof opened as (vat & rel & wf & _ & _ & heap & _).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zV_top AI G R s la lb m site heap) as limit.
 change (V_A F+SAU_V_SIZE<=ATOP) in limit.
 pose proof ctx as (_ & floor & depth & ceiling & bound & _).
 assert (vat':VAT psegsAUS mx (V_A F) c).
 { unfold VAT in *. eapply rw_cells_transport;[exact vat|exact writes|exact mono|].
   cbn [disjoint_from]. rewrite VmCells.vcells_size. unfold sp,SAU_V_SIZE,VSIZE,ARM_STACK_A,SAU_DS_FRAME in *;split;[left;lia|exact I]. }
 assert (wide:munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes F 16) m mx).
 { eapply munch_weaken;[|exact writes]. intros x exterior;cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes outside] in *;unfold sp in *;intuition lia. }
 assert (next:MemInvAo LR HP AI G R d s mx c la lb err /\ dframeA F FB lo mid sv mx /\ dfkA FB mx /\ kept).
 { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_open LR HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
     ltac:(operation_cell) ltac:(operation_cell) F FB R d d s m mx c c sv lo mid 16 la lb err).
   all:first [exact ctx|exact top|exact fake|exact len|exact opened|exact frame|exact fk|exact vat'|exact rel|exact wf|exact wide|exact mono|exact valid|reflexivity|lia]. }
 destruct next as (open' & frame' & fk' & hist).
 assert (slot':rw_cells psegsAUS mx (sp+112) [C8 hw]) by (eapply rw_cells_transport;[exact slot|exact writes|exact mono|cbn [disjoint_from];intuition lia]).
 split;[|exact hist]. split;[exact fp|]. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists la,lb,err|].
 exact (conj (conj (ex_intro _ lo (ex_intro _ mid frame')) slot') fk').
Qed.
End Frame.
