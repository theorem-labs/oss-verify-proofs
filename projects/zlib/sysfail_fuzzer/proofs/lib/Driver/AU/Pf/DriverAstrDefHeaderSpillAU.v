(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAccessAU DriverAstrDefHeaderPayloadAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderLocalKeepAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderAccessAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderLocalKeepAU TakeFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA LocalCursorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel.
Section Write.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let all:=pre++(key,hb-16,96)::la.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Hypotheses (ctx:actx_okA F)(top:ac_sp F=sp+SAU_DS_FRAME)
 (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024))(held:O R d s m c).
Lemma access off : 0<=off<=112 -> exists w,rw_cells psegsAUS m (sp+off) [C8 w] /\ rng R (sp+off) 8 /\
  sp mod 8=0 /\ 0<sp /\ sp+120<=2^64 /\ mem_inv psegsAUS m.
Proof.
 intros bound. pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & (rg & _) & _).
 assert (closed:MemInvAc LR HP AI G R d s m c) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists all,lb,er).
 destruct (DriverAstrInflateHeaderFrameAU.word_slot F FB R d s m c off ctx top closed bound) as (w & cell).
 pose proof (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb pre la lb er ctx top opened 0 1 ltac:(lia) ltac:(lia) ltac:(lia))
  as (pos & low & _ & high & align & _ & _ & _ & _ & _ & good).
 pose proof ctx as (_ & floor & depth & ceiling & bound0 & _ & _ & reach & _). exists w. split;[exact cell|]. split.
  2: { split;[exact align|]. split;[unfold sp in *;lia|exact (conj high good)]. }
 eapply ExecF.rng_sub;[exact rg| |];unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia.
Qed.
Lemma kept off mx : (64<=off /\ off+8<=96) \/ off=104 ->
 let W:=[(sp+off,sp+off+8)] in munch W m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 O R d s mx c /\ (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs) /\
 (forall j w,j+8<=off \/ off+8<=j -> rw_cells psegsAUS m (sp+j) [C8 w] -> rw_cells psegsAUS mx (sp+j) [C8 w]).
Proof.
 intros location W mu mono good. pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & _ & ((lo & mid & frame) & hn) & fk & _ & room & _ & mf & di).
 pose proof (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb pre la lb er ctx top opened 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & below & _).
 split;[|split].
 - destruct location as [small|at104].
   + eapply (P.stored F FB d0 m0 sv r pv key hb before pre la lb er R d s m mx c ctx top fake held);[ |exact mono|exact good].
     eapply munch_weaken;[|exact mu];intros x h;unfold W;cbn [outside] in *;intuition lia.
   + subst off. pose proof opened as (vat & rel & wf & _ & _ & heap & _).
     assert (changes:munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.TakeFrameA.changes F) m mx).
     { eapply munch_weaken;[|exact mu];intros x h;unfold W,sp;cbn [outside OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.TakeFrameA.changes] in *;intuition lia. }
     destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.TakeFrameA.preserved F FB R d s c all lb er m mx lo mid sv ctx top fake ltac:(apply DriverAstrSerializationFrameAU.opened in opened as [ordinary _];exact ordinary) frame changes mono) as ((mid' & frame') & stack).
     assert (local:munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes_to F 64 (sp+112)) m mx).
     { eapply munch_weaken;[|exact mu];intros x h;unfold W;cbn [outside OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes_to] in *;unfold sp in *;intuition lia. }
     assert (vat':VAT psegsAUS mx (V_A F) c).
     { pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
       pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zV_top AI G R s all lb m site heap) as limit.
       change (V_A F+SAU_V_SIZE<=ATOP) in limit. pose proof ctx as (_ & floor & depth & ceiling & bound0 & _ & _ & reach & _).
       unfold VAT in *. eapply rw_cells_transport;[exact vat|exact mu|exact mono|].
       unfold W;cbn [disjoint_from]. rewrite VmCells.vcells_size. unfold sp,SAU_V_SIZE,VSIZE,ARM_STACK_A,SAU_DS_FRAME in *;split;[left;lia|exact I]. }
     destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_open_to LR HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
        ltac:(operation_cell) ltac:(operation_cell) F FB R d d s m mx c c 64 (sp+112) all lb er ctx top fake opened fk ltac:(lia) ltac:(unfold sp,SAU_DS_FRAME in *;lia)
        vat' rel wf eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl local mono good) as (fresh & fake' & pres).
     eapply (P.operand F FB d0 m0 sv r pv key hb before pre la lb er R d d s m mx c c ctx top fake held fresh);
       first [reflexivity|exact (conj (ex_intro _ lo (ex_intro _ mid' frame')) (stack 112 _ ltac:(lia) hn))|exact fake'|exact pres|apply ArmKitPA.mf_reflA;[lia|exact (proj1 (proj2(vw_cur _ wf)))]|exact di|exact mono|idtac].
     eapply munch_weaken;[|exact local];intros x h;cbn [outside OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes_to DriverAstrInflateHeaderLocalKeepAU.area] in *;unfold sp in *;intuition lia.
 - intros cs size cells;eapply rw_cells_transport;[exact cells|exact mu|exact mono|]. unfold W;cbn [disjoint_from]. unfold sp in *;split;[left;lia|exact I].
 - intros j w sep cell;eapply rw_cells_transport;[exact cell|exact mu|exact mono|]. unfold W;cbn [disjoint_from cells_size csize];intuition lia.
Qed.
End Write.
