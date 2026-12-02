(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderLocalKeepAU DriverAstrRepAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require TakeFrameA TakeSiteA DriverAstrDefHeaderPayloadAU DriverAstrInflateHeaderLocalKeepAU DriverAstrInflateHeaderFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA A_take ArmFrameKitSA LocalCursorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateNewStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require HeaderTake DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module T:=HeaderTake.
Section Read.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let all:=pre++(key,hb-16,96)::la.
Let bs:=to_bytes(d_prog d). Let ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_take.take_ptrA c bs.
Let w:=T.width d c. Let dx:=snd(T.result d). Let cx:=set_pc c (T.offset d c+w).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Variables (ra x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word)
 (fr:bvmap 5 word)(fc:bv 32)(Q:machine_state->Prop).
Lemma call : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 O R d s m c ->
 (forall rx b1 b2 b3 b4 b5 b6 b7 mx,O R dx s mx cx -> 0<=w<=256 -> Z.of_nat(length(fst(T.result d)))=w ->
   (0<w -> ptr=mv_prog c+T.offset d c) -> to_bytes(fst(T.result d))=firstn(Z.to_nat w)(skipn(Z.to_nat(T.offset d c)) bs) ->
   rw_cells psegsAUS mx (sp+104) [C8(wz w)] ->
   (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs) ->
   (forall off z,0<=off<=96 \/ off=112 -> rw_cells psegsAUS m (sp+off) [C8 z] -> rw_cells psegsAUS mx (sp+off) [C8 z]) ->
   evtFA psegsAUS R Q (MS (mkR rx (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz ptr) b1 b2 b3 b4 b5 b6 b7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       fr (MState.ret_pc ra) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR ra (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz(V_A F)) (wz 256) (wz(sp+104)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
   fr (wz AddrAUS.f_dsl_take) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake held go.
 pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & fp & ((lo & mid & frame) & hn) & fk & _ & room & _ & mf & di).
 assert (inv:MemInvAc LR HP AI G R d s m c) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists all,lb,er).
 assert (positive:0<zlength(d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ mf);exact (proj2 room)).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.available LR HP AI F FB R d s m c ctx top fake fp inv positive) as (_ & _ & _ & input & _).
 pose proof opened as (_ & rel & wf & _ & _ & heap & _).
 destruct (T.read HP (ac_pay F) (ac_cfg F) (V_A F) d c rel wf input) as (state & related & valid & bound & cap & interior & len & slice & byte_range).
 pose proof (DriverAstrDeflateNewStateAU.advance d _ di bound) as (di' & mf'). change (dx=sd_pc d (T.offset d c+w)) in state.
 assert (in_payload:0<w -> ptr=mv_prog c+T.offset d c).
 { intro pos. change ((if T.offset d c <? mv_frame_end c then mv_prog c+T.offset d c else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_take.A_EMPTY_STR)=mv_prog c+T.offset d c).
    destruct (Z.ltb_spec (T.offset d c) (mv_frame_end c));[reflexivity|specialize (interior pos);lia]. }
 destruct (DriverAstrInflateHeaderFrameAU.word_slot F FB R d s m c 104 ctx top inv ltac:(lia)) as (old & cell).
 eapply ExecF.evtF_cut.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.TakeSiteA.call F FB R d s m c 256 old);first [exact ctx|exact top|exact fake|exact fp|exact (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv))|exact positive|exact cell|lia].
 - intros ms (rx & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & mu & mono & good & vi & _ & _ & freshlen & _).
   pose proof mu as writes. replace (sp+104+8) with (sp+112) in writes by lia. change (munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.TakeFrameA.changes F) m mx) in writes.
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.TakeFrameA.preserved F FB R d s c all lb er m mx lo mid sv ctx top fake ltac:(apply DriverAstrSerializationFrameAU.opened in opened as [ordinary _];exact ordinary) frame writes mono) as ((mid' & frame') & stack).
   assert (room':munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes_to F 64 (sp+112)) m mx).
   { eapply munch_weaken;[|exact writes];intros t h;cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes_to OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.TakeFrameA.changes outside] in *;unfold sp,SAU_V_SIZE in *;intuition lia. }
   change (VAT psegsAUS mx (V_A F) cx) in vi.
   assert (next:MemInvAo LR HP AI G R dx s mx cx all lb er /\ dfkA FB mx /\ presFA AI G (winArmSAU F FB) m mx).
   { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_open_to LR HP AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
        ltac:(operation_cell) ltac:(operation_cell) F FB R d dx s m mx c cx 64 (sp+112) all lb er).
     all:first [exact ctx|exact top|exact fake|exact opened|exact fk|exact vi|exact related|exact valid|exact room'|exact mono|exact good|rewrite state;reflexivity|reflexivity|unfold sp,SAU_DS_FRAME in *;lia]. }
   destruct next as (next & fake' & preserve).
   assert (wide:munch (DriverAstrInflateHeaderLocalKeepAU.area F 64) m mx).
   { eapply munch_weaken;[|exact room'];intros a h;cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes_to DriverAstrInflateHeaderLocalKeepAU.area outside] in *;unfold sp in *;intuition lia. }
   assert (owned:O R dx s mx cx).
   { eapply (P.operand F FB d0 m0 sv r pv key hb before pre la lb er R d dx s m mx c cx).
     all:first [exact ctx|exact top|exact fake|exact held|exact next|rewrite state;exact di'|rewrite state;exact mf'|rewrite state;reflexivity|reflexivity|exact fake'|exact preserve|exact wide|exact mono|idtac].
     exact (conj (ex_intro _ lo (ex_intro _ mid' frame')) (stack 112 _ ltac:(lia) hn)). }
   apply go;[exact owned|exact cap|exact len|exact in_payload|exact slice| | |exact stack].
   + exact freshlen.
   + intros cs size old_cells. pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
     eapply rw_cells_transport;[exact old_cells|exact wide|exact mono|].
     eapply (DriverAstrInflateHeaderLocalKeepAU.apart_at 64 ltac:(lia) F FB R s all lb m ctx top site heap (key,hb-16,96)).
     * apply in_or_app;right;apply in_or_app;left;unfold all;apply in_or_app;right;now left.
     * change (hb-16<=hb);lia.
     * change (hb+Z.of_nat(cells_size cs)<=hb-16+96);lia.
Qed.
End Read.
