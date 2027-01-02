(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DriverAstrInflateHeaderLocalKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderAccessAU DriverAstrInflateHeaderLocalKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel.
Definition edits F := [(V_A F+16,V_A F+24);(V_A F+576,V_A F+584);(ac_s1 F-64,ac_s1 F)].
Section Reader.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d dx:DS)(c cx:vmc)(m mx:mem).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let all:=pre++(key,hb-16,96)::la.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Lemma read : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 O R d s m c -> MemInvAo LR HP AI G R dx s mx cx all lb er ->
 d_h dx=d_h d -> d_t dx=d_t d -> d_blocks dx=d_blocks d -> d_arena dx=d_arena d -> pws cx=pws c ->
 (exists lo mid,dframeA F FB lo mid sv mx) -> dfkA FB mx -> presFA AI G (winArmSAU F FB) m mx ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA 0 d dx -> dinv dx ->
 munch (edits F) m mx -> wmono psegsAUS m mx ->
 O R dx s mx cx /\
 (forall cs,Z.of_nat (cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs) /\
 (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
Proof.
 intros ctx top fake held opened' handles table blocks arena words fr fk pr step di mu mono.
 pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & _ & (_ & hn) & _).
 pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zV_top AI G R s all lb m site heap) as below. change (V_A F+SAU_V_SIZE<=ATOP) in below.
 pose proof ctx as (_ & floor & depth & ceiling & _). unfold SAU_DS_FRAME,ARM_STACK_A in top,depth.
 assert (stack:forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
 { intros off w range old. eapply rw_cells_transport;[exact old|exact mu|exact mono|].
   cbn [edits disjoint_from cells_size csize]. unfold sp,SAU_V_SIZE in *;repeat split;first [right;lia|left;lia|exact I]. }
 assert (wide:munch (DriverAstrInflateHeaderLocalKeepAU.area F 64) m mx).
 { eapply munch_weaken;[|exact mu];intros t outside0;cbn [DriverAstrInflateHeaderLocalKeepAU.area edits outside] in *;unfold SAU_V_SIZE in *;intuition lia. }
 split.
 - eapply (P.operand F FB d0 m0 sv r pv key hb before pre la lb er R d dx s m mx c cx);
     first [exact ctx|exact top|exact fake|exact held|exact opened'|exact handles|exact table|exact blocks|exact arena|exact words|exact fk|exact pr|exact step|exact di|exact wide|exact mono|idtac].
   exact (conj fr (stack 112 _ ltac:(lia) hn)).
 - split;[|exact stack]. intros cs size original.
   eapply rw_cells_transport;[exact original|exact wide|exact mono|].
   eapply (DriverAstrInflateHeaderLocalKeepAU.apart_at 64 ltac:(lia) F FB R s all lb m ctx top site heap (key,hb-16,96)).
   + apply in_or_app;right;apply in_or_app;left;unfold all;apply in_or_app;right;now left.
   + change (hb-16<=hb);lia.
   + change (hb+Z.of_nat(cells_size cs)<=hb-16+96);lia.
Qed.
End Reader.
