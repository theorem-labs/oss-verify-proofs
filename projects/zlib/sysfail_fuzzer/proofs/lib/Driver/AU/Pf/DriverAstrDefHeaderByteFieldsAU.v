(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAccessAU DriverAstrDefHeaderBytesAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderEditAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderScalarAU DriverAstrInflateHeaderFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderClearAU DriverAstrDefHeaderBytesAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderEditAU DriverAstrDefHeaderAccessAU DefHeaderLayoutA
 DefHeaderWritesA HeaderCellsA DriverAstrInflateHeaderFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Section Store.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem)(bit:bool)(time oscode:Z).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let sp:=ac_s1 F. Let v:=V_A F.
Definition point:=DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) (wz(V_A F)) fr fc (M.rewound r).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Lemma os value (Q:machine_state->Prop) : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> O R d s m c -> DriverAstrDefHeaderScalarAU.saved F m -> 0<=value<256 ->
 rw_cells psegsAUS m hb (L.layout (Z.b2z bit) time 0 0 0 0 0 0 0) ->
 (forall mx y11 y12,O R d s mx c -> rw_cells psegsAUS mx hb (L.layout (Z.b2z bit) time 0 value 0 0 0 0 0) ->

 DriverAstrDefHeaderScalarAU.saved F mx -> evtFA psegsAUS R Q (point ra t0 t1 t2 (wz value) y11 y12 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderBytesAU.flags_entry mx)) ->
 evtFA psegsAUS R Q (point ra t0 t1 t2 (wz value) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderBytesAU.os_return m).
Proof.
 intros ctx top fake held pin range orig go. pose proof held as (opened & _).
 pose proof (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb pre la lb er ctx top opened 20 4 ltac:(lia) ltac:(lia) ltac:(lia))
  as (pos & below & align & high & salign & shadow & apart & read & szone & zone & mi).
 set (cs:=L.layout (Z.b2z bit) time 0 0 0 0 0 0 0). set (prefix:=firstn 4 cs). set (tail:=skipn 5 cs).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderCellsA.rw_cells_atA m hb cs orig 4 (C4(wz 0)) tail eq_refl) as old.
 change (rw_cells psegsAUS m (hb+20) [C4(wz 0)]) in old.
 unfold point,DriverAstrDefHeaderClearAU.point,DriverAstrDefHeaderBytesAU.os_return,DriverAstrDefHeaderBytesAU.flags_entry in *.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderWritesA.os Q R m fr fc hb value (wz 0));
   first [exact mi|exact old|exact read|exact szone|exact zone|exact align|solve [unfold sp in *;lia]|idtac].
 intros mx y11 y12 mu mono valid updated.
 assert (writes:munch [(hb+20,hb+20+4);(sp+64,sp+96)] m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside] in *;intuition lia. }
 destruct (DriverAstrDefHeaderEditAU.field F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx
   prefix [C4(wz 0)] [C4(wz value)] tail ctx top fake held ltac:(cbn;lia) ltac:(change (80<=80);lia) eq_refl orig writes mono valid updated) as (held' & layout).
 apply go;[exact held'|exact layout|].
 unfold DriverAstrDefHeaderScalarAU.saved in *. eapply rw_cells_transport;[exact pin|exact mu|exact mono|].
 cbn [disjoint_from cells_size csize];unfold sp in *;repeat split;first [right;lia|left;lia|exact I].
Qed.
Definition crc_call:Z:=addr! (AddrAUS.f_dsl_step+0x21f4).
Lemma flags value (Q:machine_state->Prop) : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> O R d s m c -> DriverAstrDefHeaderScalarAU.saved F m -> 0<=value<256 ->
 rw_cells psegsAUS m hb (L.layout (Z.b2z bit) time 0 oscode 0 0 0 0 0) ->
 (forall mx y11 y12,O R d s mx c -> rw_cells psegsAUS mx hb (L.layout (Z.b2z bit) time value oscode 0 0 0 0 0) ->
 rw_cells psegsAUS mx (sp+72) [C8(wz(M.rewound r))] ->
 DriverAstrDefHeaderScalarAU.saved F mx -> evtFA psegsAUS R Q (point ra t0 t1 t2 (wz value) y11 y12 a3 a4 a5 a6 a7 t3 t4 t5 t6 crc_call mx)) ->
 evtFA psegsAUS R Q (point ra t0 t1 t2 (wz value) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderBytesAU.flags_return m).
Proof.
 intros ctx top fake held pin range orig go. pose proof held as (opened & _).
 pose proof (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb pre la lb er ctx top opened 16 4 ltac:(lia) ltac:(lia) ltac:(lia))
  as (pos & below & align & high & salign & shadow & apart & read & szone & zone & mi).
 set (cs:=L.layout (Z.b2z bit) time 0 oscode 0 0 0 0 0). set (prefix:=firstn 3 cs). set (tail:=skipn 4 cs).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderCellsA.rw_cells_atA m hb cs orig 3 (C4(wz 0)) tail eq_refl) as old.
 change (rw_cells psegsAUS m (hb+16) [C4(wz 0)]) in old.
 assert (closed:MemInvAc LR HP AI (arm_ctxA F FB) R d s m c).
 { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;do 3 eexists;exact opened. }
 destruct (DriverAstrInflateHeaderFrameAU.word_slot F FB R d s m c 72 ctx top closed ltac:(lia)) as (slot & saved).
 pose proof held as (_ & _ & _ & _ & _ & _ & _ & _ & (stack & _) & _).
 pose proof ctx as (_ & floor & depth & ceiling & bound & _ & _ & reach & _).
 assert (spill:rng R (sp+72) 8) by (eapply ExecF.rng_sub;[exact stack| |];unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia).
 unfold point,DriverAstrDefHeaderClearAU.point,DriverAstrDefHeaderBytesAU.flags_return,crc_call in *.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderWritesA.flags Q R m fr fc hb sp value (wz 0) slot);
   first [exact mi|exact old|exact read|exact szone|exact zone|exact align|exact salign|exact saved|exact spill|exact apart|solve [unfold sp in *;lia]|idtac].
 intros mx y11 y12 mu mono valid updated pinned.
 assert (writes:munch [(hb+16,hb+16+4);(sp+64,sp+96)] m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside] in *;intuition lia. }
 destruct (DriverAstrDefHeaderEditAU.field F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx
   prefix [C4(wz 0)] [C4(wz value)] tail ctx top fake held ltac:(cbn;lia) ltac:(change (80<=80);lia) eq_refl orig writes mono valid updated) as (held' & layout).
 apply go;[exact held'|exact layout|exact pinned|].
 unfold DriverAstrDefHeaderScalarAU.saved in *. eapply rw_cells_transport;[exact pin|exact mu|exact mono|].
 cbn [disjoint_from cells_size csize];unfold sp in *;repeat split;first [right;lia|left;lia|exact I].
Qed.
End Store.
