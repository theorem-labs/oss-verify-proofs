(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DefHeaderClearA DefHeaderBytesA DefHeaderScalarA DefHeaderPayloadA DefHeaderEditA DefHeaderAccessA DefHeaderLayoutA
 DefHeaderWritesA HeaderCellsA HeaderFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module P:=DefHeaderPayloadA. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Section Store.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem)(bit:bool)(time oscode:Z).
Variables (s7 s10 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let sp:=ac_s1 F. Let v:=V_A F.
Definition point:=DefHeaderClearA.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) s7 (wz hb) s10 fr fc (M.rewound r).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Lemma os value (Q:machine_state->Prop) : actx_okA F -> ac_sp F=sp+SA_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> O R d s m c -> DefHeaderScalarA.saved F m -> 0<=value<256 ->
 rw_cells psegsAS m hb (L.layout (Z.b2z bit) time 0 0 0 0 0 0 0) ->
 (forall mx y11 y15,O R d s mx c -> rw_cells psegsAS mx hb (L.layout (Z.b2z bit) time 0 value 0 0 0 0 0) ->

 DefHeaderScalarA.saved F mx -> evtFA psegsAS R Q (point ra t0 t1 t2 (wz(v+16)) y11 (wz(Z.shiftr (v+16) 3+SHB)) (wz(mv_frame_end c)) (wz value) y15 a6 a7 t3 t4 t5 t6 DefHeaderBytesA.flags_entry mx)) ->
 evtFA psegsAS R Q (point ra t0 t1 t2 (wz(v+16)) a1 (wz(Z.shiftr (v+16) 3+SHB)) (wz(mv_frame_end c)) (wz value) a5 a6 a7 t3 t4 t5 t6 DefHeaderBytesA.os_return m).
Proof.
 intros ctx top fake held pin range orig go. pose proof held as (opened & _).
 pose proof (DefHeaderAccessA.field F FB R d s m c key hb pre la lb er ctx top opened 20 4 ltac:(lia) ltac:(lia) ltac:(lia))
  as (pos & below & align & high & salign & shadow & apart & read & szone & zone & mi).
 set (cs:=L.layout (Z.b2z bit) time 0 0 0 0 0 0 0). set (prefix:=firstn 4 cs). set (tail:=skipn 5 cs).
 pose proof (HeaderCellsA.rw_cells_atA m hb cs orig 4 (C4(wz 0)) tail eq_refl) as old.
 change (rw_cells psegsAS m (hb+20) [C4(wz 0)]) in old.
 unfold point,DefHeaderClearA.point,DefHeaderBytesA.os_return,DefHeaderBytesA.flags_entry in *.
 eapply (DefHeaderWritesA.os Q R m fr fc hb value (wz 0));
   first [exact mi|exact old|exact read|exact szone|exact zone|exact align|solve [unfold sp in *;lia]|idtac].
 intros mx y11 y15 mu mono valid updated.
 assert (writes:munch [(hb+20,hb+20+4);(sp+64,sp+88)] m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside] in *;intuition lia. }
 destruct (DefHeaderEditA.field F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx
   prefix [C4(wz 0)] [C4(wz value)] tail ctx top fake held ltac:(cbn;lia) ltac:(change (80<=80);lia) eq_refl orig writes mono valid updated) as (held' & layout).
 apply go;[exact held'|exact layout|].
 exact I.
Qed.
Definition crc_call:Z:=addr! (AddrAS.f_dsl_step+0x550c).
Lemma flags value (Q:machine_state->Prop) : actx_okA F -> ac_sp F=sp+SA_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> O R d s m c -> DefHeaderScalarA.saved F m -> 0<=value<256 ->
 rw_cells psegsAS m hb (L.layout (Z.b2z bit) time 0 oscode 0 0 0 0 0) ->
 (forall mx y10 y12,O R d s mx c -> rw_cells psegsAS mx hb (L.layout (Z.b2z bit) time value oscode 0 0 0 0 0) ->

 DefHeaderScalarA.saved F mx -> evtFA psegsAS R Q (point ra t0 t1 t2 y10 (wz value) y12 a3 a4 a5 a6 a7 t3 t4 t5 t6 crc_call mx)) ->
 evtFA psegsAS R Q (point ra t0 t1 t2 a0 (wz value) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DefHeaderBytesA.flags_return m).
Proof.
 intros ctx top fake held pin range orig go. pose proof held as (opened & _).
 pose proof (DefHeaderAccessA.field F FB R d s m c key hb pre la lb er ctx top opened 16 4 ltac:(lia) ltac:(lia) ltac:(lia))
  as (pos & below & align & high & salign & shadow & apart & read & szone & zone & mi).
 set (cs:=L.layout (Z.b2z bit) time 0 oscode 0 0 0 0 0). set (prefix:=firstn 3 cs). set (tail:=skipn 4 cs).
 pose proof (HeaderCellsA.rw_cells_atA m hb cs orig 3 (C4(wz 0)) tail eq_refl) as old.
 change (rw_cells psegsAS m (hb+16) [C4(wz 0)]) in old.
 unfold point,DefHeaderClearA.point,DefHeaderBytesA.flags_return,crc_call in *.
 eapply (DefHeaderWritesA.flags Q R m fr fc hb value (wz 0));
   first [exact mi|exact old|exact read|exact szone|exact zone|exact align|solve [unfold sp in *;lia]|idtac].
 intros mx y10 y12 mu mono valid updated.
 assert (writes:munch [(hb+16,hb+16+4);(sp+64,sp+88)] m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside] in *;intuition lia. }
 destruct (DefHeaderEditA.field F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx
   prefix [C4(wz 0)] [C4(wz value)] tail ctx top fake held ltac:(cbn;lia) ltac:(change (80<=80);lia) eq_refl orig writes mono valid updated) as (held' & layout).
 apply go;[exact held'|exact layout|].
 exact I.
Qed.
End Store.
