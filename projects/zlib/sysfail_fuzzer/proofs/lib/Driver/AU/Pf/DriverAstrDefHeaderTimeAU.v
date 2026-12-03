(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAccessAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderEditAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderClearAU DriverAstrDefHeaderAccessAU DefHeaderWritesA DriverAstrDefHeaderPayloadAU DefHeaderLayoutA DriverAstrDefHeaderEditAU DefHeaderGrantedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Definition returned:Z:=addr! (AddrAUS.f_dsl_step+0x218c).
Definition next:Z:=addr! (AddrAUS.f_dsl_step+0x21a8).
Section Store.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem)(bit:bool)(time:Z).
Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32)(Q:machine_state->Prop).
Let sp:=ac_s1 F.
Definition point:=DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) (wz(V_A F)) fr fc (M.rewound r).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Lemma store : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 O R d s m c -> 0<=time<2^32 -> rw_cells psegsAUS m hb (L.layout (Z.b2z bit) 0 0 0 0 0 0 0 0) ->
 (forall mx y11 y12, O R d s mx c -> rw_cells psegsAUS mx hb (L.layout (Z.b2z bit) time 0 0 0 0 0 0 0) ->
  (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]) ->
  evtFA psegsAUS R Q (point ra t0 t1 t2 (wz time) y11 y12 a3 a4 a5 a6 a7 t3 t4 t5 t6 next mx)) ->
 evtFA psegsAUS R Q (point ra t0 t1 t2 (wz time) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 returned m).
Proof.
 intros ctx top fake held range orig go. pose proof held as (opened & _).
 pose proof (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb pre la lb er ctx top opened 8 8 ltac:(lia) ltac:(lia) ltac:(lia)) as geometry.
 destruct geometry as (pos & below & align & high & spalign & shadow & disj & read & szone & zone & mi).
 set (cs:=L.layout (Z.b2z bit) 0 0 0 0 0 0 0 0).
 set (prefix:=firstn 2 cs). set (tail:=skipn 3 cs).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderCellsA.rw_cells_atA m hb cs orig 2 (C8(wz 0)) tail eq_refl) as old.
 change (rw_cells psegsAUS m (hb+8) [C8(wz 0)]) in old.
 unfold point,DriverAstrDefHeaderClearAU.point,returned,next in *.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderWritesA.time Q R m fr fc hb time (wz 0));
    first [exact mi|exact old|exact read|exact szone|exact zone|exact align|solve [unfold sp in *;lia]|idtac].
 intros mx y11 y12 mu mono valid updated.
 assert (writes:munch [(hb+8,hb+8+8);(sp+64,sp+96)] m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside] in *;intuition lia. }
 destruct (DriverAstrDefHeaderEditAU.field F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx
     prefix [C8(wz 0)] [C8(wz time)] tail ctx top fake held ltac:(cbn;lia) ltac:(change (80<=80);lia) eq_refl orig writes mono valid updated) as (held' & layout).
 apply go;[exact held'|exact layout|]. intros off w limit cell. eapply rw_cells_transport;[exact cell|exact mu|exact mono|].
 cbn [disjoint_from cells_size csize];unfold sp in *;split;[right;lia|exact I].
Qed.
End Store.
