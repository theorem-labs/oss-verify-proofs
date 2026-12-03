(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAccessAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderEditAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderScalarAU DriverAstrInflateHeaderFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderClearAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderPayloadAU
 DriverAstrDefHeaderEditAU DriverAstrDefHeaderAccessAU DefHeaderLayoutA DefHeaderWritesA HeaderCellsA DriverAstrInflateHeaderFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module L:=DefHeaderLayoutA.
Definition returned:Z:=addr! (AddrAUS.f_dsl_step+0x21fc).
Definition extra:Z:=addr! (AddrAUS.f_dsl_step+0x221c).
Definition shadow_slot:Z:=64.
Section Crc.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem)(text:bool)(time:Z)(os xf:N)(bit:bool).
Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let sp:=ac_s1 F. Let value:=Z.b2z bit.
Definition point rx i0 i1 i2 y0 y1 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 pc mx :=
 MS (mkR rx (wz sp) (wz(ac_gp F)) (wz RATP_A) i0 i1 i2 (wz(ac_sp F)) (wz sp) y0 y1 y2 y3 y4 y5 y6 y7
  (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz(M.rewound r)) (wz pv) (wz hb) (wz(V_A F)) (wz SHB) (wz(V_A F)) z3 z4 z5 z6) fr (wz pc) fc None mx (seg_rom psegsAUS).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Lemma store (Q:machine_state->Prop): actx_okA F -> ac_sp F=sp+SAU_DS_FRAME ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> O R d s m c ->
 DriverAstrDefHeaderScalarAU.saved F m -> DriverAstrDefHeaderByteDriverAU.saved_mark F r m ->
 rw_cells psegsAUS m hb (L.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0) ->
 (forall mx y11,O R d s mx c -> DriverAstrDefHeaderScalarAU.saved F mx -> DriverAstrDefHeaderByteDriverAU.saved_mark F r mx ->
 rw_cells psegsAUS mx (sp+shadow_slot) [C8(wz(shadow_of(hb+68)))] ->
 rw_cells psegsAUS mx hb (L.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 value) ->
 evtFA psegsAUS R Q (point ra t0 t1 t2 (wz value) y11 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 extra mx)) ->
 evtFA psegsAUS R Q (DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) (wz(V_A F)) fr fc (M.rewound r)
     ra t0 t1 t2 (wz value) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 returned m).
Proof.
 intros ctx top fake held pin mark orig go. pose proof held as (opened & _ & _ & _ & _ & _ & _ & _ & (stack & _) & _).
 pose proof (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb pre la lb er ctx top opened 68 4 ltac:(lia) ltac:(lia) ltac:(lia))
   as (pos & below & align & high & salign & shbound & apart & read & szone & zone & mi).
 set (cs:=L.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0).
 set (prefix:=firstn 13 cs). set (tail:=skipn 14 cs). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderCellsA.rw_cells_atA m hb cs orig 13 (C4(wz 0)) tail eq_refl) as old.
 change (rw_cells psegsAUS m (hb+68) [C4(wz 0)]) in old.
 assert (closed:MemInvAc LR HP AI (arm_ctxA F FB) R d s m c) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;do 3 eexists;exact opened).
 destruct (DriverAstrInflateHeaderFrameAU.word_slot F FB R d s m c 64 ctx top closed ltac:(lia)) as (w & previous).
 pose proof ctx as (_ & floor & depth & ceiling & bound & _ & _ & reach & _).
 assert (slot_range:rng R (sp+64) 8) by (eapply ExecF.rng_sub;[exact stack| |];unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia).
 unfold DriverAstrDefHeaderClearAU.point,returned,point,extra in *.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderWritesA.crc Q R m fr fc hb sp value (wz 0) w);
   first [exact below|exact align|exact salign|exact mi|exact old|exact previous|exact zone|exact slot_range|exact apart|exact shbound|exact read|exact szone|solve [unfold sp in *;lia]|solve [unfold value;destruct bit;cbn;lia]|idtac].
 intros mx y11 mu mono valid updated pinned.
 assert (writes:munch [(hb+68,hb+68+4);(sp+64,sp+96)] m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside] in *;intuition lia. }
 destruct (DriverAstrDefHeaderEditAU.field F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx
   prefix [C4(wz 0)] [C4(wz value)] tail ctx top fake held ltac:(cbn;lia) ltac:(change (80<=80);lia) eq_refl orig writes mono valid updated) as (held' & layout).
 assert (stack_keep:forall off w,72<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
 { intros off h range cell;eapply rw_cells_transport;[exact cell|exact mu|exact mono|]. cbn [disjoint_from cells_size csize];unfold sp in *;repeat split;first [right;lia|exact I]. }
 apply go;[exact held'|apply (stack_keep 88 _ ltac:(lia) pin)|apply (stack_keep 72 _ ltac:(lia) mark)|exact pinned|exact layout].
Qed.
End Crc.
