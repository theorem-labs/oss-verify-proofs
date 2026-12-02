(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DefHeaderClearA DefHeaderPayloadA DefHeaderByteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DefHeaderReadOsA DefHeaderReadFlagsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LocalCursorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module P:=DefHeaderPayloadA. Module M:=DefHeaderModel. Module U:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.
Lemma cursor_shadow x : Z.shiftr x 3+SHB+2=Z.shiftr (x+16) 3+SHB.
Proof. rewrite !Z.shiftr_div_pow2 by lia. change (x/8+SHB+2=(x+16)/8+SHB). replace (x+16) with (x+2*8) by lia. rewrite Z.div_add by lia;lia. Qed.
Section Byte.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Variables (s7 s10 ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let sp:=ac_s1 F. Let v:=V_A F. Let bs:=to_bytes(d_prog d). Let value:=U.u8_val c bs. Let pc:=U.u8_pc c.
Let cx:=set_pc c pc. Let dx:=sd_pc d pc.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Definition point:=DefHeaderClearA.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) s7 (wz hb) s10 fr fc (M.rewound r).
Definition os_entry:Z:=addr! (AddrAS.f_dsl_step+0x53f4).
Definition os_return:Z:=addr! (AddrAS.f_dsl_step+0x547c).
Definition os_post (ms:machine_state) := exists rx i0 i1 i2 y1 y5 y6 y7 z3 z4 z5 z6 mx,
 ms=point rx i0 i1 i2 (wz(v+16)) y1 (wz(Z.shiftr (v+16) 3+SHB)) (wz(mv_frame_end cx)) (wz value) y5 y6 y7 z3 z4 z5 z6 os_return mx /\
 0<=value<256 /\ O R dx s mx cx /\
 (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAS m hb cs -> rw_cells psegsAS mx hb cs) /\
 (forall off w,0<=off<=112 -> rw_cells psegsAS m (sp+off) [C8 w] -> rw_cells psegsAS mx (sp+off) [C8 w]).
Lemma os : actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> O R d s m c -> evtFA psegsAS R os_post (point ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 os_entry m).
Proof.
 intros ctx top fake len held. pose proof (DefHeaderByteA.ready F FB d0 m0 sv r pv key hb before pre la lb er R s d c m ctx top fake held)
   as (vat & payload & mi & u8 & stk & stack_room & high & apart & data_below & plen & shb & shv & shp & vr & pr & img & stack_range & img_range & vf & vs & pf & ps & rel & wf).
 pose proof (U.u8_val_range c bs) as vrange.
 unfold point,DefHeaderClearA.point,os_entry.
 eapply (DefHeaderReadOsA.read _ R m v c bs fr fc);
   first [exact vat|exact payload|exact mi|exact u8|exact plen|exact shv|exact shp|exact vr|exact pr|exact vf|exact vs|exact pf|exact ps|idtac].
 intros mx y11 y15 cell _ valid _ _ mu mono.
 assert (writes:munch (LocalCursorA.writes F 16) m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside LocalCursorA.writes] in *;unfold v;intuition lia. }
 pose proof (DefHeaderByteA.advance F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx ctx top fake len held cell writes mono valid) as advance.
 apply ExecF.evtF_done. unfold os_post,point,DefHeaderClearA.point,os_return.
 rewrite cursor_shadow.
 do 13 eexists;split;[reflexivity|exact (conj vrange advance)].
Qed.
Definition flags_entry:Z:=addr! (AddrAS.f_dsl_step+0x5494).
Definition flags_return:Z:=addr! (AddrAS.f_dsl_step+0x54f4).
Definition flags_post (ms:machine_state) := exists rx i0 i1 i2 y0 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 mx,
 ms=point rx i0 i1 i2 y0 (wz value) y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 flags_return mx /\
 0<=value<256 /\ O R dx s mx cx /\
 (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAS m hb cs -> rw_cells psegsAS mx hb cs) /\
 (forall off w,0<=off<=112 -> rw_cells psegsAS m (sp+off) [C8 w] -> rw_cells psegsAS mx (sp+off) [C8 w]).
Lemma flags : actx_okA F -> ac_sp F=sp+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> O R d s m c -> evtFA psegsAS R flags_post (point ra t0 t1 t2 (wz(v+16)) a1 (wz(Z.shiftr (v+16) 3+SHB)) (wz(mv_frame_end c)) a4 a5 a6 a7 t3 t4 t5 t6 flags_entry m).
Proof.
 intros ctx top fake len held. pose proof (DefHeaderByteA.ready F FB d0 m0 sv r pv key hb before pre la lb er R s d c m ctx top fake held)
   as (vat & payload & mi & u8 & stk & stack_room & high & apart & data_below & plen & shb & shv & shp & vr & pr & img & stack_range & img_range & vf & vs & pf & ps & rel & wf).
 pose proof (U.u8_val_range c bs) as vrange.
 unfold point,DefHeaderClearA.point,flags_entry.
 eapply (DefHeaderReadFlagsA.read _ R m v c bs fr fc);
   first [exact vat|exact payload|exact mi|exact u8|exact plen|exact shv|exact shp|exact vr|exact pr|exact vf|exact vs|exact pf|exact ps|idtac].
 intros mx y10 y12 y13 cell _ valid _ _ mu mono.
 assert (writes:munch (LocalCursorA.writes F 16) m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside LocalCursorA.writes] in *;unfold v;intuition lia. }
 pose proof (DefHeaderByteA.advance F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx ctx top fake len held cell writes mono valid) as advance.
 apply ExecF.evtF_done. unfold flags_post,point,DefHeaderClearA.point,flags_return.
 
 do 16 eexists;split;[reflexivity|exact (conj vrange advance)].
Qed.
End Byte.
