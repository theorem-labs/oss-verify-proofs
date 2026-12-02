(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderByteAU DriverAstrDefHeaderClearAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderClearAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderByteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel. Module U:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.
Section Byte.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Let sp:=ac_s1 F. Let v:=V_A F. Let bs:=to_bytes(d_prog d). Let value:=U.u8_val c bs. Let pc:=U.u8_pc c.
Let cx:=set_pc c pc. Let dx:=sd_pc d pc.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Definition point:=DriverAstrDefHeaderClearAU.point F pv (wz(ac_sp F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz hb) (wz(V_A F)) fr fc (M.rewound r).
Definition os_entry:Z:=addr! (AddrAUS.f_dsl_step+0x21a8).
Definition os_return:Z:=addr! (AddrAUS.f_dsl_step+0x21b0).
Definition os_post (ms:machine_state) := exists rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 mx,
 ms=point rx i0 i1 i2 (wz value) y1 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 os_return mx /\
 0<=value<256 /\ O R dx s mx cx /\
 (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs) /\
 (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
Lemma os : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> O R d s m c -> evtFA psegsAUS R os_post (point ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 os_entry m).
Proof.
 intros ctx top fake len held. pose proof (DriverAstrDefHeaderByteAU.ready F FB d0 m0 sv r pv key hb before pre la lb er R s d c m ctx top fake held)
   as (vat & payload & mi & u8 & stk & stack_room & high & apart & data_below & plen & shb & shv & shp & vr & pr & img & stack_range & img_range & vf & vs & pf & ps & rel & wf).
 pose proof (U.u8_val_range c bs) as vrange.
 unfold point,DriverAstrDefHeaderClearAU.point,os_entry.
 do 2 zstep. eapply ExecF.evtF_cut.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof R sp v c bs (ac_lo F) m);first [assumption|lia].
 - intros ms (rx & b1 & b2 & b3 & b4 & b5 & mx & -> & writes & mono & valid & cell & _).
   rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 pose proof (DriverAstrDefHeaderByteAU.advance F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx ctx top fake len held cell writes mono valid) as advance.
 apply ExecF.evtF_done. unfold os_post,point,DriverAstrDefHeaderClearAU.point,os_return.
 
 do 16 eexists;split;[reflexivity|exact (conj vrange advance)].
Qed.
Definition flags_entry:Z:=addr! (AddrAUS.f_dsl_step+0x21cc).
Definition flags_return:Z:=addr! (AddrAUS.f_dsl_step+0x21d4).
Definition flags_post (ms:machine_state) := exists rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 mx,
 ms=point rx i0 i1 i2 (wz value) y1 y2 y3 y4 y5 y6 y7 z3 z4 z5 z6 flags_return mx /\
 0<=value<256 /\ O R dx s mx cx /\
 (forall cs,Z.of_nat(cells_size cs)<=80 -> rw_cells psegsAUS m hb cs -> rw_cells psegsAUS mx hb cs) /\
 (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]).
Lemma flags : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 length sv=13%nat -> O R d s m c -> evtFA psegsAUS R flags_post (point ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 flags_entry m).
Proof.
 intros ctx top fake len held. pose proof (DriverAstrDefHeaderByteAU.ready F FB d0 m0 sv r pv key hb before pre la lb er R s d c m ctx top fake held)
   as (vat & payload & mi & u8 & stk & stack_room & high & apart & data_below & plen & shb & shv & shp & vr & pr & img & stack_range & img_range & vf & vs & pf & ps & rel & wf).
 pose proof (U.u8_val_range c bs) as vrange.
 unfold point,DriverAstrDefHeaderClearAU.point,flags_entry.
 do 2 zstep. eapply ExecF.evtF_cut.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof R sp v c bs (ac_lo F) m);first [assumption|lia].
 - intros ms (rx & b1 & b2 & b3 & b4 & b5 & mx & -> & writes & mono & valid & cell & _).
   rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
 pose proof (DriverAstrDefHeaderByteAU.advance F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx ctx top fake len held cell writes mono valid) as advance.
 apply ExecF.evtF_done. unfold flags_post,point,DriverAstrDefHeaderClearAU.point,flags_return.
 
 do 16 eexists;split;[reflexivity|exact (conj vrange advance)].
Qed.
End Byte.
