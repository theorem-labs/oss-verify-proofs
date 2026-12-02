(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAccessAU DriverAstrDefHeaderArmAU DriverAstrDefHeaderEditAU DriverAstrDefHeaderEditRegionAU DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderNamesAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderNamesAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderFileDataAU
 DriverAstrDefHeaderSpillAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderEditAU DriverAstrDefHeaderEditRegionAU DriverAstrDefHeaderAccessAU DefHeaderLayoutA HeaderCellsA HeaderRangesA HeaderHeapA DefHeaderWritesA DefHeaderStringBuffersA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel HeaderOptional.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module P:= DriverAstrDefHeaderPayloadAU. Module Data:= DriverAstrDefHeaderFileDataAU.
Definition entry:Z:=addr! (AddrAUS.f_dsl_step+0x227c).
Definition restore:Z:=addr! (AddrAUS.f_dsl_step+0x22b8).
Definition restore_slot:Z:=88.
Definition saved {rc:runConstT} (F:actxA)(r:M.ready)(m:mem):=rw_cells psegsAUS m (ac_s1 F+restore_slot) [C8(wz(V_A F))].
Section Store.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)
 (before:DS)(la lb:list(aptrA*Z*Z))(er:word)(text:bool)(time:Z)(os xf:N)(crc:bool).
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(src w:Z).
Let sp:=ac_s1 F. Let G:=arm_ctxA F FB. Let node:=(key,hb-16,96).
Let output:=DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv.
Let own pre:=P.owned F FB d0 m0 sv r pv key hb before pre la lb er.
Let ready:=Data.ready F r key hb text time os xf crc.
Definition point reg pc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx:=
 MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz sp)
   a0 a1 a2 a3 a4 a5 a6 a7 (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz src) (wz pv) (wz hb) (wz w) (wz SHB) reg
   t3 t4 t5 t6) fr (wz pc) fc None mx (seg_rom psegsAUS).
Hypotheses (ctx:B.ctx13 resv F FB sv)(clock:0<=time<2^32)(osR:0<=Z.of_N os<256)(xfR:0<=Z.of_N xf<256)
 (grow:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Lemma resume pre ex ep reg : frm0 fc -> own pre R d s m c -> ready pre m ex None None ep 0 0 -> saved F r m ->
 implMDA R (HeaderOptional.name resv r text time os xf crc ex d) s output (point reg restore ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
 intros frm held fields slot. pose proof ctx as (ok & top & fake & len & reserve).
 destruct (DriverAstrDefHeaderSpillAU.access F FB d0 m0 sv r pv key hb before pre la lb er R s d c m ok top held restore_slot ltac:(unfold restore_slot;lia))
   as (_ & _ & rng & align & low & high & valid).
 apply B.implMDA_prefix13. unfold point,restore,saved,restore_slot in *. fold sp in rng,slot |- *. zstep. apply ExecF.evtF_done.
 eapply (DriverAstrDefHeaderNamesAU.name resv F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc ctx clock osR xfR
   R d s m c pre ex ep reg (wz src));[exact grow|exact frm|exact held|exact fields].
Qed.
End Store.
Section Extra.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)
 (before:DS)(la lb:list(aptrA*Z*Z))(er:word)(text:bool)(time:Z)(os xf:N)(crc:bool).
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(src:Z)(p:aptrA)(a:Z)(lit:list Z).
Let w:=zlength lit. Let ep:=a+16. Let block:=(p,a,16+w). Let node:=(key,hb-16,96). Let sp:=ac_s1 F. Let G:=arm_ctxA F FB.
Let own:=P.owned F FB d0 m0 sv r pv key hb before [block] la lb er.
Let original:=Data.layout text time os xf crc None 0 0 0.
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Lemma write : B.ctx13 resv F FB sv -> 0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> frm0 fc -> own R d s m c ->
 0<=w<=256 -> Forall (fun b=>0<=b<256) lit ->
 rw_cells psegsAUS m ep [CB (length lit) (to_bytes lit)] -> rw_cells psegsAUS m hb original ->
 Data.slots F r hb m -> saved F r m -> rw_cells psegsAUS m (sp+104) [C8(wz w)] ->
 implMDA R (HeaderOptional.name resv r text time os xf crc (Some lit) d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
  (point F FB pv hb src w (wz ep) entry ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
 intros ctx clock osR xfR grown f0 held size bytes payload cells locals save width.
 pose proof ctx as (ok & top & fake & len & reserve). pose proof held as (opened & _). pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 pose proof locals as (_ & _ & _ & slot).
 destruct (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb [block] la lb er ok top opened 24 8 ltac:(lia) ltac:(lia) ltac:(lia))
   as (pos & below & align & ceiling & s8 & bound24 & _ & read24 & sh24 & zone24 & valid).
 destruct (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb [block] la lb er ok top opened 32 4 ltac:(lia) ltac:(lia) ltac:(lia))
   as (_ & _ & _ & _ & _ & bound32 & _ & read32 & sh32 & zone32 & _).
 destruct (DriverAstrDefHeaderSpillAU.access F FB d0 m0 sv r pv key hb before [block] la lb er R s d c m ok top held 80 ltac:(lia)) as (_ & _ & range80 & _).
 destruct (DriverAstrDefHeaderSpillAU.access F FB d0 m0 sv r pv key hb before [block] la lb er R s d c m ok top held 104 ltac:(lia)) as (_ & _ & range104 & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderHeapA.geometry G R s m key hb [block] la lb heap) as (_ & _ & _ & _ & _ & _ & shapart & _).
 assert (separated:shadow_of(hb+32)+1<=hb \/ hb+80<=shadow_of(hb+24))
    by (rewrite !shadow_of_div in *;Z.div_mod_to_equations;lia).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRangesA.bounds G R s [block] (node::la) lb m block heap (or_introl eq_refl)) as (pl & ph).
 change (0<=a) in pl. change (a+(16+w)<=ATOP) in ph. pose proof (@ATOP_hi rc) as limit.
 assert (epr:0<=ep<2^64) by (unfold ep,ATOP_MAX in *;lia).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderCellsA.rw_cells_atA _ _ _ cells 5 _ _ eq_refl) as old8.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderCellsA.rw_cells_atA _ _ _ cells 6 _ _ eq_refl) as old4.
 change (rw_cells psegsAUS m (hb+24) [C8(wz 0)]) in old8. change (rw_cells psegsAUS m (hb+32) [C4(wz 0)]) in old4.
 apply B.implMDA_prefix13. unfold point,entry.
 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderWritesA.extra _ R m fr fc hb sp ep w (wz 0) (wz 0));
   first [exact align|exact s8|exact epr|exact valid|exact slot|exact range80|exact width|exact range104|exact old8|exact old4|
    exact zone24|exact zone32|exact separated|exact read24|exact sh24|exact read32|exact sh32|solve [unfold sp in *;lia]|idtac].
 intros mx y10 y11 y12 mu mono good extra length'.
 assert (double:rw_cells psegsAUS mx (hb+24) [C8(wz ep);C4(wz w)]).
 { apply (proj2 (Startup_kit.rw_cells_app psegsAUS mx (hb+24) [C8(wz ep)] [C4(wz w)]));split;[exact extra|].
   replace (hb+24+Z.of_nat(cells_size [C8(wz ep)])) with (hb+32) by (cbn;lia);exact length'. }
 assert (wide:munch [(hb+24,hb+24+12);(sp+64,sp+96)] m mx)
   by (eapply munch_weaken;[|exact mu];intros x outside0;cbn [outside] in *;intuition lia).
 destruct (DriverAstrDefHeaderEditAU.field F FB d0 m0 sv r pv key hb before [block] la lb er R s d c m mx (firstn 5 original)
   [C8(wz 0);C4(wz 0)] [C8(wz ep);C4(wz w)] (skipn 7 original) ok top fake held ltac:(cbn;lia)
   ltac:(change (80<=80);lia) eq_refl cells wide mono good double) as (owned & changed).
 assert (loc:Data.preserves_stack_cells F m mx) by (intros j z limit0 old;eapply rw_cells_transport;[exact old|exact mu|exact mono|
   cbn [disjoint_from cells_size csize];split;[right;unfold sp in *;lia|split;[right;unfold sp in *;lia|exact I]]]).
 assert (data:rw_cells psegsAUS mx ep [CB (length lit) (to_bytes lit)]).
 { pose proof (DriverAstrDefHeaderEditRegionAU.except_head F FB R s m key hb [block] la lb heap block
    ltac:(apply in_or_app;right;now left)) as apart.
   change (a+(16+w)<=hb-16 \/ hb+80<=a) in apart.
   eapply rw_cells_transport;[exact payload|exact mu|exact mono|]. cbn [disjoint_from cells_size csize].
   unfold ep,w,zlength in *;split;[lia|split;[lia|exact I]]. }
 apply ExecF.evtF_done. eapply (resume resv F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc R d s mx c src w
   ctx clock osR xfR grown _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr fc [block] (Some lit) ep (wz ep));[exact f0|exact owned| |].
 - split;[exact changed|]. split.
   + exists [block],[],[]. split;[reflexivity|]. split;[exists p,a;exact (conj eq_refl (conj eq_refl (conj data (conj bytes (proj2 size)))))|repeat split].
   + split;[discriminate|]. split;[discriminate|]. exact (Data.preserve_slots F r hb m mx locals loc).
 - apply loc;[unfold restore_slot;lia|exact save].
Qed.
End Extra.
