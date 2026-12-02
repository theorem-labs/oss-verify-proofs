(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAccessAU DriverAstrDefHeaderEditAU DriverAstrDefHeaderEditRegionAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderAccessAU DriverAstrDefHeaderEditAU DriverAstrDefHeaderEditRegionAU
 DefHeaderLayoutA HeaderCellsA DefHeaderWritesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module P:= DriverAstrDefHeaderPayloadAU. Module L:=DefHeaderLayoutA.
Definition entry (name:bool) := if name then addr! (AddrAUS.f_dsl_step+0x22d8) else addr! (AddrAUS.f_dsl_step+0x230c).
Definition after (name:bool) := if name then addr! (AddrAUS.f_dsl_step+0x22f0) else addr! (AddrAUS.f_dsl_step+0x2324).
Section Store.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m:mem).
Let sp:=ac_s1 F. Let G:=arm_ctxA F FB.
Variables (text time xf os ep xl np cp hc ptr:Z)(name:bool)(saved:word).
Let off:Z:=if name then 40 else 56. Let k:nat:=if name then 8%nat else 11%nat.
Let old:=if name then np else cp.
Let layout:=L.layout text time xf os ep xl np cp hc.
Let changed:=L.layout text time xf os ep xl (if name then ptr else np) (if name then cp else ptr) hc.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Variables (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Definition point pc a1 mx :=
 MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(ac_sp F)) (wz sp)
  (wz ptr) a1 a2 a3 a4 a5 a6 a7 (wz FB) (wz(shadow_of FB)) (wz FB) (wz(hb+68)) (wz(hb+40)) (wz pv) (wz hb) (wz(V_A F)) (wz SHB) (if name then saved else wz(hb+56))
  t3 t4 t5 t6) fr (wz pc) fc None mx (seg_rom psegsAUS).
Lemma write a1 (Q:machine_state->Prop) :
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 O R d s m c -> 0<=ptr<2^64 -> rw_cells psegsAUS m hb layout ->
 (forall mx y11,O R d s mx c -> rw_cells psegsAUS mx hb changed ->
  (forall off w,0<=off<=112 -> rw_cells psegsAUS m (sp+off) [C8 w] -> rw_cells psegsAUS mx (sp+off) [C8 w]) ->
  (forall b a cs,In b pre -> ab3_addr b<=a -> a+Z.of_nat(cells_size cs)<=ab3_addr b+ab3_size b ->
    rw_cells psegsAUS m a cs -> rw_cells psegsAUS mx a cs) ->
  evtFA psegsAUS R Q (point (after name) y11 mx)) ->
 evtFA psegsAUS R Q (point (entry name) a1 m).
Proof.
 intros ctx top fake held ptr_range cells resume.
 pose proof held as (opened & _). pose proof opened as (_ & _ & _ & _ & _ & heap & _).
 assert (offR:0<=off /\ off+8<=80 /\ off mod 8=0) by (destruct name;unfold off;repeat split;try reflexivity;lia).
 destruct (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb pre la lb er ctx top opened off 8
    (proj1 offR) ltac:(lia) (proj1 (proj2 offR))) as (pos & below & align & high & spalign & sb & _ & rd & sh & rng & valid).
 assert (contains:skipn k layout=C8(wz old)::skipn (S k) layout) by (destruct name;reflexivity).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderCellsA.rw_cells_atA _ _ _ cells k (C8(wz old)) _ contains) as cell.
 assert (offset:Z.of_nat(cells_size(firstn k layout))=off) by (destruct name;reflexivity). rewrite offset in cell.
 assert (updated:forall mx y11,munch [(hb+off,hb+off+8)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
   rw_cells psegsAUS mx (hb+off) [C8(wz ptr)] -> evtFA psegsAUS R Q (point (after name) y11 mx)).
 { intros mx y11 mu mono good new.
   assert (broad:munch [(hb+off,hb+off+8);(sp+64,sp+96)] m mx)
     by (eapply munch_weaken;[|exact mu];intros t h;cbn [outside] in *;intuition).
   assert (lengths:off+8+Z.of_nat(cells_size (skipn (S k) layout))<=80) by (destruct name;cbn;lia).
   pose proof (DriverAstrDefHeaderEditAU.field F FB d0 m0 sv r pv key hb before pre la lb er R s d c m mx
     (firstn k layout) [C8(wz old)] [C8(wz ptr)] (skipn (S k) layout)) as edit.
   rewrite offset in edit. destruct (edit ctx top fake held ltac:(cbn;lia) lengths eq_refl ltac:(destruct name;exact cells) broad mono good new) as (held' & fields).
   apply resume;[exact held'|destruct name;exact fields| |].
   - intros j w limit slot;eapply rw_cells_transport;[exact slot|exact mu|exact mono|].
     cbn [disjoint_from cells_size csize];split;[right;lia|exact I].
   - intros b a cs member low last data;eapply rw_cells_transport;[exact data|exact mu|exact mono|].
     pose proof (DriverAstrDefHeaderEditRegionAU.except_head F FB R s m key hb pre la lb heap b
       (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl member))))) as apart.
     cbn [disjoint_from]. split;[lia|exact I]. }
 pose proof offR as (_ & _ & rem).
 assert (aligned:(hb+off) mod 8=0) by (Z.div_mod_to_equations;lia).
 unfold point,entry,after in *. destruct name.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderWritesA.name Q R m fr fc (hb+40) ptr (wz old));first [exact cell|exact rng|exact rd|exact sh|exact valid|exact aligned|exact ptr_range|exact updated|unfold off in *;lia].
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderWritesA.comment Q R m fr fc (hb+56) ptr (wz old));first [exact cell|exact rng|exact rd|exact sh|exact valid|exact aligned|exact ptr_range|exact updated|unfold off in *;lia].
Qed.
End Store.
