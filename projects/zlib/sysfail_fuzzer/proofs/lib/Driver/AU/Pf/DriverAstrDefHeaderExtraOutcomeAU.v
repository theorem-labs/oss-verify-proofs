(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderDupResultAU DriverAstrDefHeaderDupStartAU DriverAstrDefHeaderExtraStoreAU DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderGrantAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderExtraStoreAU DriverAstrDefHeaderGrantAU DriverAstrDefHeaderDupStartAU DriverAstrDefHeaderDupResultAU DriverAstrDefHeaderFileDataAU DriverAstrDefHeaderPayloadAU HeaderRangesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel HeaderOptional.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=DefHeaderModel. Module Store:= DriverAstrDefHeaderExtraStoreAU. Module Data:= DriverAstrDefHeaderFileDataAU. Module P:= DriverAstrDefHeaderPayloadAU.
Section Outcome.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)
 (before:DS)(la lb:list(aptrA*Z*Z))(er:word)(text:bool)(time:Z)(os xf:N)(crc:bool).
Variables (R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)(src:Z)(lit:list Z)(fr:bvmap 5 word)(fc:bv 32).
Let w:=zlength lit. Let node:=(key,hb-16,96). Let sp:=ac_s1 F. Let G:=arm_ctxA F FB.
Let own pre:=P.owned F FB d0 m0 sv r pv key hb before pre la lb er.
Let original:=Data.layout text time os xf crc None 0 0 0. Let name:=HeaderOptional.name resv r text time os xf crc.
Let out:=DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv.
Definition copy := forall sx Rx dx mx p a (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
 0<w -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rx ->
 own [(p,a,16+w)] Rx dx sx mx (set_arena c a (mv_live c+(16+w))) ->
 DriverAstrDefHeaderGrantAU.outcome F FB d c (node::la) lb er w true dx sx Rx mx (wz(a+16)) ->
 rw_cells psegsAUS mx (a+16) [CB (Z.to_nat w) (repeat (Z_to_bv 8 0) (Z.to_nat w))] ->
 rw_cells psegsAUS mx hb original -> Data.slots F r hb mx -> Store.saved F r mx -> rw_cells psegsAUS mx (sp+104) [C8(wz w)] ->
 implMDA Rx (name (Some lit) dx) sx out
 (Store.point F FB pv hb src w (wz(a+16)) AddrAUS.f___asan_memcpy (wz Store.entry) t0 t1 t2 (wz(a+16)) (wz src) (wz w) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mx).
Lemma after ok dx sx Rx ms : B.ctx13 resv F FB sv -> frm0 fc -> 0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> own [] R d s m c ->
 0<=w<=256 -> Forall (fun b=>0<=b<256) lit -> rw_cells psegsAUS m hb original -> Data.slots F r hb m ->
 Store.saved F r m -> rw_cells psegsAUS m (sp+104) [C8(wz w)] -> copy ->
 DriverAstrDefHeaderDupStartAU.post F FB pv key hb la lb er R s d c m src w fr fc (ok,dx) sx Rx ms ->
 implMDA Rx (name (if ok then Some lit else None) dx) sx out ms.
Proof.
 intros ctx f0 clock osR xfR grow held cap bytes fields locals saved width positive
  (y0 & y1 & y2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & mx & -> & growth & fp & di & common & branch).
 cbn [fst snd] in *. pose proof ctx as (valid & top & fake & len & reserve).
 destruct (DriverAstrDefHeaderDupResultAU.finish F FB d0 m0 sv r pv key hb before [] la lb er R s d c m w sx Rx mx ok dx b0 cap valid top fake len held fp di common branch)
   as (result & stack & blocks).
 assert (changed:rw_cells psegsAUS mx hb original).
 { eapply (blocks node);[now left|change (hb-16<=hb);lia|change (hb+80<=hb-16+96);lia|exact fields]. }
 pose proof (Data.preserve_slots F r hb m mx locals stack) as loc.
 assert (save:Store.saved F r mx) by (apply stack;[unfold Store.restore_slot;lia|exact saved]).
 pose proof (stack 104 _ ltac:(lia) width) as size.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ grow growth) as total.
 rewrite MState.ret_pc_even by (vm_compute;intuition congruence). destruct ok.
 - destruct result as (p & a & -> & pos & fresh & zero).
   pose proof fresh as ((_ & _ & _ & _ & _ & heap & _) & _).
   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderRangesA.bounds G Rx sx [(p,a,16+w)] (node::la) lb mx (p,a,16+w) heap (or_introl eq_refl)) as (low & high).
   change (a+(16+w)<=ATOP) in high. pose proof (@ATOP_hi rc) as ceiling.
   assert (ptr:0<a+16<2^64) by (unfold ATOP_MAX in *;lia).
   apply B.implMDA_prefix13. unfold DriverAstrDefHeaderDupStartAU.returned. zstep. brF_f B0. try clear B0. do 2 zstep.
   destruct (Z.eq_dec w 0) as [empty|nonempty].
   + brF_t B1. try clear B1. apply ExecF.evtF_done.
     assert (nil_bytes:lit=[]) by (apply length_zero_iff_nil;unfold w,zlength in empty;lia).
     assert (payload:rw_cells psegsAUS mx (a+16) [CB (length lit) (to_bytes lit)]) by (rewrite nil_bytes;rewrite empty in zero;exact zero).
     eapply (Store.write resv F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc Rx dx sx mx (set_arena c a (mv_live c+(16+w))) src p a lit);
       first [exact ctx|exact clock|exact osR|exact xfR|exact total|exact f0|exact fresh|exact cap|exact bytes|exact payload|exact changed|exact loc|exact save|exact size].
   + brF_f B1. try clear B1. do 4 zstep. apply ExecF.evtF_done.
     eapply positive;first [lia|exact total|exact fresh|exact branch|exact zero|exact changed|exact loc|exact save|exact size].
 - destruct result as (-> & -> & fresh). apply B.implMDA_prefix13. unfold DriverAstrDefHeaderDupStartAU.returned. zstep. brF_t0 B0. try clear B0.
   apply ExecF.evtF_done. eapply (Store.resume resv F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc Rx d sx mx c src w ctx clock osR xfR total
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr fc [] None 0);[exact f0|exact fresh| |exact save].
   split;[exact changed|]. split;[exists [],[],[];repeat split|]. split;[discriminate|]. split;[discriminate|exact loc].
Qed.
End Outcome.
