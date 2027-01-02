(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderAccessAU DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderAccessAU DefHeaderLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:= DriverAstrDefHeaderPayloadAU. Module M:=DefHeaderModel.
Section Store.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(d0:DS)(m0:mem)(sv:list word)(r:M.ready)(pv:Z)(key:aptrA)(hb:Z)(before:DS)
 (pre la lb:list(aptrA*Z*Z))(er:word)(R:footprint)(s:PStateA)(d:DS)(c:vmc)(m mx:mem).
Let sp:=ac_s1 F.
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before pre la lb er).
Lemma field (prefix old new tail:list cell) :
 let off:=Z.of_nat (cells_size prefix) in let size:=Z.of_nat(cells_size old) in
 let W:=[(hb+off,hb+off+size);(sp+64,sp+96)] in
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
 O R d s m c -> 0<size -> off+size+Z.of_nat(cells_size tail)<=80 -> cells_size new=cells_size old ->
 rw_cells psegsAUS m hb (prefix++old++tail) -> munch W m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 rw_cells psegsAUS mx (hb+off) new -> O R d s mx c /\ rw_cells psegsAUS mx hb (prefix++new++tail).
Proof.
 intros off size W ctx top fake held enough used same cells mu mono valid updated. pose proof held as (opened & _).
 pose proof (DriverAstrDefHeaderAccessAU.field F FB R d s m c key hb pre la lb er ctx top opened off size ltac:(unfold off;lia) enough ltac:(lia)) as (_ & below & _).
 assert (wide:munch [(hb,hb+80);(sp+64,sp+96)] m mx).
 { eapply munch_weaken;[|exact mu];intros x outside0;unfold W;cbn [outside] in *;unfold off in *;intuition lia. }
 split.
 - eapply P.stored;[exact ctx|exact top|exact fake|exact held|exact wide|exact mono|exact valid].
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderLayoutA.replace m mx W hb prefix old tail new);[exact same|exact cells|exact mu|exact mono|exact updated| |].
   all: unfold W,sp,off,size in *;cbn [disjoint_from];repeat split;first [left;lia|right;lia|exact I].
Qed.
End Store.
