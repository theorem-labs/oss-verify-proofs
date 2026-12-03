(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderArmAU DriverAstrDefHeaderByteDriverAU DriverAstrDefHeaderCrcAU DriverAstrDefHeaderExtraFlagAU DriverAstrDefHeaderExtraStartAU DriverAstrDefHeaderNamesAU DriverAstrDefHeaderPayloadAU DriverAstrDefHeaderScalarAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDefHeaderNamesAU DriverAstrDefHeaderExtraFlagAU DriverAstrDefHeaderArmAU
 DriverAstrDefHeaderCrcAU DriverAstrDefHeaderExtraStartAU DriverAstrDefHeaderScalarAU DriverAstrDefHeaderByteDriverAU DefHeaderLayoutA DriverAstrDefHeaderPayloadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel HeaderOptional.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module M:=DefHeaderModel. Module P:= DriverAstrDefHeaderPayloadAU.
Section Selected.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word)
 (r:M.ready)(before:DS)(c:vmc)(key:aptrA)(hb:Z)(la lb:list(aptrA*Z*Z))(er:word)(pv:Z)
 (s:PStateA)(R:footprint)(d:DS)(m:mem)(fr:bvmap 5 word)(fc:bv 32)(text:bool)(time:Z)(os xf:N)(crc:bool).
Variables (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word).
Let sp:=ac_s1 F.
Let layout:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z crc).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before [] la lb er).
Lemma selected :
 B.ctx13 resv F FB sv -> frm0 fc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 O R d s m c -> 0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 -> rw_cells psegsAUS m hb layout ->
 DriverAstrDefHeaderScalarAU.saved F m -> DriverAstrDefHeaderByteDriverAU.saved_mark F r m ->
 rw_cells psegsAUS m (sp+DriverAstrDefHeaderCrcAU.shadow_slot) [C8(wz(shadow_of(hb+68)))] -> rw_cells psegsAUS m (sp+80) [C8(wz(hb+32))] ->
 implMDA R (HeaderOptional.optional resv r text time os xf crc false d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
  (DriverAstrDefHeaderCrcAU.point F FB r pv hb fr fc ra t0 t1 t2 (wz 0) (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderExtraStartAU.name_entry m).
Proof.
 intros ctx f0 grow held clock osR xfR cells pin mark shadow extra.
 change (implMDA R (HeaderOptional.name resv r text time os xf crc None d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
   (DriverAstrDefHeaderCrcAU.point F FB r pv hb fr fc ra t0 t1 t2 (wz 0) (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderExtraStartAU.name_entry m)).
 eapply (DriverAstrDefHeaderNamesAU.name resv F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc ctx clock osR xfR
   R d s m c [] None 0 (wz(V_A F)) (wz(M.rewound r)));[exact grow|exact f0|exact held|].
 split;[exact cells|]. split;[exists [],[],[];repeat split|].
 split;[discriminate|]. split;[discriminate|]. exact (conj pin (conj mark (conj shadow extra))).
Qed.
End Selected.

Section Cases.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Definition extra_present:=forall F FB R0 d0 m0 sv r (before:DS) c key hb la lb er pv s R d m fr fc text time os xf crc
 (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
 B.ctx13 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 P.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c ->
 0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 ->
 rw_cells psegsAUS m hb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z crc)) ->
 DriverAstrDefHeaderScalarAU.saved F m -> DriverAstrDefHeaderByteDriverAU.saved_mark F r m ->
 rw_cells psegsAUS m (ac_s1 F+DriverAstrDefHeaderCrcAU.shadow_slot) [C8(wz(shadow_of(hb+68)))] -> rw_cells psegsAUS m (ac_s1 F+80) [C8(wz(hb+32))] ->
 implMDA R (HeaderOptional.optional resv r text time os xf crc true d) s (DriverAstrDefHeaderArmAU.returned F FB R0 d0 m0 sv)
  (DriverAstrDefHeaderCrcAU.point F FB r pv hb fr fc ra t0 t1 t2 (wz 1) (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DriverAstrDefHeaderExtraStartAU.take_entry m).
Lemma cases : extra_present -> DriverAstrDefHeaderExtraFlagAU.selected resv.
Proof.
 intros more F FB R0 d0 m0 sv r before c key hb la lb er pv s R d m fr fc text time os xf crc [|]
   ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ctx kit f0 grow held clock osR xfR layout pin mark shadow extra.
 - eapply more;eassumption.
 - eapply selected;eassumption.
Qed.
End Cases.
