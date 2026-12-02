(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DefHeaderNamesA DefHeaderExtraFlagA DefHeaderArmA
 DefHeaderCrcA DefHeaderExtraStartA DefHeaderScalarA DefHeaderByteDriverA DefHeaderLayoutA DefHeaderPayloadA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel HeaderOptional.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module M:=DefHeaderModel. Module P:=DefHeaderPayloadA.
Section Selected.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0:footprint)(d0:DS)(m0:mem)(sv:list word)(s7 s10:word)
 (r:M.ready)(before:DS)(c:vmc)(key:aptrA)(hb:Z)(la lb:list(aptrA*Z*Z))(er:word)(pv:Z)
 (s:PStateA)(R:footprint)(d:DS)(m:mem)(fr:bvmap 5 word)(fc:bv 32)(text:bool)(time:Z)(os xf:N)(crc:bool).
Variables (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word).
Let sp:=ac_s1 F.
Let layout:=DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z crc).
#[local] Abbreviation O := (P.owned F FB d0 m0 sv r pv key hb before [] la lb er).
Lemma selected :
 B.ctx13 resv F FB sv -> frm0 fc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 O R d s m c -> 0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 -> rw_cells psegsAS m hb layout ->
 DefHeaderScalarA.saved F m -> DefHeaderByteDriverA.saved_mark F r m ->
 rw_cells psegsAS m (sp+DefHeaderCrcA.shadow_slot) [C8(wz(shadow_of(hb+68)))] -> rw_cells psegsAS m (sp+80) [C8(wz(hb+32))] ->
 implMDA R (HeaderOptional.optional resv r text time os xf crc false d) s (DefHeaderArmA.returned F FB R0 d0 m0 sv)
  (DefHeaderCrcA.point F FB r pv hb s7 s10 fr fc ra t0 t1 t2 (wz 0) (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DefHeaderExtraStartA.name_entry m).
Proof.
 intros ctx f0 grow held clock osR xfR cells pin mark shadow extra.
 change (implMDA R (HeaderOptional.name resv r text time os xf crc None d) s (DefHeaderArmA.returned F FB R0 d0 m0 sv)
   (DefHeaderCrcA.point F FB r pv hb s7 s10 fr fc ra t0 t1 t2 (wz 0) (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DefHeaderExtraStartA.name_entry m)).
 eapply (DefHeaderNamesA.name resv F FB R0 d0 m0 sv r pv key hb before la lb er text time os xf crc ctx clock osR xfR
   R d s m c [] None 0 s7 s10);[exact grow|exact f0|exact held|].
 split;[exact cells|]. split;[exists [],[],[];repeat split|].
 split;[discriminate|]. split;[discriminate|]. exact (conj pin (conj mark (conj shadow extra))).
Qed.
End Selected.

Section Cases.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Definition extra_present:=forall F FB R0 d0 m0 sv s7 s10 r (before:DS) c key hb la lb er pv s R d m fr fc text time os xf crc
 (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word),
 B.ctx13 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit m0 -> frm0 fc ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R0 R ->
 P.owned F FB d0 m0 sv r pv key hb before [] la lb er R d s m c ->
 0<=time<2^32 -> 0<=Z.of_N os<256 -> 0<=Z.of_N xf<256 ->
 rw_cells psegsAS m hb (DefHeaderLayoutA.layout (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z crc)) ->
 DefHeaderScalarA.saved F m -> DefHeaderByteDriverA.saved_mark F r m ->
 rw_cells psegsAS m (ac_s1 F+DefHeaderCrcA.shadow_slot) [C8(wz(shadow_of(hb+68)))] -> rw_cells psegsAS m (ac_s1 F+80) [C8(wz(hb+32))] ->
 implMDA R (HeaderOptional.optional resv r text time os xf crc true d) s (DefHeaderArmA.returned F FB R0 d0 m0 sv)
  (DefHeaderCrcA.point F FB r pv hb s7 s10 fr fc ra t0 t1 t2 (wz 1) (wz(hb+32)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 DefHeaderExtraStartA.take_entry m).
Lemma cases : extra_present -> DefHeaderExtraFlagA.selected resv.
Proof.
 intros more F FB R0 d0 m0 sv s7 s10 r before c key hb la lb er pv s R d m fr fc text time os xf crc [|]
   ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ctx kit f0 grow held clock osR xfR layout pin mark shadow extra.
 - eapply more;eassumption.
 - eapply selected;eassumption.
Qed.
End Cases.
