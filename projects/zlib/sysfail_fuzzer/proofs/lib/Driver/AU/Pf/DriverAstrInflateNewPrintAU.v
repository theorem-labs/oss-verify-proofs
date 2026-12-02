(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateNewNoteA DriverAstrInflateNewExitAU InflateNewLabelsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflateNewWords.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module E:=DriverAstrInflateNewExitAU. Module L:=InflateNewLabelsA.
Module N:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Section Print.
Context {rc:runConstT}.
Variable rep:mem->DS->list Z->list(aptrA*Z*Z)->list(aptrA*Z*Z)->Prop.
Variables (F:actxA)(FB:Z)(R0 R:footprint)(d0 d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(lo mid:list BvBase.byte)(sv:list word).
Variables (wb pv v:Z)(pl:bool)(t0 t1 t2 a5 a6 a7 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation mask:=(wz(V_A F)).
#[local] Abbreviation reg r ra u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6:=
 (arm_regsSAU F FB (wz r) ra (wz(ac_gp F))(wz RATP_A) u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 (wz(Z.b2z pl))(wz wb)(wz pv) s9 s10 mask u3 u4 u5 u6).
Definition entry:=MS (reg v (wz L.NOTE) t0 t1 t2 (wz(V_A F)) (wz L.FORMAT) (wz wb) (wz (Z.b2z pl)) (wz v) a5 a6 a7 t3 t4 t5 t6)
 fr (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS).
Let line:=InflateNewWords.line wb (Z.b2z pl) v.
Let after:=N.vnote_dA true line d.
Let cell:=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line)).
Theorem print k (next:MD PStateA aptrA zt zobj Z):
 N.note_siteA_stmt rep HP AI -> actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 arm_roomA d0 -> E.history F FB R0 d0 m0 k R d m -> 0<=k<=38 -> dinv d -> fpA F R -> MemInvAc rep HP AI G R d s m c ->
 dframeA F FB lo mid sv m -> dfkA FB m -> frm0 fc -> -2^31<=wb<2^31 -> -2^31<=v<2^31 ->
 (forall s' R' mx u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc',
 E.history F FB R0 d0 m0 (k+1) R' after mx -> dinv after -> fpA F R' -> MemInvAc rep HP AI G R' after s' mx cell ->
 dframeA F FB lo mid sv mx -> dfkA FB mx -> frm0 fc' -> munch (N.noteWA G (ac_s1 F)) m mx ->
 implMDA R' (next after) s' (E.result F FB R0 d0 m0 sv)
 (MS (reg v (wz L.NOTE) u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6) fr' (wz L.NOTE) fc' None mx (seg_rom psegsAUS))) ->
 implMDA R (bindD (znote psa_so set_so_psa line) (fun _=>next) d) s (E.result F FB R0 d0 m0 sv) entry.
Proof.
 intros write ctx top fake len room hist kr di fp inv df fk f0 wbr vr done.
 pose proof (E.limits F FB R0 d0 m0 k R d m room hist ltac:(lia)) as (_ & space & _).
 unfold bindD;eapply K.implMDA_bind.
 - unfold entry,arm_regsSAU;apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateNewNoteA.call rep F FB R d s m c sv lo mid wb (Z.b2z pl) v);
   first [assumption|destruct pl;cbn;lia].
 - intros [tt' e] s' R' ms' (grow & eq & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & -> & good & fp' & closed & frame & fk' & kept & valid & mf & mu & mono).
   cbn [snd fst] in *;subst e. replace (MState.ret_pc(wz L.NOTE)) with (wz L.NOTE) by (apply bv_eq;vm_compute;reflexivity).
   eapply done;[eapply E.extend;[exact hist|lia|lia|exact grow|exact kept|exact mf]|exact valid|exact fp'|exact closed|exact frame|exact fk'|exact good|exact mu].
Qed.
End Print.
