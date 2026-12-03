(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU DriverAstrInflateNewGrantedAU DriverAstrNewStreamEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU InflateNewTailWalkA InflateNewLabelsA DriverAstrInflateNewGrantedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseSiteA A_zallocA NewStreamEntryA InitCallerFrames14A A_zsiteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ir2StmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module E:=DriverAstrInflateNewExitAU. Module D:=DriverAstrInflateNewGrantedAU. Module W:=InflateNewTailWalkA. Module L:=InflateNewLabelsA.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Section Allocation.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0 R:footprint)(d0 d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(lo mid:list BvBase.byte)(sv:list word).
Variables (w:Z)(pl:bool)(t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation mask:=(wz(V_A F)).
#[local] Abbreviation reg4:=(wz FB).
#[local] Abbreviation G:=(arm_ctxA F FB).
Definition allocate:= bindD (dsl_zalloc (amallocD resv) DslZlib.Lz (Z.to_N 112)) (fun ok =>
 if negb ok then retD 2 else D.initialize resv w pl).
Definition entry:=MS (arm_regsSAU F FB (wz 2) (wz L.NEW) (wz(ac_gp F))(wz RATP_A) t0 t1 t2 (wz(V_A F)) a1 a2 a3 a4 a5 a6 a7
 (wz(Z.b2z pl))(wz w) s8 s9 s10 mask t3 t4 t5 t6) fr (wz AddrAUS.f_new_stream) fc None m (seg_rom psegsAUS).
Theorem run k (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv):
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> Base.ablk FB (FB+1024) -> length sv=13%nat ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> arm_roomA d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 ->
 E.history F FB R0 d0 m0 k R d m -> 0<=k<=37 -> dinv d -> fpA F R -> MemInvAc LR HP AI G R d s m c ->
 dframeA F FB lo mid sv m -> dfkA FB m -> frm0 fc -> -15<=w<=47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_ok w ->
 implMDA R (allocate d) s (E.result F FB R0 d0 m0 sv) entry.
Proof.
 intros ctx top fake len reserve room kit hist kr di fp inv df fk f0 wr legal.
 unfold entry,arm_regsSAU,allocate,bindD. eapply K.implMDA_bind.
 - eapply (DriverAstrNewStreamEntryAU.call resv F FB R d s m c);[exact ctx|exact top|exact fake|exact fp|exact inv|exact reserve|exact di|reflexivity].
 - intros [ok e] sx Rx ms' (u0 & u1 & u2 & a0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & -> & grown & fp' & valid & mf & above & kept & outcome).
   destruct inv as (la & lb & ee & opened).
   assert (save:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.above F m mx) by (intros B cs low high src;now apply above).
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InitCallerFrames14A.keep F FB R d s m mx c la lb ee lo mid sv LR ctx top fake len opened save kept df fk) as (df' & fk' & pr).
   assert (h:E.history F FB R0 d0 m0 k Rx e mx) by (replace k with (k+0) by lia;eapply E.extend;[exact hist|lia|lia|exact grown|exact pr|exact mf]).
   replace (MState.ret_pc (wz L.NEW)) with (wz L.NEW) by (apply bv_eq;vm_compute;reflexivity).
   destruct ok;cbn [fst snd negb].
   + destruct outcome as (p & A & la' & lb' & er & HA & -> & -> & block & fresh & origin & ready).
     assert (ptr:0<A+16<2^64) by (destruct block as (b & _);pose proof (Base.ablk_lin _ _ b);lia).
     apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply W.allocated;[lia| | |].
     * intros zero;lia.
     * intros nz ->;apply ExecF.evtF_done.
       eapply (D.initialized resv F FB R0 Rx d0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.zgrantA d p 128) sx m0 mx _ lo mid sv p A la' lb' er HA w true u0 u1 u2 b3 b4 b5 b6 b7 s9 s10 u3 u4 u5 u6 fr fc k native);
       first [exact ctx|exact top|exact fake|exact len|exact reserve|exact room|exact kit|exact h|exact kr|exact valid|exact fp'|exact df'|exact fk'|exact f0|exact ready|exact origin|exact fresh|exact wr|exact ptr|exact legal|reflexivity].
     * intros nz ->;apply ExecF.evtF_done.
       eapply (D.initialized resv F FB R0 Rx d0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.zgrantA d p 128) sx m0 mx _ lo mid sv p A la' lb' er HA w false u0 u1 u2 b3 b4 b5 b6 b7 s9 s10 u3 u4 u5 u6 fr fc k native);
       first [exact ctx|exact top|exact fake|exact len|exact reserve|exact room|exact kit|exact h|exact kr|exact valid|exact fp'|exact df'|exact fk'|exact f0|exact ready|exact origin|exact fresh|exact wr|exact ptr|exact legal|reflexivity].
   + destruct outcome as (-> & -> & ordinary). apply K.implMDA_ret.
     eapply W.allocated;[lia| |intros nz;contradiction|intros nz;contradiction].
     intros _. apply ExecF.evtF_done. eapply (E.finish F FB R0 d0 m0 sv k Rx d sx mx c fc lo mid 2 (wz L.NEW) u0 u1 u2 (wz 0) b1 b2 b3 b4 b5 b6 b7 (wz(Z.b2z pl))(wz w) s8 s9 s10 mask u3 u4 u5 u6 fr);
     first [exact h|exact f0|exact ordinary|exact df'|exact fk'|lia].
Qed.
End Allocation.
