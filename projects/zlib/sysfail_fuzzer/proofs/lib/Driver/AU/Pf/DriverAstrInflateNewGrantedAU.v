(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU DriverAstrInflateNewInitializeAU DriverAstrInflateNewReportedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU InflateNewTailWalkA InflateNewLabelsA DriverAstrInflateNewInitializeAU DriverAstrInflateNewReportedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseSiteA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt A_ir2StmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module E:=DriverAstrInflateNewExitAU. Module C:=DriverAstrInflateNewInitializeAU. Module X:=DriverAstrInflateNewReportedAU.
Module W:=InflateNewTailWalkA. Module L:=InflateNewLabelsA.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.
Section Grant.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0 R:footprint)(d0 before d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(lo mid:list BvBase.byte)(sv:list word).
Variables (p:aptrA)(A:Z)(LA LBL:list(aptrA*Z*Z))(er:word)(HA:Z->option Z)(w:Z)(pl:bool).
Variables (t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation q:=(A+16).
#[local] Abbreviation head:=((p,A,128)::LA).
#[local] Abbreviation mask:=(wz(V_A F)).
#[local] Abbreviation reg4:=(wz FB).
#[local] Abbreviation fixed:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA).
Let wb:=if pl then 15 else w.
Let ra:=wz(if pl then L.PLAIN else L.DEEP).
Definition initialize:=bindD (fun d'=>C.model resv d' (if pl then 15 else wb)) (fun '(os,zr)=>X.report resv wb pl zr os).
Definition entry:=C.machine F m A ra t0 t1 t2 (wz(ac_sp F)) (wz(ac_s1 F)) a3 a4 a5 a6 a7
 (wz FB) (wz(shadow_of FB)) reg4 (wz 2) (wz(Z.b2z pl)) (wz w) (wz q) s9 s10 mask t3 t4 t5 t6 fr fc pl w.
Theorem initialized k (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv):
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> arm_roomA d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 ->
 E.history F FB R0 d0 m0 k R d m -> 0<=k<=37 -> dinv d -> fpA F R -> dframeA F FB lo mid sv m -> dfkA FB m -> frm0 fc ->
 MemInvAo fixed HP AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
 d_arena d=(p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
 rw_cells psegsAUS m q I.fresh_zstreamA -> 0<q<2^64 -> -15<=w<=47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_ir2StmtS.ir2_ok w ->
 implMDA R (initialize d) s (E.result F FB R0 d0 m0 sv) entry.
Proof.
 intros ctx top fake len reserve room kit hist kr di fp df fk f0 inv origin arena handles target blocks fresh ptr wr legal.
 pose proof (E.limits F FB R0 d0 m0 k R d m room hist ltac:(lia)) as (ticks & _).
 unfold entry,initialize,bindD. assert (window:(if pl then 15 else wb)=wb) by (unfold wb;destruct pl;reflexivity). rewrite window. eapply K.implMDA_bind.
 - eapply (C.run resv F FB R before d s m c p A LA LBL er HA lo mid sv);
    first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserve|exact inv|exact origin|exact arena|exact handles|exact target|exact blocks|exact di|exact f0|exact fresh|exact df|exact fk|exact legal|solve [lia]|solve [destruct pl;reflexivity]].
 - intros [[os zr] e] sx Rx ms' (grow & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & frx & fcx & mx & -> & f0' & vr & fp' & df' & fk' & kept & valid & mf & outcome).
   cbn [fst snd]. assert (h:E.history F FB R0 d0 m0 (k+1) Rx e mx) by (eapply E.extend;[exact hist|lia|lia|exact grow|exact kept|exact mf]).
   apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
   unfold ra,wb in *. destruct pl. all:cbv iota beta in *. 
   + replace (MState.ret_pc (wz L.PLAIN)) with (wz L.PLAIN) by (apply bv_eq;vm_compute;reflexivity). eapply W.plain_note. apply ExecF.evtF_done.
     eapply (X.reported resv F FB R0 Rx d0 e sx m0 mx c lo mid sv p A LA LBL er HA);
       first [exact native|exact ctx|exact top|exact fake|exact len|exact reserve|exact room|exact kit|exact h|exact valid|exact fp'|exact df'|exact fk'|exact f0'|exact ptr|exact vr|exact outcome|lia].
   + replace (MState.ret_pc (wz L.DEEP)) with (wz L.DEEP) by (apply bv_eq;vm_compute;reflexivity). eapply W.deep_note. apply ExecF.evtF_done.
     eapply (X.reported resv F FB R0 Rx d0 e sx m0 mx c lo mid sv p A LA LBL er HA);
       first [exact native|exact ctx|exact top|exact fake|exact len|exact reserve|exact room|exact kit|exact h|exact valid|exact fp'|exact df'|exact fk'|exact f0'|exact ptr|exact wr|exact vr|exact outcome|lia].
Qed.
End Grant.
