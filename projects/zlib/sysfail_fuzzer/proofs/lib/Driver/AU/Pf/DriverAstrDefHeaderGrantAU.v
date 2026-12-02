(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrNewStreamStateAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NewStreamStateA ArmFrameKitSA AFpZoneSAU A_sitesA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Grant.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc)
 (la lb:list(aptrA*Z*Z))(er:word)(n:Z).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Variables (ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Definition outcome (ok:bool) (dx:DS)(sx:PStateA)(Rx:footprint)(mx:mem)(b0:word) :=
 match ok with
 | false=>dx=d /\ b0=wz 0 /\ MemInvAo LR HP AI G Rx dx sx mx c la lb er
 | true=>exists p a, dx=FilingModel.grant d p (16+n) /\ b0=wz(a+16) /\
     d_live d+(16+n)<=4194304 /\
     MemInvAo LR HP AI G Rx dx sx mx (set_arena c a (mv_live c+(16+n))) ((p,a,16+n)::la) lb er /\
     LR mx d (pws c) la lb /\
     rw_cells psegsAUS mx (a+16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
 end.
Definition post (r:bool*DS) sx Rx ms :=
 exists (b0 b1 b2 a0 a1 a2' a3' a4' a5' a6' a7' y3 y4 y5 y6:word) (mx:mem),
 ms=MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) b0 b1 b2 s0 s1 a0 a1 a2' a3' a4' a5' a6' a7'
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6) fr (MState.ret_pc ra) fc None mx (seg_rom psegsAUS) /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ fpA F Rx /\ dinv(snd r) /\
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zsite_commonA AI G s sx d la lb sp m mx er /\ outcome (fst r) (snd r) sx Rx mx a0.
Lemma call : 0<=n<=256 -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> fpA F R ->
 MemInvAo LR HP AI G R d s m c la lb er -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> dinv d ->
 implMDA R (DslPrimD.dsl_zalloc (amallocD resv) DslZlib.Lz (Z.to_N n) d) s post
  (MS (mkR ra (wz sp) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz(V_A F)) (wz n) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_zalloc) fc None m (seg_rom psegsAUS)).
Proof.
 intros size ctx top fake fp inv reserve di.
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
 assert (closed:MemInvAc LR HP AI G R d s m c) by (apply MemInvAc_iff;now exists la,lb,er).
 replace sp with (ac_s1 F-0) at 1 by (unfold sp;lia).
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (DriverAstrRetainedGrantAU.call resv F FB R d s m c n 0 la lb er);first [exact ctx|exact top|exact fake|exact fp|exact inv|exact reserve|lia|reflexivity].
 - intros [ok dx] sx Rx ms (grow & b0 & b1 & b2 & a0 & a1 & a2' & a3' & a4' & a5' & a6' & a7' & y3 & y4 & y5 & y6 & mx & back & common & hull & branch).
   rewrite Z.sub_0_r in *. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ grow) as grown.
   assert (fpx:fpA F Rx) by (change (fpA G Rx);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact grown|exact fp]).
   exists b0,b1,b2,a0,a1,a2',a3',a4',a5',a6',a7',y3,y4,y5,y6,mx.
   split;[exact back|]. split;[exact grown|]. split;[exact fpx|]. cbn [fst snd]. destruct ok.
   + destruct branch as (p & a & -> & -> & block & live & vat & rel & wf & chain & scratch & heap & original & zeros & _).
     split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zgrantA_dinv;[exact di|lia|exact live]|]. split;[exact common|]. exists p,a.
     split;[reflexivity|]. split;[reflexivity|]. split;[exact live|]. split;[|exact (conj original zeros)].
     eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrNewStreamStateAU.close G d s sx R Rx m mx c la lb er sp site inv grow hull common);
       first [exact vat|exact rel|exact wf|exact chain|exact scratch|exact heap|solve [intros h;exact h]|reflexivity|idtac].
     eapply (DriverAstrStreamLawsAU.arena);[reflexivity|reflexivity|reflexivity|reflexivity|exact original].
   + destruct branch as (-> & -> & vat & chain & scratch & heap & original). split;[exact di|]. split;[exact common|].
     split;[reflexivity|]. split;[reflexivity|].
     exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrNewStreamStateAU.refused G d s sx R Rx m mx c la lb er sp site inv grow hull common vat chain scratch heap original).
Qed.
End Grant.
