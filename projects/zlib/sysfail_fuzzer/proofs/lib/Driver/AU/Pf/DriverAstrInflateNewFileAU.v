(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCloseSiteAU DriverAstrInflateNewExitAU DriverAstrStreamInsertionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRuntimeHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateNewExitAU InflateNewTailWalkA InflateNewLabelsA RuntimeHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA SpillFrameAU DriverRuntimeKitA DriverCloseDepthA DriverCloseSiteA AcquireReturnA RuntimeInsertionA PendingStreamA ASpPresSAU A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module E:=DriverAstrInflateNewExitAU. Module W:=InflateNewTailWalkA. Module L:=InflateNewLabelsA.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Section File.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(F:actxA)(FB:Z)(R0 R:footprint)(d0 d:DS)(s:PStateA)(m0 m:mem)(c:vmc)(lo mid:list BvBase.byte)(sv:list word).
Variables (q wb:Z)(pl:bool)(z:zstrm)(st:InflateState.inflate_state)(nb:list (N*(aptrA*Z))).
Variables (t0 t1 t2 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
#[local] Abbreviation G:=(arm_ctxA F FB).
#[local] Abbreviation sp:=(ac_s1 F).
#[local] Abbreviation o:=(ZO_inf z st).
#[local] Abbreviation n:=(wb+64).
#[local] Abbreviation rep:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.pending o q n nb).
#[local] Abbreviation frame:=(CB 96 lo :: C8 (wz FB) :: CB 16 mid :: map C8 sv).
#[local] Abbreviation kill:=(@DslZlibDS.z_killS PStateA aptrA (ZArmsModelSA.ZKDA resv)(ZArmsModelSA.ZKIA resv)(ZArmsModelSA.ZKGA resv)).
Theorem file k (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv):
 actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> arm_roomA d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 ->
 E.history F FB R0 d0 m0 k R d m -> 0<=k<=40 -> dinv d -> fpA F R -> MemInvAc rep HP AI G R d s m c ->
 dframeA F FB lo mid sv m -> dfkA FB m -> frm0 fc -> 0<q<2^64 -> 0<=n<2^64 ->
 implMDA R (bindD (dsl_hput DslZlib.Lz kill 4 (Some o) n) (fun _=>retD 0) d) s (E.result F FB R0 d0 m0 sv)
 (MS (arm_regsSAU F FB (wz 0) (wz L.PUT) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz(V_A F)) (wz 4) (wz q) (wz n) a4 a5 a6 a7
    (wz (Z.b2z pl)) (wz wb) (wz q) s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_hput) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake len reserve room kit0 hist kr di fp inv df fk f0 ptr hn.
 pose proof (E.limits F FB R0 d0 m0 k R d m room hist kr) as (ticks & _ & prog).
 pose proof (E.runtime F FB R0 d0 m0 rep k R d s m c hist kit0 inv) as kit.
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ kit) as [[_ [_ locale]] _].
 apply MemInvAc_iff in inv as (la & lb & er & opened).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site. pose proof ctx as (align & _).
 assert (size:sp+Z.of_nat(cells_size frame)=ac_sp F).
 { revert len;generalize sv;intros xs l;do 13 (destruct xs as [|? xs];[discriminate l|]);destruct xs;[|discriminate l].
   change (sp+224=ac_sp F);unfold SAU_DS_FRAME in top;lia. }
 unfold bindD. eapply K.implMDA_bind.
 - unfold arm_regsSAU. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRuntimeHandleAU.insert_handle resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth rep G R d s m c la lb er 4 o q n sp frame);
   first [exact (DriverAstrStreamInsertionAU.laws resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth (DriverAstrCloseSiteAU.fixed resv native) o q n nb ptr)|exact site|exact fp|exact opened|exact di|exact prog|exact df|exact size|exact locale|exact kit|exact reserve|exact ticks|exact f0|exact hn|reflexivity|idtac].
   + change (sp<=ac_sp F-32);unfold SAU_DS_FRAME in top;lia.
   + unfold SAU_DS_FRAME in top;Z.div_mod_to_equations;lia.
   + change (ac_sp F-131072+49152+64<=sp);unfold SAU_DS_FRAME in top;lia.
   + discriminate.
   + intros bs [same|same];discriminate.
   + unfold GzCloseM.GZCLOSE_TICKS_S;lia.
 - intros [slot e] s' R' ms' (grow & ra & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & dk & cx & -> & good & closed & marked & pres & chosen & killed & ok & new_handle & valid & _).
   assert (fk':dfkA FB mx).
   { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dfkA_presSA AI F FB);[eapply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA rep HP AI F FB R d s m c la lb er ctx opened))| |exact fk|exact pres].
     exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ fake))). }
   assert (mf:ArmKitPA.mfSA 15 d e).
   { rewrite new_handle. eapply FilingModel.filed;[pose proof (vw_cur _ (di_wf _ di));lia|].
     replace (FilingModel.cursor d) with (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d)) by (unfold FilingModel.cursor,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA;destruct (d_fe d<=?d_pc d);reflexivity).
     exact killed. }
   assert (h:E.history F FB R0 d0 m0 (k+15) R' e mx).
   { eapply E.extend;[exact hist|lia|lia|exact grow| |exact mf]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken;[exact pres|intros x H;right;exact H]. }
   apply K.implMDA_ret. replace (MState.ret_pc(wz L.PUT)) with (wz L.PUT) by (apply bv_eq;vm_compute;reflexivity).
   apply W.filed. apply ExecF.evtF_done. eapply (E.finish F FB R0 d0 m0 sv (k+15) R' e s' mx cx fc' lo mid 0 ra u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 (wz (Z.b2z pl)) (wz wb) (wz q) s9 s10 s11 u3 u4 u5 u6 fr');[exact h|lia|exact good|lia|exact closed|exact marked|exact fk'].
Qed.
End File.
