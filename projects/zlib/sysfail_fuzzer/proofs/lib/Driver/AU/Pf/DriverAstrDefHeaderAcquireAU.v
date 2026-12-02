(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWantDefRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantResultAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DefHeaderEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantDefRunA WantSlotA WantResultA DriverRuntimeKitA DriverDispatchA DriverCloseSiteA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Section Acquire.
Context {rc:runConstT}.
Variables (resv:list(Z*Z))(native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv)(F:actxA)(FB:Z)(R:footprint)(d:DS)(s:PStateA)(m:mem)(c:vmc).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F.
Variables (lo mid:list BvBase.byte)(sv:list word) (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6:word)(fr:bvmap 5 word)(fc:bv 32).
Definition selected r s' R' ms := exists lo' mid',
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.post_at F FB (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.returned) s0 (wz sp) s2 s3 s4 s5 s6 s7 s8 s9 s10 (wz (V_A F)) lo' mid' sv true 21 R d m r s' R' ms.
Lemma acquire : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
 fpA F R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> MemInvAc LR HP AI G R d s m c -> dframeA F FB lo mid sv m -> dfkA FB m ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> dinv d -> 0<zlength (d_prog d) -> d_alloc_n d+20<2^31 -> d_out_bytes d+239*6<2^63 -> frm0 fc ->
 implMDA R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def (amallocD resv) afreeD psa_so set_so_psa d) s selected
 (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz sp)
    a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8
    s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.entry) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top fake len fp reserve inv df fk kit di prog ticks space f0.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.cell F FB R d s m c lo mid sv ctx top fp inv df) as (w & _ & old & _ & range & _).
 pose proof inv as (la & lb & er & opened).
 pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
 pose proof ctx as (_ & floor & depth & ceiling & up & _). pose proof (@ATOP_hi rc). pose proof (@ATOP_lo rc).
 assert (bounds:0<=sp /\ sp+224<=2^47) by (unfold sp,ARM_STACK_A,SAU_DS_FRAME in *;lia).
 apply B.implMDA_prefix13. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.start;[exact (proj1 bounds)|exact (proj2 bounds)|exact mi|exact old|exact range|].
 intros mx mu mono valid zero. apply ExecF.evtF_done.
 replace (sp+120) with (sp+112+8) in mu by lia.
 destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.write F FB R d s m c lo mid sv 0 mx ctx top fake len fp inv df fk mu mono valid zero)
    as (invx & ((lo' & mid' & dfx) & _) & fkx & pres).
 assert (kitx:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx).
 { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep G (winArmSAU F FB) m mx kit pres). apply (B.minvc_glob13 LR HP AI G R d s mx c);exact invx. }
 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
 - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantDefRunAU.call_at true F FB R d s mx c (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.returned) t0 t1 t2 s0 (wz sp) s2 s3 s4 s5 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6 fr fc lo' mid' sv resv native a2 a3 a4 a5 a6 a7);
    first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserve|exact invx|exact dfx|exact fkx|exact kitx|exact di|exact prog|exact ticks|exact space|exact f0].
 - intros r sx Rx ms post. exists lo',mid'. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.extend_at F FB (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DefHeaderEntryA.returned) s0 (wz sp) s2 s3 s4 s5 s6 s7 s8 s9 s10 (wz (V_A F)) lo' mid' sv true 0 21 21 R R Rx d d m mx);
    first [exact post|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|exact pres|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA;[lia|pose proof (vw_cur _ (di_wf _ di));lia]|lia].
Qed.
End Acquire.
