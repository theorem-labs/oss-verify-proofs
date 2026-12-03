(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Frame Tac RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation wz := (Z_to_bv 64).
Module B := DriverAstrInflateBackFrameAU.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Pres := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.
Section Exit.
Context {rc:runConstT}.
Variables (F:actxA) (fb:Z) (sv:list word) (R0:footprint) (d0:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (m0:mem).
Definition result (r:Z*dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) sx Rx ms :=
 Zone.fpk (ac_L F) R0 Rx /\ arm_postSAU LR HP AI F fb 24%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r sx Rx ms.
Variables (cl:list cell) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Lemma exit R d s m c status ticks :
 actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024) ->
 length sv=13%nat -> cells_size cl=192%nat -> B.frame F fb R d s m c sv cl 0 -> frm0 fc ->
 Zone.fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m -> mfSA ticks d0 d -> 0<=ticks<=64 -> 0<=status<=2 ->
 evtF psegsAUS R (result (status,d) s R)
  (MS (arm_regsSAU F fb (wz status) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
       s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_step+0x3e24)) fc None m (seg_rom psegsAUS)).
Proof.
 intros ctx top block len size slot frm zone before mf bound rc_range.
 eapply B.poison;[exact ctx|exact top|exact block|exact len|rewrite size;reflexivity|exact slot|].
 intros mx fp mem (lo & mid & stack) fake after _;apply evtF_done;split;[exact zone|].
 exists ra,t0,t1,t2,(wz (-8)),a1,a2,a3,a4,a5,a6,a7,s6,s7,s8,s9,s10,s11,t3,t4,t5,t6,fr,fc,mx,lo,mid.
 split;[reflexivity|]. split;[exact frm|]. split;[exact rc_range|]. split;[exists c;exact mem|].
 split;[exact stack|]. split;[exact fake|]. split;[eapply Pres.presFA_trans;[exact before|exact after]|].
 destruct mf;constructor;try assumption;unfold ARM_TICKS_MAX,ARM_OUT_MAX,ARM_NOTES_MAX;lia.
Qed.
Lemma widen m mx :
 presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m mx -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m mx.
Proof. intro kept;eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept];intros x old;right;exact old. Qed.
End Exit.
