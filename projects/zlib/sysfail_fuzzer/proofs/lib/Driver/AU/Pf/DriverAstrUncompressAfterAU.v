(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressKeepAU DriverAstrUncompressNativePostAU DriverAstrUncompressPrintAU DriverAstrUncompressScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells MState Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressNativePostAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require UncompressWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressScopeAU DriverAstrUncompressPrintAU DriverAstrUncompressKeepAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module D := DriverAstrUncompressNativePostAU.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation ok := (Z_to_bv 8 0).
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressWalkAU.
#[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation DS := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Section Return.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variable close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Lemma finish F fb R0 R d0 d s m0 m sv rcv ticks ms fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s9 s10 s11 t3 t4 t5 t6 fr :
  Arm.ctx02 resv F fb sv -> D.live F fb R d s m sv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m ->
  Arm.room02 d0 ticks d -> 0<=ticks<=64 -> frm0 fc -> -2^31<=rcv<2^31 ->
  ms=MS (arm_regsSAU F fb (wz (fb+352)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 (wz (rcv mod 2^64)) s9 s10 s11 t3 t4 t5 t6) fr (wz Walk.SA2_TAIL) fc None m (seg_rom segs) ->
  evtF segs R (fun ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R /\
    arm_postSAU LR HP AI F fb 2%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) (ZArmsD.rc_okZ rcv,d) s R ms') ms.
Proof.
  intros context (_ & _ & c & cl & size & slot) grow pres room budget round signed ->.
  eapply (DriverAstrUncompressScopeAU.exit_arm resv F fb R0 R d0 d s m0 m c sv cl rcv (rcv mod 2^64) ticks);
    [exact context|exact size|exact slot|exact grow|exact pres|exact room|exact budget|exact round|apply Z.mod_pos_bound;lia|apply Arm.rc_exit02;exact signed].
Qed.
Lemma from_join F FB RNG RNG6 d d6 st6 m m6 sv rcv out dl' ai ao (two:bool) n used fc6 ms :
  Arm.ctx02 resv F FB sv -> D.output F FB RNG6 d6 st6 m6 sv rcv out dl' ->
  Arm.cells02 F FB RNG6 m6 ai ao (wz dl') (wz used) ok ok -> Arm.room02 d 32 d6 ->
  0<=n<2^64 -> 0<=used<2^64 -> 0<=dl'<2^64 -> -2^31<=rcv<2^31 -> frm0 fc6 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG6 ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m6 ->
  Arm.ret02 F FB (wz (FB+352)) Walk.SA2_J (wz (rcv mod 2^64)) (wz (FB+384)) (wz n) (wz Walk.SA2_AUI8)
    (wz (Z.b2z two)) (wz Walk.SA2_AUI10) (wz (V_A F)) fc6 m6 ms ->
  impl RNG6 (bindD (Arm.mNT02 two n used rcv) (fun _ =>
    bindD (if ((rcv =? 0) && (dl' <=? 16384))%bool then bindD (Arm.mRP02 rcv out) (fun _ => Arm.mKP02 resv out) else retD tt)
      (fun _ => retD (ZArmsD.rc_okZ rcv))) d6) st6
    (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG R' /\
      arm_postSAU LR HP AI F FB 2%N d m sv (wz (ac_gp F)) (wz RATP_A) r s' R' ms') ms.
Proof.
  intros CTX OUTJ CJ RMJ NR USR DLR' RCR FRM6 FKJ PRJ RT6.
  destruct RT6 as (ra6 & x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & FR6 & ->).
  pose proof CJ as (MEMJ & AIR & AOR & _ & _ & _ & FB47 & FB8 & _ & _ & _ & C384J & _ & R384J & _).

  apply Arm.implMDA_prefix02. try unfold arm_regsSAU.
  eapply (Walk.sa2_s9 _ RNG6 FB (wz (used)) m6 FR6 fc6);
    [lia| exact FB8| exact MEMJ| exact C384J| exact R384J|].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
  eapply Arm.implMDA_bindD02.
  { eapply (DriverAstrUncompressPrintAU.note resv F FB RNG6 d d6 st6 m6 sv rcv out dl' ai ao (wz (used)) two (n)
              (used) (rcv mod 2^64));
      [exact CTX| exact OUTJ| exact CJ| exact RMJ| exact RCR| reflexivity| lia| exact USR| exact FRM6]. }
  cbv beta. intros nr d7 st7 RNG7 ms7 PO7. cbn [fst snd] in PO7. unfold Arm.live_post02 in PO7.
  destruct PO7 as (FK7 & a07 & fc7 & m7 & wdl7 & wsl7 & RT7 & FRM7 & A0R7 & OUT7 & C7 & PR7 & RM7 & WDL7).
  subst wdl7.
  destruct RT7 as (ra7 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & FR7 & ->).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FKJ FK7) as FK07.
  pose proof (Arm.presFA_trans02 AI _ _ _ _ _ PRJ PR7) as PR07.
  pose proof C7 as (MEM7 & _ & _ & _ & CSO7 & RIMG7 & _ & _ & _ & _ & C352_7 & _ & R352_7 & _).

  apply Arm.implMDA_prefix02. try unfold arm_regsSAU.
  eapply (Walk.sa2_s10 _ RNG7 FB (rcv mod 2^64) dl' ao m7 FR7 fc7);
    [lia| exact FB8| apply Z.mod_pos_bound; lia| lia| lia| exact MEM7| exact C352_7| exact CSO7| exact R352_7| exact RIMG7
    | | |].
  +
    intros NZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    assert (RNZ : rcv <> 0) by (intros ->; apply NZ; reflexivity).
    rewrite (proj2 (Z.eqb_neq rcv 0) RNZ). cbn [andb].
    apply (Arm.implMDA_pure_bindD02 RNG7 _ _ tt); [intros s0; reflexivity|]. cbv beta.
    apply (Arm.implMDA_run02 RNG7 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
      [intros s0; reflexivity|].
    cbv beta.
    eapply (finish F FB RNG RNG7 d d7 st7 m m7 sv rcv 33);
      [exact CTX|exact (proj1 OUT7)|exact FK07|exact PR07|exact RM7|lia|exact FRM7|exact RCR|reflexivity].
  +
    intros RZ GT. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    pose proof (Arm.mod64_zero02 rcv RCR RZ) as RC0.
    rewrite (proj2 (Z.eqb_eq rcv 0) RC0), (proj2 (Z.leb_gt dl' 16384) GT). cbn [andb].
    apply (Arm.implMDA_pure_bindD02 RNG7 _ _ tt); [intros s0; reflexivity|]. cbv beta.
    apply (Arm.implMDA_run02 RNG7 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
      [intros s0; reflexivity|].
    cbv beta.
    eapply (finish F FB RNG RNG7 d d7 st7 m m7 sv rcv 33);
      [exact CTX|exact (proj1 OUT7)|exact FK07|exact PR07|exact RM7|lia|exact FRM7|exact RCR|reflexivity].
  +
    intros RZ LE. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    pose proof (Arm.mod64_zero02 rcv RCR RZ) as RC0.
    rewrite (proj2 (Z.eqb_eq rcv 0) RC0), (proj2 (Z.leb_le dl' 16384) LE). cbn [andb].
    eapply Arm.implMDA_bindD02 with (Q1 := fun r s' RNG' ms' =>
      DriverAstrUncompressKeepAU.returned F FB RNG7 d m7 sv (wz (FB+384)) (wz n) (wz (rcv mod 2^64)) (wz (Z.b2z two))
        (wz Walk.SA2_AUI10) (wz (V_A F)) r s' RNG' ms').
    { eapply Arm.implMDA_bindD02.
      { eapply (DriverAstrUncompressPrintAU.report resv F FB RNG7 d d7 st7 m7 sv rcv out dl' ai ao wsl7);
          [exact CTX| exact OUT7| exact C7| exact RM7| exact RC0| lia| exact FRM7]. }
      cbv beta. intros rr d8 st8 RNG8 ms8 PO8. cbn [fst snd] in PO8. unfold Arm.live_post02 in PO8.
      destruct PO8 as (FK8 & a08 & fc8 & m8 & wdl8 & wsl8 & RT8 & FRM8 & A0R8 & OUT8 & C8 & PR8 & RM8 & WDL8).
      subst wdl8.
      destruct RT8 as (ra8 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & FR8 & ->).
      pose proof C8 as (MEM8 & _ & _ & _ & CSO8 & RIMG8 & _ & _ & _ & _ & C352_8 & _ & R352_8 & _).

      apply Arm.implMDA_prefix02. unfold arm_regsSAU.
      eapply (Walk.sa2_s11 _ RNG8 FB dl' ao m8 FR8 fc8);
        [lia| exact FB8| lia| lia| exact MEM8| exact C352_8| exact CSO8| exact R352_8| exact RIMG8|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
      { eapply (DriverAstrUncompressKeepAU.keep resv close F FB RNG8 d d8 st8 m8 sv rcv out dl' ai ao wsl8);
          [exact CTX| exact OUT8| exact C8| exact RM8| exact RC0| lia| exact FRM8]. }
      intros r9 sx Rx msx (grow & a09 & fc9 & m9 & RT9 & FRM9 & live9 & kept9 & RM9).
      split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK8 grow)|].
      exists a09,fc9,m9. exact (conj RT9 (conj FRM9 (conj live9 (conj (Arm.presFA_trans02 AI _ _ _ _ _ PR8 kept9) RM9)))). }
    cbv beta. intros kr d9 st9 RNG9 ms9 (FK9 & a09 & fc9 & m9 & RT9 & FRM9 & LIVE9 & PR9 & RM9).
    destruct RT9 as (ra9 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & FR9 & ->).
    apply (Arm.implMDA_run02 RNG9 _ (fun d0 : DS => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv, d0)));
      [intros s0; reflexivity|].
    cbv beta.
    eapply (finish F FB RNG RNG9 d d9 st9 m m9 sv rcv 64);
      [exact CTX|exact LIVE9|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK07 FK9)|
       exact (Arm.presFA_trans02 AI _ _ _ _ _ PR07 PR9)|exact RM9|lia|exact FRM9|exact RCR|reflexivity].
Qed.
End Return.
