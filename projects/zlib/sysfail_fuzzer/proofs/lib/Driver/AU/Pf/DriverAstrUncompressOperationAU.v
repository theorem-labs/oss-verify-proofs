(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrUncompressAfterAU DriverAstrUncompressControlAU DriverAstrUncompressInputReturnAU DriverAstrUncompressNativePostAU DriverAstrUncompressStagePostAU DriverAstrUncompressStagingAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressNativePostAU UncompressArmAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require UncompressWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressStagingAU DriverAstrUncompressStagePostAU DriverAstrUncompressControlAU DriverAstrUncompressInputReturnAU DriverAstrUncompressAfterAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverSlotsA DriverCallerFrameA DriverStackOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslRunD.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module D := DriverAstrUncompressNativePostAU.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation wz := (Z_to_bv 64).
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressWalkAU.
Section Driver.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variable close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Theorem operation : DriverAstrOperationsAU.at_dispatch resv 2%N.
Proof.
  unfold DriverAstrOperationsAU.at_dispatch. intros until m.
  intros AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM sys GZR entry.
  lazymatch type of GZR with
  | _ /\ _ => destruct DF as (DF & free & caller);destruct GZR as (GZR & absent);rename entry into kit
  | _ => destruct entry as (kit & unwind & free & caller)
  end.
  apply proj1 in free.
  assert (CTX : Arm.ctx02 resv F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
  destruct MI as (c & closed). pose proof closed as (la & lbl & er & opened).
  pose proof opened as (_ & _ & _ & _ & (ZTI & ZTO & _) & _).
  assert (RM0 : Arm.room02 d 0 d).
  { pose proof ROOM as ((PCFE & _) & _). exact (conj ROOM (conj GZR (conj (mf_reflA 0 d ltac:(lia) PCFE) DI))). }
  change (dtD_step _ 2%N d) with
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress (amallocD resv) afreeD psa_so set_so_psa d).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress. cbv beta zeta.
  apply (Arm.implMDA_pure_bindD02 RNG _ _ (d_t d));[intros s0;reflexivity|]. cbv beta. rewrite ZTI,ZTO;cbn [andb negb].
  eapply Arm.implMDA_bindD02.
  { eapply (DriverAstrUncompressStagingAU.run_staging RNG FR fc (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
        _ s7 s8 s9 _ t3 t4 t5 t6 ra F FB d s c sv lo mid m);
      [exact AOK|exact ESP|exact BK|exact LSV|exact FPA|exact closed|exact DF|exact DK|exact DI|exact (proj2 ROOM)]. }
  cbv beta. intros inb d2 st2 RNG2 ms2 (ai & ao & _ & _ & staged).
  pose proof (DriverAstrUncompressStagePostAU.after resv F FB RNG d d s sv m ai ao inb d2 st2 RNG2 ms2 FR fc s7 s9
    CTX RM0 FRM kit free staged) as PO2. unfold Arm.live_post02 in PO2.
  destruct PO2 as (FK2 & n & fc2 & m2 & wdl2 & wsl2 & RT2 & FRM2 & NR & IN2 & C2 & PR02 & RM2 & PN). subst n.
  destruct RT2 as (ra2 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR2 & ->).
  pose proof C2 as (_ & AIR & AOR & _ & _ & _ & FB47 & FB8 & _).
  apply Arm.implMDA_prefix02. unfold arm_regsSAU.
  eapply (Walk.sa2_s3 _ RNG2 m2 FR2 fc2).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
  eapply Arm.implMDA_bindD02.
  { eapply (DriverAstrUncompressControlAU.bounded resv F FB RNG2 d d2 st2 m2 sv inb ai ao wdl2 wsl2); [exact CTX| exact IN2| exact C2| exact RM2| exact FRM2]. }
  cbv beta. intros dl d3 st3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold Arm.live_post02 in PO3.
  destruct PO3 as (FK3 & u & fc3 & m3 & wdl3 & wsl3 & RT3 & FRM3 & UR & IN3 & C3 & PR3 & RM3 & U65 & DLE).
  destruct RT3 as (ra3 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & FR3 & ->).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK2 FK3) as FK03.
  pose proof (Arm.presFA_trans02 AI _ _ _ _ _ PR02 PR3) as PR03.
  pose proof C3 as (MEM3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & C352_3 & C384_3 & R352_3 & R384_3 & _).
  apply Arm.implMDA_prefix02. unfold arm_regsSAU.
  eapply (Walk.sa2_s4 _ RNG3 FB (V_A F) u (zlength inb) wdl3 wsl3 m3 FR3 fc3);
    [lia| exact FB8| lia| lia| exact MEM3| exact C352_3| exact C384_3| exact R352_3| exact R384_3|].
  intros m4 MU4 WM4 MI4 D352 D384 y11 y12. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
  destruct (DriverAstrUncompressInputReturnAU.store resv F FB RNG3 d3 st3 m3 m4 sv ai ao wdl3 wsl3 inb _ _ CTX IN3 C3 MU4 WM4 MI4 D352 D384) as (IN4 & C4 & PR4).
  pose proof (Arm.presFA_trans02 AI _ _ _ _ _ PR03 PR4) as PR04.
  eapply Arm.implMDA_bindD02.
  { eapply (DriverAstrUncompressControlAU.flag resv F FB RNG3 d d3 st3 m4 sv inb ai ao); [exact CTX| exact IN4| exact C4| exact RM3| exact FRM3]. }
  cbv beta. intros two d5 st5 RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold Arm.live_post02 in PO5.
  destruct PO5 as (FK5 & fv & fc5 & m5 & wdl5 & wsl5 & RT5 & FRM5 & FVR & IN5 & C5 & PR5 & RM5 & FVE & W5a & W5b).
  subst fv wdl5 wsl5.
  destruct RT5 as (ra5 & flag_reg0 & flag_reg1 & flag_reg2 & flag_reg3 & flag_reg4 & flag_reg5 & flag_reg6 & flag_reg7 & flag_reg8 & flag_reg9 & flag_reg10 & flag_reg11 & flag_reg12 & flag_reg13 & FR5 & ->).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK03 FK5) as FK05.
  pose proof (Arm.presFA_trans02 AI _ _ _ _ _ PR04 PR5) as PR05.
  pose proof C5 as (MEM5 & _ & _ & CSI5 & CSO5 & RIMG5 & _).
  assert (DLR : 0 <= Z.of_N dl <= 16384) by (rewrite DLE;first [lia|pose proof (Z.mod_pos_bound u 16385 ltac:(lia));lia]).
  rewrite <- DLE in C5.
  apply Arm.implMDA_prefix02. unfold arm_regsSAU.
  eapply (Walk.sa2_s5 _ RNG5 ai ao (Z.b2z two) m5 FR5 fc5);
    [lia| lia| exact FVR| exact MEM5| exact CSI5| exact CSO5| exact RIMG5| |].
  - intros off. assert (decision:two=false) by (destruct two;[cbn in off;discriminate|reflexivity]).
    subst two. eapply (Walk.sa2_s8 _ RNG5 m5 FR5 fc5). apply evtF_done. eapply Arm.implMDA_bindD02.
    { eapply (D.call resv F FB RNG5 m5 FR5 fc5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false (Z.of_N dl) ai ao inb d d5 st5 sv);
        [exact CTX|exact IN5|exact C5|exact RM5|exact FRM5|exact DLR]. }
    cbv beta. intros [[[rcv out] written] used] dx sx Rx msx post.
    cbn [fst snd] in post. unfold Arm.unc_post02 in post;cbv beta iota in post;unfold Arm.live_post02 in post.
    destruct post as (grow & av & fx & mx & length1 & length2 & machine & round & ar & output & cells & pres & room &
      signed & -> & write_range & -> & use_range & ->).
    cbv beta iota. eapply (DriverAstrUncompressAfterAU.from_join resv close F FB RNG Rx d dx sx m mx sv rcv out written ai ao false
      (zlength inb) (zlength inb) fx msx);
      [exact CTX|exact output|exact cells|exact room|exact NR|exact use_range|exact write_range|exact signed|exact round|
       exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK05 grow)|
       exact (Arm.presFA_trans02 AI _ _ _ _ _ PR05 pres)|exact machine].
  - intros on. assert (decision:two=true) by (destruct two;[reflexivity|cbn in on;exfalso;apply on;reflexivity]).
    subst two. eapply (Walk.sa2_s6 _ RNG5 m5 FR5 fc5). apply evtF_done. eapply Arm.implMDA_bindD02.
    { eapply (D.call resv F FB RNG5 m5 FR5 fc5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true (Z.of_N dl) ai ao inb d d5 st5 sv);
        [exact CTX|exact IN5|exact C5|exact RM5|exact FRM5|exact DLR]. }
    cbv beta. intros [[[rcv out] written] used] dx sx Rx msx post.
    cbn [fst snd] in post. unfold Arm.unc_post02 in post;cbv beta iota in post;unfold Arm.live_post02 in post.
    destruct post as (grow & av & fx & mx & length1 & length2 & machine & round & ar & output & cells & pres & room &
      signed & -> & write_range & -> & use_range & ->).
    destruct machine as (ra' & jr0 & jr1 & jr2 & jv1 & jv2 & jv3 & jv4 & jv5 & jv6 & jv7 & jr3 & jr4 & jr5 & jr6 & fr' & ->).
    cbv beta iota. apply Arm.implMDA_prefix02. unfold arm_regsSAU. eapply (Walk.sa2_s7 _ Rx mx fr' fx). apply evtF_done.
    eapply (DriverAstrUncompressAfterAU.from_join resv close F FB RNG Rx d dx sx m mx sv rcv out written ai ao true (zlength inb) used fx);
      [exact CTX|exact output|exact cells|exact room|exact NR|exact use_range|exact write_range|exact signed|exact round|
       exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK05 grow)|
       exact (Arm.presFA_trans02 AI _ _ _ _ _ PR05 pres)|do 16 eexists;reflexivity].
Qed.
End Driver.
