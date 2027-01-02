(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializerFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerSetupAU SerializerGzipReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerSetupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SerializerGeometryAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU SerializerStateAU SerializerGeometryAU.
#[local] Abbreviation LIB := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation Slot F := (ac_sp F+SAU_S_OFF).
#[local] Abbreviation LB F LA LBL := (A_minvA.LBa F LA LBL).
#[local] Abbreviation WW F := (SerializerGeometryAU.writes (ac_L F) (ac_sp F) (Slot F) (ac_lo F)).
#[local] Abbreviation WO F := (A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)++[(Slot F,Slot F+20)]).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DescriptorBranchAU SerializerFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Lemma descriptor {rc:runConstT} :
  SAU_ser_callS.ser_stmtSAU (DriverAstrSerializationFrameAU.with_string LIB) HP AI K_FD (SAU_ser_callS.ser_fd_streamfSAU ZSerS.ser_fdS).
Proof.
  intros F K SPE RNG d st c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m0
    CTX FP (LA & LBL & errv & MO) DI PS0 S_ZERO HI NTH SF ESP EGP ETP RA A0 A1 A2 A3 FC.
  destruct o; cbn [SAU_ser_callS.ser_fd_streamfSAU] in SF; try discriminate. injection SF as <-.
  change (A_minvA.MemInvAo (DriverAstrSerializationFrameAU.with_string LIB) HP AI F RNG d st m0 c LA LBL errv) in MO.
    apply (proj1 (DriverAstrSerializationFrameAU.opened LIB _ _ F _ d st m0 c LA LBL errv)) in MO.
    destruct MO as [MO buffer].
  subst sp gp tp a0 a1 a2 a3. change K_FD with 6 in *.
  eapply evtF_cut.
  { eapply SerializerSetupAU.dispatch with (AI:=AI)(librep:=LIB)(hp:=HP)(kind:=6)(LA:=LA)(LBL:=LBL)(errv:=errv)(K:=K)(SPE:=SPE);
    first [eassumption|exact LibRepFullA.lib_lawsA_full|solve [CoreCallsAU.note_laws]|lia]. }
  intros ms (me & md & f & hdr & tag & b10 & b24 & err0 & ra' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & PRE & WMIN & SPS & LO & F64 & FB0 & FBE & RF & RQ & HDR & TAIL & SAV & NSAV & MP & _ & _ & _ & _ & KP0 & WM0 & _ & _ & _ & _ & STORAGE & ZE & ME).
  destruct (SerializerGeometryAU.geometry AI (ac_L F) (psa_m st) (LB F LA LBL) RNG (ac_sp F) f (Slot F) (ac_lo F) (ARM_STACK_A-160) md PRE WMIN SPS LO F64 FB0 FBE)
    as (GE & PROT).
  pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & ROOM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RST & _).
  assert (R160 : rng RNG (ac_sp F-160) 160).
  { pose proof (ASpKitFSAU.spctx_s1SAU F K SPE CTX) as (SP & _).
    pose proof (ASpKitFSAU.al_top_speSAU F K SPE CTX). eapply rng_sub; [exact RST|unfold ARM_STACK_A in ROOM;lia|destruct SP;lia]. }
  eapply evtF_cut.
  { eapply DescriptorBranchAU.descriptor with (L:=ac_L F)(st:=psa_m st)(LB:=LB F LA LBL)(d:=d)(lo:=ac_lo F)(W:=ARM_STACK_A-160)(AI:=AI)(hdr:=hdr)
      (sav:=A_serfrSAU.ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      first [eassumption|solve [CoreCallsAU.note_laws]|eapply SerializerStateAU.start; eassumption]. }
  intros ms (r1 & y5 & y6 & y7 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & z5 & z6 & z7 & z8 & z11 & y28 & y29 & y30 & y31 & mt & -> & PT).
  eapply DriverAstrSerializerFinishAU.release with (hdr:=hdr)(LA:=LA)(LBL:=LBL)(errv:=errv)(c:=c)(K:=K)(SPE:=SPE); eassumption.
Qed.
