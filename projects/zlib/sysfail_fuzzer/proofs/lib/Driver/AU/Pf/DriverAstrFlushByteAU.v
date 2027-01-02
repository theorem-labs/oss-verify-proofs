(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A49_proof SAU_A49_walk DriverAstrInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_hsiteSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A49_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Module U8 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.
Section Input.
  Context {rc:runConstT}.
  Theorem choice_read resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A49_proof.RD49_stmt resv LR HP AI.
  Proof.
    intros F FB R d0 d s m c sv pv ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 FR fc
      (OK & ESP & BK & F64 & LEN & RSV) (FP & MC & (lo & mid & DF) & DK & MI & GS) (ROOM & GZR & MF & DI & CAP).
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) MC) as (LA & LBL & ER & VAT & REL & WF & _).
    assert (PL:0<zlength(d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF);exact (proj2 ROOM)).
    pose proof REL as (_ & _ & PC & _ & FE & _).
    pose proof (AM.u8_simA HP _ _ d c REL WF) as (UV0 & _).
    assert (UV:fst(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d)=U8.u8_val c (to_bytes (d_prog d))) by exact UV0.
    set (b:=U8.u8_val c (to_bytes (d_prog d))) in *.
    set (pc:=U8.u8_pc c) in *.
    assert (CH:AM.choiceDA 9 d=((Z.to_N b mod 9)%N,sd_pc d pc)).
    { unfold AM.choiceDA. unfold pc. rewrite <-(SA_A29_proof.choice_state29A d c PC FE).
      rewrite <- UV. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA d); reflexivity. }
    unfold arm_regsSAU. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A49_walk.enter_read. eapply ExecF.evtF_cut.
    { eapply (DriverAstrInputAU.read_frame false F FB R d s m c sv lo mid);eassumption. }
    intros ms (r1 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & mx & -> & BPC & BR & MC' & DF' & DK' & _ & PR).
    cbn [DriverAstrInputAU.cursor DriverAstrInputAU.value] in BPC,BR,MC',DF'. fold pc in BPC,MC'. fold b in BR.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A49_proof.minvc_mi_glob49 LR HP AI _ _ _ _ _ _ MC') as (MI' & GS').
    apply ExecF.evtF_done. exists mx,b. split.
    { exists r1,t0,t1,t2,k1,k2,k3,k4,k5,k6,k7,t3,t4,t5,t6,FR.
      assert (RA:ret_pc (w44 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A49_walk.SA49_U8)=w44 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A49_walk.SA49_NULLCHK) by (apply bv_eq;vm_compute;reflexivity). now rewrite RA. }
    split;[exact BR|]. split;[intros;apply ArmKitM1SA.dsl_choice_runAg|].
    change (AM.choiceDA 9 d) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.choiceDA 9 d) in CH.
    rewrite CH. cbn [fst snd]. split;[exact (SU_A49_proof.choice_val49 b 9 ltac:(lia))|].
    split;[reflexivity|]. split;[reflexivity|]. split.
    { exact (conj FP (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) (conj DK' (conj MI' GS'))))). }
    split;[exact PR|]. split;[exact ROOM|]. split;[exact GZR|]. split.
    - apply (ArmKitPA.mf_transA 0 0 d0 d _ MF); [apply SA_A29_proof.mf_sd_pc29| |];lia.
    - split;[apply SA_A28_proof.dinv_sd_pc28A;[exact DI|pose proof (vw_cur _ WF);lia]|exact CAP].
  Qed.
End Input.
