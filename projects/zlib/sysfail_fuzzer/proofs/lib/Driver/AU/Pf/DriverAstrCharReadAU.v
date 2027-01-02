(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharDriverAU CharDriverWalkAU SeekOperandModelAU DriverAstrInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.


Section Input.
  Context {rc:runConstT}.
  Lemma read resv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.U16_46_stmt resv LR HP AI.
  Proof.
    intros F FB R d0 d s m c sv pv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 t3 t4 t5 t6 FR fc
      (OK & ESP & BK & F64 & LEN & RSV) (FP & MC & (lo & mid & DF) & DK & MI & GS) (ROOM & GZR & MF & DI & CAP) FRM.
    assert (LP:0<zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF);exact (proj2 ROOM)).
    pose proof MC as (L & LB & ER & VM & REL & WF & _).
    set (bs:=to_bytes (d_prog d)) in *.
    set (pc:=H_u16.u16_pc c bs). set (val:=H_u16.u16_val c bs).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.implMDA_run46 R _ (fun dx => (val,sd_pc dx pc)) d s).
    { intro s0. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SeekOperandModelAU.short_model d c (ac_pay F) (ac_cfg F) s0 REL WF). } unfold arm_regsSAU. eapply ExecF.evtF_cut.
    { eapply (DriverAstrInputAU.read_frame true F FB R d s m c sv lo mid);eassumption. }
    intros ms (r1 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & mx & -> & BPC & BR & MC' & DF' & DK' & _ & PR).
    cbn [DriverAstrInputAU.cursor DriverAstrInputAU.value] in BPC,BR,MC',DF'. fold bs in BPC,BR,MC'. fold pc in BPC,MC'. fold val in BR. change (d_pc d<=pc<=d_fe d) in BPC.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.memory_facts LR HP AI _ _ _ _ _ _ MC') as (MI' & GS').
    apply ExecF.evtF_done. cbn [fst snd]. split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    exists fc,mx,(set_pc c pc). split.
    { exists r1,t0,t1,t2,k1,k2,k3,k4,k5,k6,k7,t3,t4,t5,t6,FR.
      assert (RA:ret_pc (w44 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverWalkAU.SA46_RET_U16)=w44 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverWalkAU.SA46_RET_U16) by (apply bv_eq;vm_compute;reflexivity). now rewrite RA. }
    split;[exact FRM|]. split.
    { exact (conj FP (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) (conj DK' (conj MI' GS'))))). }
    split;[exact PR|]. split.
    { split;[exact ROOM|]. split;[exact GZR|]. split.
      - apply (ArmKitPA.mf_transA 0 0 d0 d _ MF); [apply SA_A29_proof.mf_sd_pc29| |];lia.
      - split;[apply SA_A28_proof.dinv_sd_pc28A;[exact DI|pose proof (vw_cur _ WF);lia]|exact CAP]. }
    split;[exact BR|]. split;reflexivity.
  Qed.
End Input.
