(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrResetNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateResetNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation rc_okZ := ZArmsD.rc_okZ.
Section Operation.
Context {rc:runConstT}.
Variable RESV:list (Z*Z).
#[local] Abbreviation mNT13 := (B.mNT13).
#[local] Abbreviation room13 := (B.room13).
#[local] Abbreviation adl13 := (B.adl13).
#[local] Abbreviation rc_okZ_range13 := (B.rc_okZ_range13).
#[local] Abbreviation ctx13 := (B.ctx13 RESV).
#[local] Abbreviation st13 := (B.st13 LR HP AI).
#[local] Abbreviation post13 := (B.post13 LR HP AI).
#[local] Abbreviation nt_post13 := (B.nt_post13 LR HP AI).
#[local] Abbreviation presFA_trans13 := (B.presFA_trans13 AI).
  Lemma tail13 : forall (F : actxA) (FB : Z) (RNG RNGj : footprint) (d dj : DS) (sj : PStateA) (m mj : mem) (sv : list word)
      (hw gp tp : word) (rcv ad pv : Z)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 s7 s8 s9 y28 y29 y30 y31 : word) (FRj : bvmap 5 word) (fcj : bv 32),
    ctx13 F FB sv -> gp = wz (ac_gp F) -> tp = wz RATP_A ->
    fpk (ac_L F) RNG RNGj -> st13 F FB RNGj dj sj mj sv hw -> frm0 fcj -> -2^31 <= rcv < 2^31 ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mj -> room13 d 21 dj -> adl13 RNGj mj pv ad ->
    implMDA RNGj (bindD (mNT13 rcv ad) (fun _ : unit => retD (rc_okZ rcv)) dj) sj
      (fun r s' RNG' ms' => fpk (ac_L F) RNG RNG' /\ arm_postSAU LR HP AI F FB 13%N d m sv gp tp r s' RNG' ms')
      (MS (arm_regsSAU F FB (wz pv) y1 gp tp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17
             (wz rcv) s7 s8 s9 (wz SHB) (wz (V_A F)) y28 y29 y30 y31)
          FRj (wz SA13_JOIN) fcj None mj (seg_rom psegsAUS)).
  Proof.
    intros until fcj. intros CTX -> -> FKj Sj FRMj RCR PRj RMj (PV0 & PVH & ADR & CAD & SH1 & R1 & RS1 & aligned).
     
    apply B.implMDA_prefix13. unfold arm_regsSAU.
    eapply (sa13_note FRj fcj (V_A F) _ RNGj mj pv rcv ad); [exact PV0| exact PVH|exact aligned|exact RCR| exact CAD| exact SH1| exact R1| exact RS1|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply B.implMDA_bindD13.
    { eapply (DriverAstrResetNoteAU.note RESV F FB RNGj d dj sj mj sv hw rcv ad); [exact CTX| exact Sj| exact RMj| exact RCR| exact ADR| exact FRMj]. }
    cbv beta. intros [] d6 s6' RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold nt_post13 in PO6.
    destruct PO6 as (FK6 & y0 & fc6 & m6 & hw6 & RT6 & FRM6 & S6 & PR6 & RM6).
    destruct RT6 as (ra6 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & FR6 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FKj FK6) as FK06.
    pose proof (presFA_trans13 _ _ _ _ _ PRj PR6) as PR06.
     
    apply (B.implMDA_run13 RNG6 _ (fun d0 : DS => (rc_okZ rcv, d0))); [intros s0; reflexivity|].
    unfold arm_regsSAU.
    eapply (sa13_s5 FR6 fc6 _ RNG6 m6).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply (post13 F FB RNG RNG6 d d6 s6' m m6 sv hw6 _ _ (rc_okZ rcv) 22);
      [exact FK06| exact S6| exact FRM6| exact (rc_okZ_range13 rcv)| exact PR06| exact RM6| lia].
  Qed.

End Operation.
