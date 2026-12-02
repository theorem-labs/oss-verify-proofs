(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SnapshotContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrSnapshotFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotWalkAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotModelAU DriverAstrSnapshotNoteAU DriverAstrSnapshotMessagesAU SnapshotFrameAU DriverAstrSnapshotSlotAU DriverAstrObjectAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts.
Module W := SnapshotWalkAU.
Module N := DriverAstrSnapshotNoteAU.
Module MD := SnapshotModelAU.
Module M := DriverAstrSnapshotMessagesAU.
Local Open Scope Z_scope.
Section Loop.
Context {rc : runConstT}.
Lemma loop (call : DriverAstrObjectAU.serialize) resv F K SPE slots sv R0 m0 count : forall i (acc : list unit) R (d : DS) st m
    x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 extra x28 x29 x30 x31 FR fc,
  spctx_okSAU F K SPE -> fpA F R -> MemInvA DriverAstrRepAU.rep HP AI F R d st m -> sprivSAU F SPE slots sv m ->
  slots_invSAU F K slots -> dconstSAU K d -> dinv d -> frm0 fc ->
  0 < Z.of_nat count -> 0 <= i -> i + Z.of_nat count = 16 -> d_out_bytes d+239*Z.of_nat count < 2^63 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> presFA AI F (winFSAU F SPE) m0 m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (DslPrimD.mrep_aux count (Z.to_N i) (DslRunD.snap_slotD psa_so set_so_psa (MD.target resv)) acc d) st
    (fun r => SAU_V_stmts.vpostSAU DriverAstrRepAU.rep HP AI F SPE R0 slots sv m0 (tt,snd r))
    (MS (N.regs F SPE (ac_sp F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i)
         (wz (V_A F+192+24*i)) extra x28 x29 x30 x31) FR (wz W.AU_TR_VSNI) fc None m (seg_rom psegsAUS)).
Proof.
  induction count as [|count IH]; intros i acc R d st m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 extra x28 x29 x30 x31 FR fc SP FP (c & MC) SPR SI DC DI FRM CNT IR END OB PRNG PMEM; [lia|].
  cbn [DslPrimD.mrep_aux]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitTDSAU.implMDA_bindDA.
  - eapply DriverAstrSnapshotSlotAU.slot;first [eassumption|lia].
  - intros u d1 st1 R1 ms1 (LE & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & e & t3 & t4 & t5 & t6 & fr' & fc' & m' & -> & FCTL & MI' & PRIV & PR & DC' & DI' & OUT).
    cbn [snd] in *.
    assert (FP' : fpA F R1) by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minv AI DriverAstrRepAU.rep HP); [exact (proj1 SP)|exact MI'|exact LE|exact FP]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ PRNG LE) as FK.
    pose proof (presFA_trans AI F _ _ _ _ PMEM PR) as PRES.
    destruct (DriverAstrSnapshotFactsAU.frame F K SPE R d st m c slots sv SP FP MC SPR SI)
        as (_ & _ & _ & _ & _ & LO & HI & DEP & TOP & _).
    replace (N.succ (Z.to_N i)) with (Z.to_N (i+1)) by lia.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply (W.AU_tr_VSNX R1 _ (ac_sp F) (ac_gp F) SPE (ac_sp F) SHB (shadow_of (ac_fr F)) (V_A F) i); try solve [assumption|lia].
    + intros NEXT. apply evtF_done. eapply (IH (i+1) (u::acc) R1 d1 st1 m');try eassumption;lia.
    + intros END'. destruct count as [|k];[|lia]. apply evtF_done. cbn [DslPrimD.mrep_aux].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. apply evtF_done. split;[exact FK|].
      exists ra,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,(wz (V_A F+576)),(wz 16),e,t3,t4,t5,t6,fr',fc',m'.
      split;[reflexivity|]. split;[exact FCTL|]. split;[exact MI'|]. split;assumption.
Qed.
End Loop.
