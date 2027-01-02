(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V2_SUB0_walk.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SnapshotModelA SnapshotNoteA SnapshotMessagesA SnapshotFrameA SnapshotSlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA ASpKitTDSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_V_stmts.
Module W := SA_V2_SUB0_walk.
Module N := SnapshotNoteA.
Module MD := SnapshotModelA.
Module M := SnapshotMessagesA.
Local Open Scope Z_scope.
Section Loop.
Context {rc : runConstT}.
Lemma loop (call : MD.serialize) resv F K SPE k slots sv R0 m0 count : forall i (acc : list unit) R (d : DS) st m
    x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc,
  spctx_okSA F K SPE -> fpA F R -> MemInvA LR HP AI F R d st m -> sprivSA F SPE k slots sv m ->
  slots_invSA F K k -> dconstSA K d -> dinv d -> frm0 fc ->
  0 < Z.of_nat count -> 0 <= i -> i + Z.of_nat count = 16 -> d_out_bytes d+239*Z.of_nat count < 2^63 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R0 R -> presFA AI F (winFSA F SPE) m0 m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (DslPrimD.mrep_aux count (Z.to_N i) (DslRunD.snap_slotD psa_so set_so_psa (MD.target resv)) acc d) st
    (fun r => SA_V_stmts.vpostSA LR HP AI F SPE R0 k slots sv m0 (tt,snd r))
    (MS (N.regs F SPE (ac_sp F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz W.SA_STR_TRUNC_S) (wz i)
         (wz (V_A F+192+24*i)) (wz W.SA_STR_EMPTY_S) x28 x29 x30 x31) FR (wz W.SA_WS_ITER) fc None m (seg_rom psegsAS)).
Proof.
  induction count as [|count IH]; intros i acc R d st m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc SP FP (c & MC) SPR SI DC DI FRM CNT IR END OB PRNG PMEM; [lia|].
  cbn [DslPrimD.mrep_aux]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitTDSA.implMDA_bindDA.
  - eapply SnapshotSlotA.slot;first [eassumption|lia].
  - intros u d1 st1 R1 ms1 (LE & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m' & -> & FCTL & MI' & PRIV & PR & DC' & DI' & OUT).
    cbn [snd] in *.
    assert (FP' : fpA F R1) by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.AFpZoneSA.fpA_fpk_minv AI LR HP); [exact (proj1 SP)|exact MI'|exact LE|exact FP]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans _ _ _ _ PRNG LE) as FK.
    pose proof (presFA_trans AI F _ _ _ _ PMEM PR) as PRES.
    replace (N.succ (Z.to_N i)) with (Z.to_N (i+1)) by lia.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix. eapply (W.trSA_S6 R1 _ F SPE i); [lia|].
    destruct (Z.ltb_spec (i+1) 16) as [NEXT|LAST].
    + apply evtF_done. eapply (IH (i+1) (u::acc) R1 d1 st1 m');try eassumption;lia.
    + destruct count as [|leftover];[|lia]. apply evtF_done. cbn [DslPrimD.mrep_aux].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. apply evtF_done. split;[exact FK|].
      exists ra,t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,(wz W.SA_STR_TRUNC_S),(wz (i+1)),(wz (V_A F+192+24*(i+1))),(wz W.SA_STR_EMPTY_S),t3,t4,t5,t6,fr',fc',m'.
      split;[reflexivity|]. split;[exact FCTL|]. split;[exact MI'|]. split;assumption.
Qed.
End Loop.
