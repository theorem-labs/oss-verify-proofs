(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SnapshotContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrSnapshotFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotWalkAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotModelAU DriverAstrSnapshotNoteAU DriverAstrSnapshotMessagesAU SnapshotFrameAU DriverAstrSnapshotReturnAU CoreCallsAU DriverAstrObjectAU SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
Module W := SnapshotWalkAU.
Module N := DriverAstrSnapshotNoteAU.
Module MD := SnapshotModelAU.
Module M := DriverAstrSnapshotMessagesAU.
Local Open Scope Z_scope.
Local Opaque Z.to_nat.
Section Iteration.
Context {rc : runConstT}.
Lemma slot (call : DriverAstrObjectAU.serialize) resv F K SPE R (d : DS) st c m slots sv i
   x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 extra x28 x29 x30 x31 FR fc :
  spctx_okSAU F K SPE -> fpA F R -> MemInvAc DriverAstrRepAU.rep HP AI F R d st m c -> sprivSAU F SPE slots sv m ->
  slots_invSAU F K slots -> dconstSAU K d -> dinv d -> d_out_bytes d+239 < 2^63 -> frm0 fc -> 0 <= i < 16 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (DslRunD.snap_slotD psa_so set_so_psa (MD.target resv) (Z.to_N i) d) st
    (M.slot_post F K SPE R slots sv m i (d_out_bytes d))
    (MS (N.regs F SPE (ac_sp F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i)
         (wz (V_A F+192+24*i)) extra x28 x29 x30 x31) FR (wz W.AU_TR_VSNI) fc None m (seg_rom psegsAUS)).
Proof.
  intros SP FP MC SPR SI DC DI OB FRM IR.
  destruct (DriverAstrSnapshotFactsAU.frame F K SPE R d st m c slots sv SP FP MC SPR SI)
      as (V & WF & REL & MI & ST & LO & HI & DEP & TOP & VR & RS & fmtc & trunc & prime & basis & u0 & u1 & u2 & tail).
  destruct (DriverAstrSnapshotFactsAU.lookup F R d st m c i MC IR) as (p & n & NTH & EN & KR).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply (W.AU_tr_VSNI R _ (ac_sp F) (ac_gp F) SPE (ac_sp F) SHB (shadow_of (ac_fr F))
     (V_A F) i fnv_basis c m FR fc u0 u1 u2); try eassumption; try solve [lia|unfold fnv_basis;lia|apply RS;lia].
  - intros p0 n0 E. rewrite NTH in E. injection E as E0 Ep En. apply evtF_done.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA. rewrite (MD.slot resv i d st). cbv beta zeta. rewrite E0; cbv beta iota zeta delta [Z.eqb].
    apply ITreeAU2.implF_ret_ok. apply evtF_done. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    do 20 eexists. split; [reflexivity|]. cbn [fst snd].
    split; [exact FRM|]. split; [exists c;exact MC|]. split; [exact SPR|].
    split; [apply presFA_refl|]. repeat first [assumption|split|lia].
  - intros m1 kd ptr len E NZ MU WM MI1 V1 cells. rewrite NTH in E. injection E as Ek Ep El. subst kd ptr len.
    replace (ac_sp F+340) with (ac_sp F+320+20) in MU by lia.
    destruct (DriverAstrSnapshotReturnAU.keep F K SPE R d st m m1 c slots sv 20 SP FP MC SPR ltac:(lia) MU WM MI1)
      as (MC1 & SPR1 & PR1).
    eapply evtF_cut.
    { eapply (call F K SPE R d st m1 slots sv c i (h_kind (MD.object i d)) p n); try eassumption.
      left;reflexivity. }
    intros ms (r & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m2 & -> & FCTL & (c2 & MC2) & SPR2 & PR2 & CASE).
    rewrite ret_pc_even by (vm_compute;first [split;congruence|reflexivity]). apply evtF_done.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA. rewrite (MD.slot resv i d st). cbv beta zeta. rewrite (proj2 (Z.eqb_neq _ _) NZ).
    fold (MD.object i d) in CASE |- *. fold MD.value in CASE |- *.
    set (e := MD.object i d) in *. fold e.
    set (v := MD.value d (h_p e) (h_n e)) in *.
    pose proof (DriverAstrSnapshotReturnAU.after F K SPE R d st c2 m2 slots sv m i (h_kind e) r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 extra t3 t4 t5 t6 fr' fc'
                SP FP MC2 SPR2 SI DC DI OB FCTL IR eq_refl KR NZ (presFA_trans AI F _ _ _ _ PR1 PR2)) as H.
    fold (MD.object i d) in H. fold e v in H. destruct v as [stream|] eqn:stream_value; cbv beta zeta in H.
    + destruct CASE as (-> & _ & words). apply (H (conj eq_refl (conj I words))).
    + apply (H CASE).
Qed.
End Iteration.
