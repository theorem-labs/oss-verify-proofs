(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrResetEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWantDefRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantResultAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A12_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateResetEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantDefRunA WantSlotA WantResultA DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RealOutFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Entry.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Lemma store : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateCopyBodyA.STORE12_stmt resv LR HP AI.
Proof. exact (DriverAstrResetEntryAU.store resv). Qed.
Variable native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Lemma want : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateCopyBodyA.WD12_stmt resv LR HP AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
Proof.
  intros F FB R d s m sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & bk & len & reserve) (c & fp & inv & ((lo & mid & df) & cell) & fk) (room & gz & _ & di) kit f0.
  pose proof room as ((pc & ticks & space) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in space.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantDefRunAU.call_at true F FB R d s m c (wz SAU12_RET_WD) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo mid sv
      resv native a2 a3 a4 a5 a6 a7);
      first [exact ok|exact top|exact bk|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact kit|exact di|exact prog|exact f0|lia].
  - intros [result d'] s' R' ms' (grown & pv & c' & m' & fc' & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & ->) &
        f0' & fp' & inv' & frame' & fk' & pres & di' & mf & hit).
    cbn [fst snd] in *. split;[exact grown|].
    assert (returned:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateCopyBodyA.ret12 F FB (wz 2) SAU12_RET_WD (wz pv) s6 s7 s8 s9 s10 s11 fc' m'
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.returned F (wz SAU12_RET_WD) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2)
          s6 s7 s8 s9 s10 s11 m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 fr' fc')).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateCopyBodyA.ret12,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.returned. rewrite (MState.ret_pc_even SAU12_RET_WD) by (vm_compute;intuition congruence).
      do 16 eexists;reflexivity. }
    destruct result as [[[[i n] z] ds]|].
    + cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.number OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.frame] in frame'. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.handle] in hit.
      exists pv,(wz n),fc',m',c'. split;[exact returned|]. split;[exact f0'|]. split;[exact (conj fp' (conj inv' (conj frame' fk')))|].
      split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|].
      destruct hit as (H & rest);exact (conj H (conj eq_refl rest)).
    + cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.number OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.frame] in frame'. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.open_frame F FB sv m' (ex_intro _ lo (ex_intro _ mid frame'))) as (hw & a & b & _ & cell' & _).
      exists pv,hw,fc',m',c'. split;[exact returned|]. split;[exact f0'|].
      split;[exact (conj fp' (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid frame')) cell') fk')))|].
      split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|exact hit].
Qed.
End Entry.
