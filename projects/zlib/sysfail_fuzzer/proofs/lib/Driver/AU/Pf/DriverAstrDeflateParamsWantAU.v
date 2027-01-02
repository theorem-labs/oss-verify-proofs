(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWantDefRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantResultAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantDefRunA WantSlotA WantResultA DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RealOutFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU DeflateParamsStepsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef BlkWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmBudLemSAU.
Section Entry.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Local Notation ctx09 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeBodyA.ctx09 resv).
Local Notation st09 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeBodyA.st09 LR HP AI).
Local Notation st09c := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeBodyA.st09c LR HP AI).
Local Notation room09 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeBodyA.room09.
Local Notation mWD09 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeBodyA.mWD09 resv).

Local Notation exit_kitA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.

Definition wanted F FB R d m sv s6 s7 s8 s9 s10 s11 (r : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh * DS) s' R' ms' :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
  exists pv hw fc m' c',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeBodyA.ret09 F FB (wz 2) params_want_return (wz pv) s6 s7 s8 s9 s10 s11 fc m' ms' /\
    frm0 fc /\ st09c F FB R' (snd r) s' m' c' sv hw /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\ room09 d 21 (snd r) /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeBodyA.wres09 (fst r) (snd r) c' pv hw /\ dblk (snd r).
Variable native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Lemma want : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> st09 F FB RNG d s m sv (wz 0) -> room09 d 0 d ->
    dblk d -> exit_kitA m -> frm0 fc ->
    implMDA RNG (mWD09 d) s
      (wanted F FB RNG d m sv s6 s7 s8 s9 s10 s11)
      (MS (arm_regsSAU F FB (wz 2) (wz params_want_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (ac_s1 F + 112))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_want_def) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d s m sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & bk & len & reserve) (c & fp & inv & ((lo & mid & df) & cell) & fk) (room & gz & _ & di) block kit f0.
  pose proof room as ((pc & ticks & space) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in space.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmBudLemSAU.implMDA_tall_and _ _ _ _ _ _).
    + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantDefRunAU.call_at true F FB R d s m c (wz params_want_return) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo mid sv
      resv native a2 a3 a4 a5 a6 a7);
      first [exact ok|exact top|exact bk|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact kit|exact di|exact prog|exact f0|lia].
    + exact (BlkWantS.dT_want_def_blk (amallocD resv) afreeD psa_so set_so_psa d s block).
  - intros [result d'] s' R' ms' [(grown & pv & c' & m' & fc' & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & ->) &
        f0' & fp' & inv' & frame' & fk' & pres & di' & mf & hit) [block' _]].
    unfold wanted. cbn [fst snd] in *. split;[exact grown|].
    assert (returned:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeBodyA.ret09 F FB (wz 2) params_want_return (wz pv) s6 s7 s8 s9 s10 s11 fc' m'
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.returned F (wz params_want_return) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2)
          s6 s7 s8 s9 s10 s11 m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 fr' fc')).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflatePrimeBodyA.ret09,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.returned. rewrite (MState.ret_pc_even params_want_return) by (vm_compute;intuition congruence).
      do 16 eexists;reflexivity. }
    destruct result as [[[[i n] z] ds]|].
    + cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.number OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.frame] in frame'. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.handle] in hit.
      exists pv,(wz n),fc',m',c'. split;[exact returned|]. split;[exact f0'|]. split;[exact (conj fp' (conj inv' (conj frame' fk')))|].
      split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|].
      destruct hit as (H & rest);exact (conj (conj H (conj eq_refl rest)) block').
    + cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.number OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantSlotAU.frame] in frame'. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.open_frame F FB sv m' (ex_intro _ lo (ex_intro _ mid frame'))) as (hw & a & b & _ & cell' & _).
      exists pv,hw,fc',m',c'. split;[exact returned|]. split;[exact f0'|].
      split;[exact (conj fp' (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid frame')) cell') fk')))|].
      split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|exact (conj hit block')].
Qed.
End Entry.
