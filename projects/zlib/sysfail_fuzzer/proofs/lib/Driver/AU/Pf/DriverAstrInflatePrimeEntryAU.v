(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfResultAU DriverAstrInfRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU InflatePrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfRunA InfResultA WantSlotA DriverRuntimeKitA DriverCloseSiteA.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := InflatePrimeBodyA.
Section Call.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variable native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Lemma want : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx19 resv) F FB sv -> (Q.st19c LR HP AI) F FB RNG d s m c sv -> Q.room19 d 0 d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> frm0 fc ->
    implMDA RNG ((Q.mWI19 resv) d) s
      (fun r s' RNG' ms' => (Q.wi_post19 LR HP AI) F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz WI) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0)
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d s m c sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & bk & len & reserve) (fp & inv & (lo & mid & df) & fk) (room & gz & _ & di) kit f0.
  pose proof room as ((pc & ticks & space) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in space.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfRunAU.call F FB R d s m c (wz WI) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo mid sv
      resv native a2 a3 a4 a5 a6 a7);
      first [exact ok|exact top|exact bk|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact kit|exact di|exact prog|exact f0|lia].
  - intros [result d'] s' R' ms' (grown & pv & c' & m' & fc' & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & ->) &
        f0' & fp' & inv' & frame' & fk' & pres & di' & mf & hit).
    cbn [fst snd] in *. split;[exact grown|].
    assert (returned:Q.ret19 F FB (wz 2) WI (wz pv) s6 s7 s8 s9 s10 s11 fc' m'
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfResultAU.returned F (wz WI) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2)
          s6 s7 s8 s9 s10 s11 m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 fr' fc')).
    { unfold Q.ret19,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfResultAU.returned. rewrite (MState.ret_pc_even WI) by (vm_compute;intuition congruence).
      do 16 eexists;reflexivity. }
    exists pv,fc',m',c'. split;[exact returned|]. split;[exact f0'|].
    split;[exact (conj fp' (conj inv' (conj (ex_intro _ lo (ex_intro _ mid frame')) fk')))|].
    split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|].
    destruct result as [[[[i n] z] ist]|];exact hit.
Qed.
End Call.
