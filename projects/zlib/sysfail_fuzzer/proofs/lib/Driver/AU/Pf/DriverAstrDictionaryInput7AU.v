(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWantDefRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU DictionaryWalk7A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DictionaryBody7A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantDefRunA WantResultA DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module Q := DictionaryBody7A.
Section Bind.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variable native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Lemma want : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (Q.ctx7 resv) F FB sv -> (Q.st7O LR HP AI) F FB RNG d s m sv -> Q.room7 d 0 d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> frm0 fc ->
    implMDA RNG ((Q.mWD7 resv) d) s
      (fun r s' RNG' ms' => (Q.wd_post7 LR HP AI) F FB RNG d m sv s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA7_RET_WD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 0)
             a2 a3 a4 a5 a6 a7 (wz (FB + 448)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_want_def) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d s m sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & bk & aligned & len & reserve) (c & fp & inv & (lo & mid & df) & fk) (room & gz & _ & di) kit f0.
  pose proof room as ((pc & ticks & space) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in space.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantDefRunAU.call_at false F FB R d s m c (wz SA7_RET_WD) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz (FB + 448)) s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo mid sv
      resv native a2 a3 a4 a5 a6 a7);
      first [exact ok|exact top|exact bk|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact kit|exact di|exact prog|exact f0|lia].
  - intros [result d'] s' R' ms' (grown & pv & c' & m' & fc' & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & ->) &
        f0' & fp' & inv' & frame' & fk' & pres & di' & mf & hit).
    cbn [fst snd] in *. split;[exact grown|].
    assert (returned:Q.ret7 F FB (wz 2) SA7_RET_WD (wz pv) (wz (FB + 448)) s7 s8 s9 s10 s11 fc' m'
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.returned F (wz SA7_RET_WD) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2)
          (wz (FB + 448)) s7 s8 s9 s10 s11 m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 fr' fc')).
    { unfold Q.ret7,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrWantResultAU.returned. rewrite (MState.ret_pc_even SA7_RET_WD) by (vm_compute;intuition congruence).
      do 16 eexists;reflexivity. }
    exists pv,fc',m',c'. split;[exact returned|]. split;[exact f0'|].
    split;[exact (conj fp' (conj inv' (conj (ex_intro _ lo (ex_intro _ mid frame')) fk')))|].
    split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|].
    destruct result as [[[[i n] z] ds]|];[destruct hit as (H & I & _ & T & P);exact (conj H (conj I (conj T P)))|exact hit].
Qed.
End Bind.
