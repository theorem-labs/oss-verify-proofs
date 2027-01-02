(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfRunAU DriverAstrInflateHeaderFrameAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfRunA WantSlotA InfResultA DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RealOutFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU HeaderReadWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderSpecAU DriverAstrInflateHeaderFrameAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Entry.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Local Notation ctx18 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.ctx18 resv).
Local Notation st18 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.st18 LR HP AI).
Local Notation st18c := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.st18c LR HP AI).
Local Notation room18 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.room18.
Local Notation mWI18 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.mWI18 resv).
Local Notation wi_post18 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.wi_post18 LR HP AI 21).
Local Notation exit_kitA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
Variable native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Lemma want : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> st18 F FB RNG d s m sv (wz 0) -> room18 d 0 d ->
    exit_kitA m -> frm0 fc ->
    implMDA RNG (mWI18 d) s
      (fun r s' RNG' ms' => wi_post18 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz want_ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (ac_s1 F + 112))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d s m sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & bk & len & reserve) (c & w72 & w80 & fp & inv & ((lo & mid & df) & c72 & c80 & cell) & fk & _ ) (room & gz & _ & di) kit f0.
  pose proof room as ((pc & ticks & space) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in space.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (DriverAstrInfRunAU.call_at true F FB R d s m c (wz want_ret) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo mid sv
      resv native a2 a3 a4 a5 a6 a7);
      first [exact ok|exact top|exact bk|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact kit|exact di|exact prog|exact f0|lia].
  - intros [result d'] s' R' ms' (grown & pv & c' & m' & fc' & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & ->) &
        f0' & fp' & inv' & frame' & fk' & pres & di' & mf & hit).
    cbn [fst snd] in *. split;[exact grown|].
    assert (returned:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.ret18 F FB (wz 2) want_ret (wz pv) s6 s7 s8 s9 s10 s11 fc' m'
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfResultAU.returned F (wz want_ret) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2)
          s6 s7 s8 s9 s10 s11 m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 fr' fc')).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.ret18,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfResultAU.returned. rewrite (MState.ret_pc_even want_ret) by (vm_compute;intuition congruence).
      do 16 eexists;reflexivity. }
    destruct result as [[[[i n] z] ds]|].
    + cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfResultAU.number DriverAstrWantSlotAU.frame] in frame'. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfResultAU.handle] in hit.
      destruct frame' as (df' & hn'). destruct (DriverAstrInflateHeaderFrameAU.complete F FB R' d' s' m' c' sv (wz n) ok top fp' inv' df' hn' fk') as (x & y & kept).
      exists pv,(wz n),fc',m',c',x,y. split;[exact returned|]. split;[exact f0'|]. split;[exact kept|].
      split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|].
      destruct hit as (H & rest);exact (conj H (conj eq_refl rest)).
    + cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInfResultAU.number DriverAstrWantSlotAU.frame] in frame'. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.RealOutFrameAU.open_frame F FB sv m' (ex_intro _ lo (ex_intro _ mid frame'))) as (hw & a & b & _ & cell' & _).
      destruct (DriverAstrInflateHeaderFrameAU.complete F FB R' d' s' m' c' sv hw ok top fp' inv' (ex_intro _ lo (ex_intro _ mid frame')) cell' fk') as (x & y & kept).
      exists pv,hw,fc',m',c',x,y. split;[exact returned|]. split;[exact f0'|].
      split;[exact kept|].
      split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|exact hit].
Qed.
End Entry.
