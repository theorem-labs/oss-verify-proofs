(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWantDefRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantResultAU DriverAstrWantSlotAU.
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
Local Notation ctx13 := (B.ctx13 resv).
Local Notation st13 := (B.st13 LR HP AI).
Local Notation st13c := (B.st13c LR HP AI).
Local Notation room13 := B.room13.
Local Notation mWD13 := (B.mWD13 resv).
Local Notation wd_post13 := (B.wd_post13 LR HP AI).
Local Notation exit_kitA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
Lemma store : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx13 F FB sv -> fpA F RNG -> MemInvA LR HP AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      rw_cells psegsAUS m (ac_s1 F + 112) [C8 w0]
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
           rw_cells psegsAUS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st13 F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1.
Proof.
  intros F FB R d s m lo mid sv (ok & top & bk & len & reserve) fp (c & inv) frame fk.
  destruct (DriverAstrWantSlotAU.cell F FB R d s m c lo mid sv ok top fp inv frame) as (w & _ & cell & _).
  exists w. split;[exact cell|]. intros m1 mu mono mi new.
  replace (ac_s1 F+120) with (ac_s1 F+112+8) in mu by lia.
  destruct (DriverAstrWantSlotAU.write F FB R d s m c lo mid sv 0 m1 ok top bk len fp inv frame fk mu mono mi new)
    as (inv1 & frame1 & fk1 & pres). split;[exists c;exact (conj fp (conj inv1 (conj frame1 fk1)))|exact pres].
Qed.
Variable native:DriverCloseSiteA.close_spec resv.
Lemma want : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx13 F FB sv -> st13 F FB RNG d s m sv (wz 0) -> room13 d 0 d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.LOCALE_OK_SAU m /\ exit_kitA m -> frm0 fc ->
    implMDA RNG (mWD13 d) s
      (fun r s' RNG' ms' => wd_post13 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA13_RET_WD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (ac_s1 F + 112))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_want_def) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d s m sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & bk & len & reserve) (c & fp & inv & ((lo & mid & df) & cell) & fk) (room & gz & _ & di) (_ & kit) f0.
  pose proof room as ((pc & ticks & space) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in space.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (DriverAstrWantDefRunAU.call_at true F FB R d s m c (wz SA13_RET_WD) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo mid sv
      resv native a2 a3 a4 a5 a6 a7);
      first [exact ok|exact top|exact bk|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact kit|exact di|exact prog|exact f0|lia].
  - intros [result d'] s' R' ms' (grown & pv & c' & m' & fc' & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & ->) &
        f0' & fp' & inv' & frame' & fk' & pres & di' & mf & hit).
    cbn [fst snd] in *. split;[exact grown|].
    assert (returned:B.ret13 F FB (wz 2) SA13_RET_WD (wz pv) s6 s7 s8 s9 s10 s11 fc' m'
       (DriverAstrWantResultAU.returned F (wz SA13_RET_WD) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2)
          s6 s7 s8 s9 s10 s11 m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 fr' fc')).
    { unfold B.ret13,DriverAstrWantResultAU.returned. rewrite (MState.ret_pc_even SA13_RET_WD) by (vm_compute;intuition congruence).
      do 16 eexists;reflexivity. }
    destruct result as [[[[i n] z] ds]|].
    + cbn [DriverAstrWantResultAU.number DriverAstrWantSlotAU.frame] in frame'. cbn [DriverAstrWantResultAU.handle] in hit.
      exists pv,(wz n),fc',m',c'. split;[exact returned|]. split;[exact f0'|]. split;[exact (conj fp' (conj inv' (conj frame' fk')))|].
      split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|].
      destruct hit as (H & rest);exact (conj H (conj eq_refl rest)).
    + cbn [DriverAstrWantResultAU.number DriverAstrWantSlotAU.frame] in frame'. destruct (RealOutFrameAU.open_frame F FB sv m' (ex_intro _ lo (ex_intro _ mid frame'))) as (hw & a & b & _ & cell' & _).
      exists pv,hw,fc',m',c'. split;[exact returned|]. split;[exact f0'|].
      split;[exact (conj fp' (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid frame')) cell') fk')))|].
      split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|exact hit].
Qed.
End Entry.
