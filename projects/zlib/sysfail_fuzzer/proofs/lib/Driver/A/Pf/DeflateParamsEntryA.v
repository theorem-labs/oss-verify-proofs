(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require WantDefRunA WantSlotA WantResultA DriverRuntimeKitA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require RealOutFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmBudLemSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef BlkWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A04_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA.
Module Params := DeflateParamsBodyA.
Section Entry.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Local Notation ctx04 := (Params.ctx04 resv).
Local Notation st04 := (Params.st04 LR HP AI).
Local Notation room04 := Params.room04.
Local Notation mWD04 := (Params.mWD04 resv).
Local Notation wd_post04 := (Params.wd_post04 LR HP AI).
Lemma store : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx04 F FB sv -> fpA F RNG -> MemInvA LR HP AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      0 <= ac_s1 F /\ ac_s1 F + 224 <= 2 ^ 47 /\ mem_inv psegsAS m
      /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 w0] /\ rng RNG (ac_s1 F + 112) 8
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st04 F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1 /\ glob_shzSA m1.

Proof.
  intros F FB R d s m lo mid sv (ok & top & bk & len & reserve) fp (c & inv) frame fk.
  destruct (WantSlotA.cell F FB R d s m c lo mid sv ok top fp inv frame) as (w & _ & cell & _ & slab & _).
  pose proof ok as (_ & low & depth & high & ceiling & _).
  pose proof (@ATOP_lo rc).
  unfold ARM_STACK_A in depth. unfold SA_DS_FRAME in top.
  exists w. split; [lia |]. split; [lia |].
  split; [exact (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv) |].
  split; [exact cell |]. split; [exact slab |].
  intros m1 mu mono mi new.
  replace (ac_s1 F + 120) with (ac_s1 F + 112 + 8) in mu by lia.
  destruct (WantSlotA.write F FB R d s m c lo mid sv 0 m1 ok top bk len fp inv frame fk mu mono mi new)
    as (inv1 & frame1 & fk1 & pres).
  split; [exists c; exact (conj fp (conj inv1 (conj frame1 fk1))) |].
  exact (conj pres (B.minvc_glob13 LR HP AI _ _ _ _ _ _ inv1)).
Qed.
Variable native : DriverCloseSiteA.close_spec resv.
Lemma want : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx04 F FB sv -> st04 F FB RNG d s m sv (wz 0) -> room04 d 0 d -> dblk d ->
    DriverRuntimeKitA.kit m -> frm0 fc ->
    implMDA RNG (mWD04 d) s
      (fun r s' RNG' ms' => wd_post04 F FB RNG d m sv s6 s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz SA4_RET_WD) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (ac_s1 F + 112))
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAS.f_want_def) fc None m (seg_rom psegsAS)).

Proof.
  intros F FB R d s m sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (ok & top & bk & len & reserve) (c & fp & inv & ((lo & mid & df) & cell) & fk) (room & gz & _ & di) block kit f0.
  pose proof room as ((pc & ticks & space) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in space.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - eapply (ArmBudLemSA.implMDA_tall_and _ _ _ _ _ _).
    + eapply (WantDefRunA.call_at true F FB R d s m c (wz SA4_RET_WD) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo mid sv
      resv native a2 a3 a4 a5 a6 a7);
      first [exact ok|exact top|exact bk|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact kit|exact di|exact prog|exact f0|lia].
    + exact (BlkWantS.dT_want_def_blk (amallocD resv) afreeD psa_so set_so_psa d s block).
  - intros [result d'] s' R' ms' [(grown & pv & c' & m' & fc' & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & ->) &
        f0' & fp' & inv' & frame' & fk' & pres & di' & mf & hit) [block' _]].
    cbn [fst snd] in *. split;[exact grown|].
    assert (returned:Params.ret04 F FB (wz 2) SA4_RET_WD (wz pv) s6 s7 s8 s9 s10 s11 fc' m'
       (WantResultA.returned F (wz SA4_RET_WD) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2)
          s6 s7 s8 s9 s10 s11 m' pv y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 fr' fc')).
    { unfold Params.ret04,WantResultA.returned. rewrite (MState.ret_pc_even SA4_RET_WD) by (vm_compute;intuition congruence).
      do 16 eexists;reflexivity. }
    destruct result as [[[[i n] z] ds]|].
    + cbn [WantResultA.number WantSlotA.frame] in frame'. cbn [WantResultA.handle] in hit.
      exists pv,(wz n),fc',m',c'. split;[exact returned|]. split;[exact f0'|]. split;[exact (conj fp' (conj inv' (conj frame' fk')))|].
      split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|].
      destruct hit as (H & rest).
      split; [exact block' |]. split; [lia |exact (conj H (conj eq_refl rest))].
    + cbn [WantResultA.number WantSlotA.frame] in frame'. destruct (RealOutFrameA.open_frame F FB sv m' (ex_intro _ lo (ex_intro _ mid frame'))) as (hw & a & b & _ & cell' & _).
      exists pv,hw,fc',m',c'. split;[exact returned|]. split;[exact f0'|].
      split;[exact (conj fp' (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid frame')) cell') fk')))|].
      split;[exact pres|]. split;[exact (conj room (conj gz (conj mf di')))|]. split; [exact block' |]. split; [rewrite hit; split; [lia | apply Z.ltb_lt; reflexivity] |exact hit].
Qed.
End Entry.
