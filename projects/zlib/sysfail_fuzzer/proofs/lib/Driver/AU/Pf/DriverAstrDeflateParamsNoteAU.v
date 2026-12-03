(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsPendingAU DriverAstrDeflateParamsScopeAU
  DriverAstrPrimeCalleeFrameAU DriverAstrCallsAU DeflateParamsCellsA DeflatePrimeBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmLocalKitSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3 ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A04_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Module Scope:=DriverAstrDeflateParamsScopeAU.
Module P:=DriverAstrDeflateParamsPendingAU.
Module Frame:=DriverAstrPrimeCalleeFrameAU.
Module Call:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Definition note_return := (AddrAUS.f_dsl_step+0x1094)%Z.
Definition format_address := 0x22780%Z.
Section Report.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem from_pending F FB R d0 d s m c sv hw pv lvl strategy capacity rcval pend bits a0 fc ms :
  let line:=SU_A04_H.dparams_line4U lvl strategy rcval pend bits in
  Q.ctx09 resv F FB sv -> Scope.frame F FB R d s m c sv hw (wz pend) (wz bits) ->
  Q.room09 d0 21 d -> -1<=lvl<=9 -> 0<=strategy<=4 -> -2^31<=rcval<2^31 ->
  0<=pend<2^31 -> 0<=bits<2^31 -> frm0 fc -> rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] ->
  Q.ret09 F FB (wz (FB+432)) P.pending_return a0 (wz pv) (wz rcval) (wz (FB+416)) (wz lvl) (wz capacity) (wz strategy) fc m ms ->
  implMDA R (znote psa_so set_so_psa line d) s (fun r sx Rx last =>
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ exists v fx mx,
    Q.ret09 F FB (wz (FB+432)) note_return v (wz pv) (wz rcval) (wz (FB+416)) (wz rcval) (wz capacity) (wz strategy) fx mx last /\
    frm0 fx /\ Scope.frame F FB Rx (snd r) sx mx (U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line))) sv hw (wz pend) (wz bits) /\
    Q.room09 d0 22 (snd r) /\ snd r=Call.vnote_dA true line d /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
    (forall a,ac_s1 F<=a<2^64 -> mx (Mem.wa a)=m (Mem.wa a)) /\ wmono psegsAUS m mx /\
    munch (Call.noteWA (arm_ctxA F FB) (ac_s1 F)) m mx) ms.
Proof.
  intros line ctx old (room & gz & mf & di) lr sr rr pr br f0 saved ret.
  pose proof ctx as (ok & top & fake & len & reserve).
  pose proof old as (fp & inv & _ & rest & (gap & xp & xg & xq) & sh).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F FB R d s m c inv) as aligned.
  pose proof (Scope.bounds FB fake) as (fb0 & fbtop & _).
  pose proof (B.hn_num13 resv F FB sv ctx) as (spos & shi & salign).
  pose proof ok as (s32 & floor & depth & upper & _ & _ & _ & ceiling & _).
  unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
  assert (sp16:ac_s1 F mod 16=0) by (Z.div_mod_to_equations;lia).
  assert (r88:rng R (ac_s1 F+88) 8).
  { destruct fp as (stk & _). pose proof (@ATOP_lo rc). unfold ATOP_MIN in *. eapply ExecF.rng_sub';[exact stk|lia]. }
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_rngA LR HP AI F FB R d s m c 416 20 52 3
    DeflateParamsCellsA.span_ok fp inv) as (dr & srng).
  assert (rp:rng R (FB+416) 4) by (eapply ExecF.rng_sub';[exact dr|lia]).
  assert (rb:rng R (FB+432) 4) by (eapply ExecF.rng_sub';[exact dr|lia]).
  pose proof (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv) as mi.
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as ob.
  pose proof room as ((_ & _ & ob0) & _). unfold ARM_OUT_MAX,ARM_NOTES_MAX in ob0.
  assert (bytes:d_out_bytes d+239<2^63) by lia.
  destruct ret as (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->).
  apply B.implMDA_prefix13. unfold arm_regsSAU,P.pending_return. do 10 zstep. apply ExecF.evtF_done.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (DriverAstrCallsAU.note (arm_ctxA F FB) R d s m c ZF_def_params_lvl line
        [PA_i lvl;PA_i strategy;PA_i rcval;PA_u pend;PA_i bits] format_address (ac_s1 F) []);
      [exact site|exact fp|exact inv|exact free0|exact free3| | |exact sp16| | | | | | | |exact bytes|exact f0].
    - change (ac_sp F-ARM_STACK_A+Call.NOTE_STACK_A<=ac_s1 F). unfold ARM_STACK_A,Call.NOTE_STACK_A;lia.
    - change (ac_s1 F+8*0<=ac_sp F-32);lia.
    - apply bytes_at_nil;lia.
    - vm_compute;reflexivity.
    - cbn [Call.args_staticA app]. repeat split;first [apply SU_A15_lib.arg_i_ofSU;lia|apply SU_A15_lib.arg_u_ofSU;lia|rewrite SU_A04_H.sx32_lit32U4; rewrite ?Z.mod_small by lia; lia|lia].
    - apply SU_A04_H.zline_dparams4U;lia.
    - vm_compute;reflexivity.
    - apply SU_A04_H.dparams_line4U_len.
    - apply SU_A04_H.dparams_line4U_bytes. }
  intros [u dx] sx Rx last (grown & post).
  destruct post as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fx & mx & ->
    & f0' & set_d & inv' & kept & mu & wm & same).
  split;[exact grown|]. exists y10,fx,mx. split.
  { unfold Q.ret09. rewrite (MState.ret_pc_even note_return) by (vm_compute;intuition congruence). do 16 eexists;reflexivity. }
  split;[exact f0'|]. split.
  - assert (fp':fpA (arm_ctxA F FB) Rx) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
    pose proof (Frame.disjoint_vm resv F FB R d s m c sv ctx inv) as apart.
    assert (clear:forall a,FB<=a<FB+1024 -> ~winVA (arm_ctxA F FB) a) by
      (intros a bound;change (~(V_A F<=a<V_A F+SAU_V_SIZE));lia).
    eapply (P.after resv);[exact ctx|exact old|exact fp'|exact inv'|exact kept| |exact same| |].
    + intros a ha hit;contradiction (clear a ha).
    + eapply Frame.fake_cells;[lia|cbn;lia|exact xp|exact kept|]. cbn;intros a bound;apply clear;lia.
    + eapply Frame.fake_cells;[lia|cbn;lia|exact xq|exact kept|]. cbn;intros a bound;apply clear;lia.
  - split.
    + rewrite set_d. pose proof (SU_A04_H.dparams_line4U_len lvl strategy rcval pend bits) as ll.
      split;[exact room|]. split;[exact gz|]. split.
      * eapply (ArmKitPA.mf_transA 21 1 _ d);[exact mf| |lia|lia].
        apply SA_A05_proof_3.tune_mf_note05;[exact (proj2 ll)|exact (ModelFrameA.mf_pcfeA _ _ _ mf)].
      * apply ModelFrameA.vnote_dA_dinvA;[exact (proj2 ll)|exact bytes|exact di].
    + split;[exact set_d|]. split;[|exact (conj same (conj wm mu))].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept];intros a h;right;exact h.
Qed.
End Report.
