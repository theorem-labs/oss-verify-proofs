(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrDeflateParamsMessageAU
  DriverAstrDeflateParamsPendingAU DriverAstrDeflateParamsScopeAU DriverAstrPrimeCalleeFrameAU DriverAstrDeflateParamsAU
  DeflatePrimeBodyA DeflateParamsSlotAU BufferSourceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_hinsPfA A_nsiteS AFpZoneSAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3 ModelFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q:=DeflatePrimeBodyA.
Module S:=DriverAstrDeflateParamsScopeAU.
Module P:=DriverAstrDeflateParamsPendingAU.
Module Frame:=DriverAstrPrimeCalleeFrameAU.
Module Msg:=DriverAstrDeflateParamsMessageAU.
Module Source:=BufferSourceAU.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Note:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Definition tag:=DslBytes.s "  out"%string.
Definition tag_address:=0x22640%Z.
Definition message_setup:=(AddrAUS.f_dsl_step+0x10d8)%Z.
Section Report.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem finish F FB R0 d0 m0 R d s m c sv hw p q slot z ds n pv so rv cap out
    t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 fr fc :
  Q.ctx09 resv F FB sv -> S.frame F FB R d s m c sv hw p q ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> Q.room09 d0 22 d ->
  DeflateParamsSlotAU.held04 d slot z ds n -> nthN slot (pws c) 0=pv -> -2^31<=rv<2^31 -> frm0 fc ->
  0<so<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz so)] -> 0<=zlength out<=16384 ->
  rw_cells psegsAUS m so [CB (length out) (to_bytes out)] -> Forall (fun b=>0<=b<256) out ->
  rw_cells psegsAUS m (ac_s1 F+56) [C8 (wz (Z.shiftr (pv+24) 3+SHB))] -> rw_cells psegsAUS m (ac_s1 F+64) [C8 (wz (pv+24))] ->
  implMDA R (bindD (zreport psa_so set_so_psa tag rv out) (fun _=>bindD (Msg.Gen.note_msg psa_so set_so_psa z)
    (fun _=>retD (ZArmsD.rc_okZ rv))) d) s (DriverAstrDeflateParamsAU.returned F FB R0 d0 m0 sv)
    (MS (arm_regsSAU F FB (wz (V_A F)) (wz message_setup) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz tag_address)
      (wz rv) (wz so) (wz (zlength out)) a5 a6 a7 (wz pv) (wz (pv+32)) (wz (FB+416)) (wz rv) (wz cap)
      (wz (Z.shiftr (pv+32) 3+SHB)) t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_report) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx scope grow pf room held ptr range f0 positive global size payload typed c56 c64.
  pose proof ctx as (ok & top & fake & len & reserved). pose proof scope as (fp & inv & _ & rest & (gap & xp & pad & xq) & sh).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & free0 & free3 & _).
  pose proof ok as (aligned & floor & depth & hi & _). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
  pose proof (@ATOP_hi rc) as top0. unfold ATOP_MAX in top0.
  destruct (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) inv)) as (la & lb & er & opened).
  pose proof opened as (_ & _ & _ & _ & scratch & heap & _).
  assert (gs:glob_shzSAU m) by (unfold Heap.MemInvAo in opened;tauto).
  set (source:=Source.Output so).
  pose proof (Source.find (arm_ctxA F FB) R s m la lb source d (conj positive global) scratch heap) as member.
  pose proof (Source.bounds (arm_ctxA F FB) R s m la lb source heap member) as limits. change (0<=so /\ so+16384<=ATOP) in limits.
  assert (regs:0<zlength out -> shz psegsAUS m so (zlength out) /\ rng R so (zlength out) /\ rng R (shadow_of so) (Z.of_nat (nshz so (zlength out)))).
  { intro pos. destruct (Source.regions (arm_ctxA F FB) R s m la lb source (zlength out) member heap fp gs (conj pos (proj2 size)))
      as (shz & win & r & shade). split;[exact shz|]. split;[exact r|].
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng R so (zlength out)) in shade.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in shade.
    eapply ExecF.rng_sub';[exact shade|]. unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,nshz,SHB.
    rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations;lia). Z.div_mod_to_equations;lia. }
  assert (contents:bytes_at psegsAUS m so (to_bytes out)).
  { pose proof (rw_cells_bytes_at _ _ _ _ payload) as b. cbn [cells_bytes cbytes app] in b;now rewrite app_nil_r in b. }
  pose proof room as (entry & gz & mf & di). pose proof (ArmKitPA.mf_out_bytesA _ _ _ mf) as ob.
  pose proof entry as ((_ & _ & ob0) & _);unfold ARM_OUT_MAX,ARM_NOTES_MAX in ob0.
  assert (bytes:d_out_bytes d+239<2^63) by lia.
  unfold arm_regsSAU. eapply B.implMDA_bindD13.
  - eapply (DriverAstrCallsAU.report (arm_ctxA F FB) R d s m c tag out tag_address so rv (ac_s1 F));
      [exact site|exact fp|exact inv|exact free0|exact free3| | | |vm_compute;reflexivity|vm_compute;lia|exact range
      |exact typed|exact contents|lia|lia|lia|left;change (so+zlength out<=ac_lo F);lia
      |intros pos;exact (proj1 (proj2 (regs pos)))|intros pos;exact (proj2 (proj2 (regs pos)))|intros pos;exact (proj1 (regs pos))|exact bytes|exact f0].
    + change (ac_sp F-ARM_STACK_A+Note.NOTE_STACK_A<=ac_s1 F);unfold ARM_STACK_A,Note.NOTE_STACK_A;lia.
    + change (ac_s1 F<=ac_sp F-32);lia.
    + Z.div_mod_to_equations;lia.
  - intros u dx sx Rx last (grown & post).
    destruct post as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & fx & mx & machine
      & f0' & updated & inv' & kept & mu & wm & same).
    cbn [snd] in updated. set (line:=firstn 239 (report_line tag rv out)) in *. set (cx:=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line))) in *.
    assert (fp':fpA (arm_ctxA F FB) Rx) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
    pose proof (Frame.disjoint_vm resv F FB R d s m c sv ctx inv) as apart.
    assert (clear:forall a,FB<=a<FB+1024 -> ~winVA (arm_ctxA F FB) a) by
      (intros j bound;change (~(V_A F<=j<V_A F+SAU_V_SIZE));lia).
    assert (new:S.frame F FB Rx dx sx mx cx sv hw p q).
    { eapply (P.after resv);[exact ctx|exact scope|exact fp'|exact inv'|exact kept| |exact same| |].
      - intros j bj hit;contradiction (clear j bj).
      - eapply Frame.fake_cells;[lia|cbn;lia|exact xp|exact kept|]. cbn;intros j bj;apply clear;lia.
      - eapply Frame.fake_cells;[lia|cbn;lia|exact xq|exact kept|]. cbn;intros j bj;apply clear;lia. }
    assert (budget:Q.room09 d0 23 dx).
    { rewrite updated. assert (ll:zlength line<=239) by (unfold line,zlength;rewrite length_firstn;lia).
      split;[exact entry|]. split;[exact gz|]. split.
      - eapply (ArmKitPA.mf_transA 22 1 _ d);[exact mf| |lia|lia].
        apply SA_A05_proof_3.tune_mf_note05;[exact ll|exact (ModelFrameA.mf_pcfeA _ _ _ mf)].
      - apply ModelFrameA.vnote_dA_dinvA;[exact ll|exact bytes|exact di]. }
    assert (selected:DeflateParamsSlotAU.held04 dx slot z ds n).
    { rewrite updated. unfold Note.vnote_dA. cbv zeta. repeat match goal with |- context [if ?b then _ else _]=>destruct b end;exact held. }
    assert (words:forall off v,0<=off -> rw_cells psegsAUS m (ac_s1 F+off) [C8 v] -> rw_cells psegsAUS mx (ac_s1 F+off) [C8 v]).
    { intros off v lo cell. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact cell|].
      pose proof (rw_cells_bound _ _ _ _ cell). intros j inside;apply same;lia. }
    apply B.implMDA_prefix13. rewrite machine,MState.ret_pc_even by (vm_compute;intuition congruence).
    unfold message_setup. do 3 zstep. apply ExecF.evtF_done.
    eapply (Msg.finish resv F FB R0 d0 m0 Rx dx sx mx cx sv hw p q slot z ds n pv rv cap 23);
      first [exact ctx|exact new|exact budget|exact selected|exact ptr|exact range|exact f0'|solve [eapply words;[lia|eassumption]]|lia|idtac].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption.
    + eapply B.presFA_trans13;[exact pf|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact kept];intros j hj;right;exact hj.
Qed.
End Report.
