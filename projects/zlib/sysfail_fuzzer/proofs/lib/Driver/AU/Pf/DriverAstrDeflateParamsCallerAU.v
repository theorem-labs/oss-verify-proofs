(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateParamsInputAU DriverAstrDeflateParamsWantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflatePrimeEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU DeflateParamsStepsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA DriverAstrDeflatePrimeEntryAU DeflateParamsWantAU DeflateParamsInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverDispatchA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module P := DeflatePrimeBodyA.
Section Caller.
Context {rc : runConstT}.
Variable resv : list (Z*Z).
Variable close : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation defh := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh.
#[local] Abbreviation state := (P.st09c LR HP AI).
#[local] Abbreviation ctx := (P.ctx09 resv).

Lemma enter F FB R d s m lo mid sv
    ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 fr fc
    (K : option defh -> N -> N -> zt -> MDA Z) Q :
  ctx F FB sv -> fpA F R -> MemInvA LR HP AI (arm_ctxA F FB) R d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
  dinv d -> dblk d -> arm_roomA d -> gz_roomSAU d -> frm0 fc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
  (forall w d4 s2 R2 m4 c4 pv hw lv st fc2 ms,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R2 -> frm0 fc2 ->
    state F FB R2 d4 s2 m4 c4 sv hw -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m4 ->
    P.room09 d 21 d4 -> dblk d4 -> P.wres09 w d4 c4 pv hw ->
    0<=lv<256 -> 0<=st<256 -> rw_cells psegsAUS m4 (ac_s1 F+88) [C8 (wz (V_A F))] ->
    P.ret09 F FB (wz 2) params_strategy_return (wz st) (wz pv) (wz (FB+416)) (wz (FB+432)) (wz lv) (wz SHB) (wz (V_A F)) fc2 m4 ms ->
    implMDA R2 (K w (Z.to_N lv mod 11)%N (Z.to_N st mod 5)%N (d_t d4) d4) s2 Q ms) ->
  implMDA R (bindD (P.mWD09 resv) (fun w => bindD (dsl_choice 11) (fun lv => bindD (dsl_choice 5)
               (fun st => bindD tget (fun t => K w lv st t)))) d) s Q
    (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
         s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6) fr (wz (SAU_ARM_ENTRY 4)) fc None m (seg_rom psegsAUS)).
Proof.
  intros cx fp inv df fk di blk room gz f0 kit done.
  pose proof (B.hn_num13 resv F FB sv cx) as (low & high & align).
  pose proof (B.rng_hn13 resv F FB sv R cx fp) as hr.
  assert (valid:mem_inv psegsAUS m) by (destruct inv as (c & mc);exact (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ mc)).
  destruct (DriverAstrDeflatePrimeEntryAU.store resv F FB R d s m lo mid sv cx fp inv df fk) as (w0 & cell & next).
  assert (r0:P.room09 d 0 d).
  { pose proof room as ((bound & _) & _). exact (conj room (conj gz (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) bound) di))). }
  rewrite <- entry_address. apply B.implMDA_prefix13. unfold arm_regsSAU.
  eapply (want_entry fr fc (ac_s1 F) FB _ R w0 m);[exact low|exact high|exact align|exact valid|exact cell|exact hr|].
  intros m1 mu wm mi n1. apply ExecF.evtF_done. destruct (next m1 mu wm mi n1) as (st1 & pr1).
  pose proof st1 as (c1 & _ & inv1 & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep _ _ m m1 kit pr1 (B.minvc_glob13 LR HP AI _ _ _ _ _ _ inv1)) as kit1.
  eapply B.implMDA_bindD13.
  - eapply (DriverAstrDeflateParamsWantAU.want resv close F FB R d s m1 sv);[exact cx|exact st1|exact r0|exact blk|exact kit1|exact f0].
  - cbv beta. intros w d2 s2 R2 ms2 (grow & pv & hw & fc2 & m2 & c2 & rt2 & f2 & st2 & pr2 & r2 & hit2 & blk2).
    cbn [fst snd] in *. destruct rt2 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fr2 & ->).
    apply B.implMDA_prefix13. unfold arm_regsSAU. eapply level_entry. apply ExecF.evtF_done.
    eapply (DriverAstrDeflateParamsInputAU.choice resv F FB R2 d d2 s2 m2 c2 sv hw w pv 11 params_level_return);
      [exact cx|exact st2|exact r2|exact hit2|exact blk2|lia|reflexivity|vm_compute; intuition congruence|].
    intros lv d3 c3 m3 ms3 rt3 st3 r3 hit3 blk3 lv_bounds pr3 _.
    destruct rt3 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fr3 & ->).
    destruct (DriverAstrDeflateParamsInputAU.saved_vm resv F FB R2 d3 s2 m3 c3 sv hw cx st3)
      as (s_low & s_align & mi3 & wr3 & range3 & st3' & pr3' & saved).
    apply B.implMDA_prefix13. unfold arm_regsSAU. eapply strategy_entry;
      [exact s_low|exact s_align|exact mi3|exact wr3|exact range3|apply ExecF.evtF_done].
    eapply (DriverAstrDeflateParamsInputAU.choice resv F FB R2 d d3 s2 _ c3 sv hw w pv 5 params_strategy_return);
      [exact cx|exact st3'|exact r3|exact hit3|exact blk3|lia|reflexivity|vm_compute; intuition congruence|].
    intros st d4 c4 m4 ms4 rt4 st4 r4 hit4 blk4 st_bounds pr4 keep4.
    eapply (B.implMDA_pure13 R2 tget (fun d' : DS => (d_t d',d')));[intros;reflexivity|]. cbn [fst snd].
    eapply (done w d4 s2 R2 m4 c4 pv hw lv st fc2 ms4);
      first [exact grow|exact f2|exact st4|exact r4|exact blk4|exact hit4|exact lv_bounds|exact st_bounds|exact rt4
            |exact (keep4 (ac_s1 F+88) [C8 (wz (V_A F))] ltac:(lia) saved)|idtac].
    eapply B.presFA_trans13;[exact pr1|]. eapply B.presFA_trans13;[exact pr2|].
    eapply B.presFA_trans13;[exact pr3|]. eapply B.presFA_trans13;[exact pr3'|exact pr4].
Qed.
End Caller.
