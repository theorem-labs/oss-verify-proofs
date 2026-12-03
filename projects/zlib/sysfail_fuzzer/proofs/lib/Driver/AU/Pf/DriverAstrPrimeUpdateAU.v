(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflatePrimeCallAU DriverAstrPrimeCalleeFrameAU DriverAstrPrimeScopeAU DriverAstrResetCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU PrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA PrimeSlotA DriverAstrPrimeScopeAU DriverAstrPrimeCalleeFrameAU
  DriverAstrDeflatePrimeCallAU DeflateResetCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflatePrime_siteSA deflateReset_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateApi2 DeflateState ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14 Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Module Frames := DriverAstrPrimeCalleeFrameAU.
Section Update.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx09 := (Q.ctx09 resv).
#[local] Abbreviation IN09 := DriverAstrPrimeScopeAU.frame.
#[local] Abbreviation room09 := Q.room09.
#[local] Abbreviation hs09 := Q.hs09.
#[local] Abbreviation in_post09 := (Q.in_post09 AI IN09).
#[local] Abbreviation dcheck := Deflate.deflateStateCheck.
#[local] Abbreviation dreset14 := Api14.deflateReset14_m.
#[local] Abbreviation dprime14 := Api14.deflatePrime14_m.

Lemma stack F : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
  ac_s1 F<=ac_sp F-32 /\ ac_s1 F mod 16=0 /\ ac_sp F-ARM_STACK_A+16384<=ac_s1 F.
Proof.
  intros (aligned & _) pos. unfold SAU_DS_FRAME,ARM_STACK_A in *;Z.div_mod_to_equations;lia.
Qed.

Lemma update F FB R d0 d s m c m' sv hw p q slot z ds n z' ds' :
  ctx09 F FB sv -> IN09 F FB R (hs09 d slot z ds n) s m c sv hw p q ->
  room09 d0 21 (hs09 d slot z ds n) ->
  MemInvAc LR HP AI (arm_ctxA F FB) R (hs09 (hs09 d slot z ds n) slot z' ds' n) s m' c ->
  dinv (hs09 (hs09 d slot z ds n) slot z' ds' n) ->
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' ->
  (forall a,ac_s1 F <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
  IN09 F FB R (hs09 d slot z' ds' n) s m' c sv hw p q /\ room09 d0 21 (hs09 d slot z' ds' n).
Proof.
  intros ctx old (room & gz & mf & di) inv' di' pr same. rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeSlotA.overwrite d slot z ds n z' ds' n).
  split;[eapply (Frames.vm_after resv);[exact ctx|exact old|exact (proj1 old)|exact inv'|exact pr|exact same]|].
  exact (conj room (conj gz (conj (SA_A05_proof_3.tune_mf_slot05 _ _ _ _ _ _ _ mf) di'))).
Qed.

Local Ltac result_reg ret := unfold Q.ret09; rewrite (MState.ret_pc_even ret) by (vm_compute;intuition congruence);
  do 16 eexists;reflexivity.
Local Ltac keep_width pr := eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;
  [|exact pr];intros a h;right;exact h.

Lemma reset : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (hnv : Z) (z : zstrm) (ds ds' : deflate_state) (zr : ZRet) (pv : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> IN09 F FB RNG (hs09 d slot z ds hnv) s m c sv hw p q -> room09 d0 21 (hs09 d slot z ds hnv) ->
    nthN slot (pws c) 0 = pv -> (slot < 16)%N -> frm0 fc ->
    dreset14 ds (mkZCall [] 0 z) = (ds', zr) ->
    evtFA psegsAUS RNG
      (fun ms' => -2^31 <= zr_rc zr < 2^31
                  /\ (zr_rc zr = 0 -> ds_status ds' = INIT_STATE \/ ds_status ds' = GZIP_STATE)
                  /\ in_post09 F FB RNG d0 (hs09 d slot (zr_strm zr) ds' hnv) s m c sv hw p q (wz 2) SA9_RET_RESET
                       s6 s7 s8 s9 s10 s11 (wz (zr_rc zr)) ms')
      (MS (arm_regsSAU F FB (wz 2) (wz SA9_RET_RESET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) a1
             a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m c sv hw p q slot hn z ds ds1 zr pv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ctx old room ptr small f0 model.
  pose proof ctx as (ok & top & fake & len & reserve). pose proof old as (fp & inv & _). pose proof room as (_ & _ & _ & di).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & _).
  destruct (stack F ok top) as (space & align & depth). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeSlotA.member d slot z ds hn small di) as at_slot.
  rewrite <-ptr. unfold arm_regsSAU. eapply ExecF.evtF_mono.
  { eapply (DriverAstrResetCallAU.reset (arm_ctxA F FB) R (ac_s1 F) (hs09 d slot z ds hn) s m c slot z ds hn);
      [exact site|exact fp|exact inv|exact space|exact align|exact depth|exact di|exact small|exact at_slot|vm_compute;reflexivity|exact f0]. }
  intros ms h. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateReset_siteSA.dreset_postSA in h. rewrite model in h.
  destruct h as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc' & m' & -> & f0' & range & inv' & di' & pr & mono & same).
  split;[exact range|].
  split.
  { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as status;rewrite model in status;exact status. }
  exists fc',m'. split;[result_reg SA9_RET_RESET|]. split;[exact f0'|]. split;[keep_width pr|].
  eapply update;[exact ctx|exact old|exact room|exact inv'|exact di'|exact pr|exact same].
Qed.

Lemma prime : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (n : Z) (z : zstrm) (ds ds2 : deflate_state) (pv bm u rcv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx09 F FB sv -> IN09 F FB RNG (hs09 d slot z ds n) s m c sv hw p q -> room09 d0 21 (hs09 d slot z ds n) ->
    nthN slot (pws c) 0 = pv -> (slot < 16)%N -> frm0 fc -> 0 <= bm < 18 -> 0 <= u < 2^16 ->
    (dcheck ds = false -> ds_pending ds = 0) ->
    (dcheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
    dprime14 ds bm u = (ds2, rcv) ->
    evtFA psegsAUS RNG
      (fun ms' => -2^31 <= rcv < 2^31
                  /\ in_post09 F FB RNG d0 (hs09 d slot z ds2 n) s m c sv hw p q (wz bm) SA9_RET_PRIME
                       s6 s7 s8 s9 s10 s11 (wz rcv) ms')
      (MS (arm_regsSAU F FB (wz bm) (wz SA9_RET_PRIME) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz bm) (wz u)
             a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_deflatePrime) fc None m (seg_rom psegsAUS)).
Proof.
  intros F FB R d0 d s m c sv hw p q slot hn z ds ds1 pv bits value rcv t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc ctx old room ptr small f0 bits_bound value_bound pending_bound status model.
  pose proof ctx as (ok & top & fake & len & reserve). pose proof old as (fp & inv & _). pose proof room as (_ & _ & _ & di).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok fake) as (site & _).
  destruct (stack F ok top) as (space & align & depth). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeSlotA.member d slot z ds hn small di) as at_slot.
  rewrite <-ptr. unfold arm_regsSAU. eapply ExecF.evtF_mono.
  { eapply (DriverAstrDeflatePrimeCallAU.prime (arm_ctxA F FB) R (ac_s1 F) (hs09 d slot z ds hn) s m c slot z ds hn bits value);
      [exact site|exact fp|exact inv|exact space|exact align|exact depth|exact di|exact small|exact at_slot
      |lia|lia|exact pending_bound|exact status|vm_compute;reflexivity|exact f0]. }
  intros ms h. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflatePrime_siteSA.dprime_postSA in h. rewrite model in h.
  destruct h as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc' & m' & -> & f0' & range & inv' & di' & pr & mono & same).
  split;[exact range|].
  exists fc',m'. split;[result_reg SA9_RET_PRIME|]. split;[exact f0'|]. split;[keep_width pr|].
  eapply update;[exact ctx|exact old|exact room|exact inv'|exact di'|exact pr|exact same].
Qed.
End Update.
