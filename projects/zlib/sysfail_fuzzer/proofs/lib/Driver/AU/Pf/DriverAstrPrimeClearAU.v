(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrHsetFrameAU DriverAstrPrimeCalleeFrameAU DriverAstrPrimeScopeAU DriverAstrResetSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflatePrimeBodyA PrimeSlotA DriverAstrPrimeScopeAU DriverAstrPrimeCalleeFrameAU CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require HsetFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA QueryStackAU A_hinsPfA ArmHsetSA LibLawsSlotA LibLawsSlotSetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
Section Site.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
#[local] Abbreviation ctx09 := (Q.ctx09 resv).
#[local] Abbreviation IN09 := DriverAstrPrimeScopeAU.frame.
#[local] Abbreviation room09 := Q.room09.
#[local] Abbreviation hs09 := Q.hs09.
Lemma clear : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw p q : word) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (pv : Z),
    ctx09 F FB sv -> IN09 F FB RNG (hs09 d slot z ds hnv) s m c sv hw p q -> room09 d0 21 (hs09 d slot z ds hnv) ->
    nthN slot (pws c) 0 = pv -> 0 < pv -> (slot < 16)%N -> 0 <= hnv < 2^64 ->
    exists islot : Z,
      VAT psegsAUS m (V_A F) c /\ vmc_wf c /\ shz0 psegsAUS m (V_A F) VSIZE
      /\ 0 <= V_A F /\ V_A F + 648 <= 2^47
      /\ hset_findA (mv_h c) 0 16 pv = Some islot
      /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
          forall (n0 : Z) (m1 : mem),
           nth_error (mv_h c) (Z.to_nat islot) = Some (3, pv, n0) ->
           munch [(V_A F+192,V_A F+576);(ac_s1 F-16,ac_s1 F)] m m1 -> wmono psegsAUS m m1 -> mem_inv psegsAUS m1 ->
           VAT psegsAUS m1 (V_A F) (vset_h c (kset_nth (Z.to_nat islot) (mv_h c) (3, pv, Z.land hnv (-257)))) ->
           IN09 F FB RNG (hs09 d slot z ds (Z.land hnv (-257))) s m1
             (vset_h c (kset_nth (Z.to_nat islot) (mv_h c) (3, pv, Z.land hnv (-257)))) sv hw p q
           /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m1
           /\ room09 d0 21 (hs09 d slot z ds (Z.land hnv (-257)))
           /\ nthN slot (pws (vset_h c (kset_nth (Z.to_nat islot) (mv_h c) (3, pv, Z.land hnv (-257))))) 0 = pv).
Proof.
  intros F FB R d0 d s m c sv hw p q slot n z ds pv ctx open_state (room & gz & mf & di) <- pos small nr.
  pose proof ctx as (ok & top & bk & len & reserved). pose proof open_state as (fp & inv & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeSlotA.member d slot z ds n small di) as at_slot.
  set (old:=hs09 d slot z ds n) in *. set (ptr:=nthN slot (pws c) 0) in *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok bk) as (site & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.hset_openSA LR HP AI ltac:(exact (DriverAstrRepAU.kinds)) ltac:(exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_hp_nzA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full))
    ltac:(exact DriverAstrResetSlotAU.words_apart) (arm_ctxA F FB) R old s m c slot z ds n site fp inv small at_slot)
    as (vat & wf & vsh & mi & vpos & vu & va & vmem & vr & vsr & pr & hn & found & physical).
  exists (Z.of_N slot). split;[exact vat|]. split;[exact wf|]. split;[exact vsh|].
  split;[change (0<V_A F) in vpos;lia|]. split;[exact vu|]. split;[exact found|]. intros status n0 m1 at_old mu mono mi1 vat1.
  set (num:=Z.land n (-257)). set (c':=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.hsc_HS slot ptr num c).
  set (next:=hs09 d slot z ds num).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.hset_clear_closeSA LR HP AI ltac:(exact DriverAstrResetSlotAU.clear_flag)
    DriverAstrHsetFrameAU.reframe
    (arm_ctxA F FB) R old s m c slot z ds n m1 (ac_s1 F) ltac:(pose proof ok as (_ & _ & floor & _);change (ac_lo F+4096<=ac_s1 F-16);unfold ARM_STACK_A,SAU_DS_FRAME in *;lia) ltac:(change (ac_s1 F<=ac_sp F-32);unfold SAU_DS_FRAME in top;lia) site inv small at_slot nr status mu mono mi1 vat1) as (inv' & pr').
  assert (sameSlot:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.def_slot_setHS old slot z ds num=next) by apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PrimeSlotA.overwrite.
  change (MemInvAc LR HP AI (arm_ctxA F FB) R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.def_slot_setHS old slot z ds num) s m1 c') in inv'.
  rewrite sameSlot in inv'.
  assert (lo0:0<=ac_s1 F).
  { pose proof ok as (_ & a & b & _). pose proof (@ATOP_lo rc). unfold SAU_DS_FRAME,ARM_STACK_A in *;lia. }
  assert (same:forall a, ac_s1 F<=a<2^64 -> m1 (Mem.wa a)=m (Mem.wa a)).
  { intros a ha. apply mu. cbn [outside fst snd]. unfold Mem.wa. rewrite unsigned_lit by lia.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.v_belowA (arm_ctxA F FB) site) as bound. change (V_A F+SAU_V_SIZE<=ac_lo F) in bound.
    pose proof ok as (_ & _ & floor & _). unfold ARM_STACK_A,SAU_DS_FRAME,SAU_V_SIZE in *;split;[lia|split;[lia|exact I]]. }
  split;[eapply (DriverAstrPrimeCalleeFrameAU.vm_after resv);[exact ctx|exact open_state|exact fp|exact inv'|exact pr'|exact same]|].
  split;[apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.presFA_winArmHS;exact pr'|].
  assert (nextWF:vm_wf next).
  { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) inv') as (LA & LB & er & _ & _ & wf' & _);exact wf'. }
  split.
  - split;[exact room|]. split;[exact gz|]. split.
    + rewrite <-sameSlot. apply SA_A05_proof_3.tune_mf_slot05;exact mf.
    + rewrite <-sameSlot. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateReset_siteSA_proof.dinv_set_hDR;[exact di| | | |].
      * change (length (d_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.def_slot_setHS old slot z ds num))=16%nat). now rewrite sameSlot;apply vw_h_len.
      * change (Forall (fun e=>0<=h_kind e<=64 /\ 0<=h_n e<2^64) (d_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.def_slot_setHS old slot z ds num))). now rewrite sameSlot;apply vw_h.
      * rewrite KitFacts.set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.Forall_set_nthHS;[exact (di_h0 _ di)|cbn [h_kind];discriminate].
      * rewrite KitFacts.set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.Forall_set_nthHS;[exact (di_bytes _ di)|intros bs [e|e];discriminate].
  - change (nthN slot (pws c') 0=ptr). unfold c';rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmHsetSA.pws_hscHS c slot 3 ptr n num physical);reflexivity.
Qed.
End Site.
