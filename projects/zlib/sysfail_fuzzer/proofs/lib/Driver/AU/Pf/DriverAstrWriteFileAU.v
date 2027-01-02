(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGzipAU DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRestoreAU GzHeapWriteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_store SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallFsAU GzArmCallSAU SAU_A53_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
Import ListNotations.
Open Scope Z_scope.

Local Lemma sc_empty44 : forall m : mem, exists junk, rw_cells psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io [CB 0 junk].
Proof.
  intros m. exists []. assert (B : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io <= 2^64) by (split; apply Z.leb_le; vm_compute; reflexivity).
  split.
  - split; [repeat split|apply Mem.bytes_at_nil; exact B].
  - change (Mem.wr_at psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io 0). unfold Mem.wr_at. split; [lia|]. split; [lia|intros; lia].
Qed.

Section Refile.
  Context {rc : runConstT}.
  Variable RESV : list (Z*Z).
  #[local] Abbreviation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
  #[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation gd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA.
  #[local] Abbreviation gi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA.
  #[local] Abbreviation gr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA.
  Hypothesis LR_GZ53 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A53_slot.slot_rep53_law librep gr gd gi.
  Lemma sa44_refile : forall F FB R0 R d0 d s m0 m c sv LA LBL err slot e g pv n sent s9 s10 s11 r g' d5 s5 R5 ms5,
    ctx53 RESV F FB sv -> st53c librep hp AI F FB R d s m c sv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) R d s m c LA LBL err ->
    room53 d0 0 d -> gz_roomSAU d -> e = nthN slot (d_h d) h_empty -> h_kind e = K_GZ -> gzslot53 d c slot g pv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m ->
    write_exit44 AI gd gi gr F FB R d s m LA LBL slot g pv n sent s9 s10 s11 ((r,g'),d5) s5 R5 ms5 ->
    let d6 := slot_store44 d5 slot e g' in exists m5 fc5,
    ret53 F FB (w44 (FB+192)) SAU_A44_pc.SA44_RET_GZW (w44 r) (w44 n) (w44 pv) (w44 (Z.b2z sent)) s9 s10 s11 fc5 m5 ms5 /\ frm0 fc5
    /\ st53c librep hp AI F FB R5 d6 s5 m5 c sv /\ room53 d0 8 d6 /\ gzslot53 d6 c slot g' pv /\ GzStateS.gz_s32 r
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R5 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m5.
  Proof.
    intros F FB R0 R d0 d s m0 m c sv LA LBL err slot e g pv n sent s9 s10 s11 r g' d5 s5 R5 ms5
      CTX (FP & MC & (lo & mid & DF) & DK) MO RM GR EE HK SLOT FK PR EX d6.
    destruct EX as (m5 & fc5 & LBL5 & RT & FC & POST & BK & LK & HANDLE5 & RF & ZE & SO & TICKS & RC & MODE & LOW & SUM & ER).
    pose proof RM as (_ & _ & _ & DI). pose proof CTX as (OK & SP & FBK & LEN & _). pose proof SLOT as (PV & SI & HG & PW).
    pose proof (write_handle44 librep gd gi gr hp AI F FB R d s m c LA LBL err slot g pv LR_GZ53 MO DI SLOT) as (HREP & IH).
    destruct (proj1 HREP) as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 & SELF & _).
    assert (ERR : err = w44 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto). subst err.
    assert (DH : d_h d5 = d_h d) by (rewrite ZE;reflexivity).
    assert (DS : d_steps d5 = d_steps d) by (rewrite ZE;reflexivity).
    assert (RUN : GzBoundS.gz_runU (d_steps d5) g').
    { pose proof (proj2 GR slot g SI HG) as OLD. rewrite DS. replace (d_steps d) with (d_steps d-1+1) by lia.
      eapply GzBoundS_proof.gz_runU_step;eauto;pose proof (proj1 GR);lia. }
    assert (BUD : 0<=d_alloc_n d5<2^31).
    { pose proof (vw_alloc_n _ (di_wf _ DI)). destruct RM as (((_ & AR & _) & _) & _ & MF & _).
      pose proof (ArmKitPA.mf_alloc_nA _ _ _ MF);unfold ARM_TICKS_MAX in AR;lia. }
    assert (EQ : d6 = GzSlotUpdatesA.store d5 slot g').
    { unfold d6,slot_store44,slot_entry44,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h. now rewrite DH,EE. }
    pose proof (DriverAstrGzipAU.restore F FB R R5 d d5 s s5 m m5 c LA LBL LBL5 slot g g' pv write_depth44 fc5
      (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g) 8 0 sv OK SP FBK FP LEN
      (ex_intro _ lo (ex_intro _ mid DF)) DK MO DI SI ltac:(now rewrite <- EE) HG PW SELF IH RF ZE
      BUD SO ER MODE RUN (proj1 HANDLE5) LK (fun a H=>or_introl H) ltac:(lia) (sc_empty44 m5)
      (proj1 depth_room44) ltac:(pose proof (proj2 depth_room44);lia)) as REST.
    specialize (REST ltac:(destruct POST as [BODY TAIL];split;[|exact TAIL];
      destruct BODY as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & [NRT EXTRA] & LAST);
      unfold GzCallAU.gz_dpostA;repeat (first [assumption|split]))).
    rewrite <- EQ in REST. destruct REST as (FP5 & MC5 & DF5 & DK5 & PR5 & DI6 & DI5).
    exists m5,fc5. split;[exact RT|]. split;[exact FC|]. split;[exact (conj FP5 (conj MC5 (conj DF5 DK5)))|].
    split;[eapply store_room44;[exact RM|exact ZE|exact TICKS|exact (di_ids _ DI5)|exact (di_wf _ DI6)]|].
    split.
    { split;[exact PV|]. split;[exact SI|]. split;[|exact PW]. rewrite EQ.
      change (h_p (nthN slot (d_h (GzSlotUpdatesA.store d5 slot g')) h_empty)=Some (ZO_gz g')).
      rewrite (GzSlotUpdatesA.get_stored _ _ _ DI5 SI);reflexivity. }
    split;[exact RC|]. split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact FK|exact (proj1 (proj1 POST))]|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;eassumption.
  Qed.
End Refile.
