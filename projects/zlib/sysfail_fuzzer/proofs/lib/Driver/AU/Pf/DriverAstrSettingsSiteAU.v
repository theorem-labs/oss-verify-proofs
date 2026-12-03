(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrGzipAU DriverAstrRepAU DriverAstrSerializationFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzipSettingsEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSettingsModelAU GzipRestoreAU GzipSettingsBranchAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzSetparamsSAU GzCallInstSAU GzRepsCAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseDepthA GzRhinvCAU GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof GzStateBlkA LibBlkMapA StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzSetparamsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module Native := GzSetparamsSAU.
Module Entry := GzipSettingsEntryAU.
Module Model := GzipSettingsModelAU.
Module Restore := GzipRestoreAU.
Module BS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.
Module Impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.

Section Call.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Local Notation AI := (@AInstanceFSAU.AI_SA rc).
  Local Notation lr := DriverAstrRepAU.rep.
  Local Notation hp := Entry.LR.hpA.
  Local Notation gd := GzRepsCAU.gz_defrepCA.
  Local Notation gi := GzRepsCAU.gz_infrepCA.
  Local Notation gr := GzRhinvCAU.gz_rhinvCA.
  Local Notation depth := DriverCloseDepthA.depth.
  Local Notation Gheap := (Entry.G.gzc_AHEAPA AI).
  Local Notation native_post := (Native.gzsetparams_postA Gheap (Entry.G.gzc_apresA AI)
    Entry.G.gzc_sched_repA Entry.G.gzc_sched_fpA Entry.G.gzc_rauxv_okA Entry.G.gzc_sys_cellsA
    Entry.G.gzc_errno_addrA Entry.G.gzc_sys_fpA Entry.G.gzc_rt_cellsA Entry.G.gzc_glob_shzA gd gi gr depth).
  Local Notation step := (Native.gzsetparams_zA resv StrError.strerror_m).
  Local Notation ret := (w44 Entry.B.params_return).
  Local Notation state := Entry.State.st53c.

  Definition native : Prop :=
    forall L R ra sp gp tp t0 t1 t2 s0 s1 p level strategy a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 fr fc m s d LB LBL FK g lo top,
    0 < p < 2^64 -> -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
    Native.gzsp_handleA gd gi gr m d LBL p g ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
    write_prekit44 AI resv depth GzSetparamsS.GZSETPARAMS_TICKS L R m s d LB LBL FK ra sp tp fc lo top ->
    Impl.implMDA R (step g level strategy d) s
      (native_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R LB LBL FK p g lo m top d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (w44 p) (w44 level) (w44 strategy) a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (w44 AddrAUS.f_gzsetparams) fc None m (seg_rom psegsAUS)).

  Definition post F FB R d m sv slot (e:handle zobj) pv level strategy s9 s10 s11
      (res : (Z * g44) * ds44) sx Rx msx :=
    let '((r,g'),dx) := res in
    let updated := sd_h dx (set_nthN slot (d_h dx) {|h_kind:=K_GZ; h_p:=Some (ZO_gz g'); h_n:=h_n e|}) in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\
    exists fc mx c,
      Entry.State.ret53 F FB (w44 (FB+288)) Entry.B.params_return (w44 r) (w44 pv) (w44 level) (w44 strategy) s9 s10 s11 fc mx msx /\
      frm0 fc /\ -2^31 <= r < 2^31 /\ state lr hp AI F FB Rx updated sx mx c sv /\ dinv updated /\
      nthN slot (d_h updated) h_empty = {|h_kind:=K_GZ; h_p:=Some (ZO_gz g'); h_n:=h_n e|} /\ nthN slot (pws c) 0 = pv /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ ArmKitPA.mfSA 9 d updated.

  Theorem invoke (callee:native) F FB R d s m c sv slot e pv g level strategy
      (t0 t1 t2 a3 a4 a5 a6 a7 s9 s10  t3 t4 t5 t6:word) fr fc :
    Entry.State.ctx53 resv F FB sv -> state lr hp AI F FB R d s m c sv -> dinv d ->
    1 <= d_steps d -> d_alloc_n d+32 < 2^31 -> frm0 fc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
    Entry.State.gzslot53 d c slot g pv -> e = nthN slot (d_h d) h_empty -> h_kind e = K_GZ ->
    GzBoundS.gz_runU (d_steps d-1) g -> -2 <= level <= 11 -> -2 <= strategy <= 6 ->
    Impl.implMDA R (step g level strategy d) s (post F FB R d m sv slot e pv level strategy s9 s10 (wz (V_A F)))
      (MS (arm_regsSAU F FB (w44 (FB+288)) ret (w44 (ac_gp F)) (w44 RATP_A)
        t0 t1 t2 (w44 pv) (w44 level) (w44 strategy) a3 a4 a5 a6 a7 (w44 pv) (w44 level) (w44 strategy)
        s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (w44 AddrAUS.f_gzsetparams) fc None m (seg_rom psegsAUS)).
  Proof.
    intros CTX (FP & MC & DF & DK) DI STEPS BUD FC KIT SLOT EE HK GB LV STR.
    pose proof CTX as (OK & SP & BK & LS & RSV).
    pose proof SLOT as (PV & SI & HG & PW).
    destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC) as [ordinary buffer].
    destruct (Entry.prepare resv F FB R d s m c sv fc slot g pv CTX FP ordinary DI BUD FC KIT SLOT)
      as (LA & LBL & err & MO & PIN & HANDLE & PRE).
    pose proof (proj2 (DriverAstrSerializationFrameAU.opened _ hp AI _ _ _ _ _ _ _ _ _) (conj MO buffer)) as strong.
    pose proof MO as (_ & _ & _ & _ & _ & HEAP & LR0 & _).
    assert (ERR : err=w44 (zt_errno (d_t d))) by (unfold Entry.Inv.MemInvAo in MO; tauto). subst err.
    pose proof (Entry.BL.LR_ZTINV_lawA_ok Entry.DD.srep_defA Entry.ID.srep_infA Entry.TD.trepA Entry.TD.tfpA gd gi gr _ _ _ _ _ LR0) as ZT.
    assert (ER : ZtInvU.ZT_ERRNO_RANGE d) by (unfold ZtInvU.ztinv in ZT; tauto).
    assert (SC : Entry.G.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold Entry.Inv.MemInvAo in MO; tauto).
    pose proof (SysCellsP.sys_cells_wf _ _ _ _ SC) as SW.
    pose proof HANDLE as ((REP & RD & WR) & IH).
    pose proof (BS.gzrepA_boundsA gd gi _ _ _ _ REP) as (_ & _ & RANGE).
    eapply Laws.implMDA_mono.
    - eapply (Model.lift resv g level strategy d slot s R).
      + intro WM; exact (proj1 (proj2 (WR WM))).
      + exact (proj1 RANGE).
      + exact GB.
      + exact DI.
      + exact ER.
      + exact SW.
      + exact HG.
      + exact (proj1 (Entry.BL.LR_BLKS_lawA_ok Entry.DD.srep_defA Entry.ID.srep_infA Entry.TD.trepA Entry.TD.tfpA gd gi gr _ _ _ _ _ LR0)).
      + exact BUD.
      + unfold arm_regsSAU. eapply callee; [exact PV|lia|lia|exact HANDLE|exact PIN|exact PRE].
    - intros [[r g'] dx] sx Rx msx (POST & RF & ZE & SO & TICK & MODE & LOW & GROW & RC & EN).
      destruct POST as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & Fx & fcx & mx & Lx & -> & PC & BLOCK & KEEP & HINV & IH').
      pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 & SELF & _).
      assert (RUN : GzBoundS.gz_runU (d_steps dx) g').
      { assert (DS:d_steps dx=d_steps d) by (rewrite ZE; reflexivity). rewrite DS. replace (d_steps d) with (d_steps d-1+1) by lia.
        eapply GzBoundS_proof.gz_runU_step; eauto; lia. }
      assert (BUD' : 0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ DI)); lia).
      assert (DP : 0<depth /\ depth<=ARM_STACK_A-SAU_DS_FRAME)
        by (split; [apply Z.ltb_lt|apply Z.leb_le]; vm_compute; reflexivity).
      assert (UA : exists junk, rw_cells psegsAUS mx AddrAUS.d_sc_io [CB 0 junk]).
      { exists []. assert (BD:0<=AddrAUS.d_sc_io<=2^64) by (split; apply Z.leb_le; vm_compute; reflexivity).
        split; [split; [repeat split|apply Mem.bytes_at_nil; exact BD]|].
        change (Mem.wr_at psegsAUS mx AddrAUS.d_sc_io 0). unfold Mem.wr_at; split; [lia|]. split; [lia|intros;lia]. }
      pose proof (DriverAstrGzipAU.restore F FB R Rx d dx s sx m mx c LA LBL Lx slot g g' pv depth fcx
        (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g) 9 0 sv OK SP BK FP LS DF DK strong DI SI
        ltac:(now rewrite <- EE) HG PW SELF IH RF ZE BUD' SO EN MODE RUN HINV KEEP
        (fun a H=>or_introl H) ltac:(lia) UA (proj1 DP) ltac:(lia)) as REST.
      specialize (REST ltac:(destruct PC as [BODY TAIL]; split; [|exact TAIL];
        destruct BODY as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & NRT & LAST);
        unfold GzCallAU.gz_dpostA; repeat first [assumption|split])).
      destruct REST as (FPX & MCX & DFX & DKX & PRES & DIN & DIX).
      assert (DH : d_h dx=d_h d) by (rewrite ZE;reflexivity).
      assert (STORE : sd_h dx (set_nthN slot (d_h dx) {|h_kind:=K_GZ;h_p:=Some (ZO_gz g');h_n:=h_n e|})=GzSlotUpdatesA.store dx slot g').
      { unfold GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h; now rewrite DH,EE. }
      unfold post. rewrite STORE. split; [exact (proj1 (proj1 PC))|]. exists fcx,mx,c. split.
      { exists ret,q0,q1,q2,b1,b2,b3,b4,b5,b6,b7,q3,q4,q5,q6,Fx.
        assert (RA:ret_pc ret=ret) by (apply bv_eq; vm_compute;reflexivity). now rewrite RA. }
      split; [exact (proj1 (proj2 PC))|]. split.
      { pose proof (BS.gzrepA_boundsA gd gi _ _ _ _ (proj1 HINV)) as (_ & _ & RG).
        unfold GzStateS.gz_ranges, GzStateS.gz_s32 in RG. destruct RC as [H|[H|H]]; rewrite H; tauto || lia. }
      split; [exact (conj FPX (conj MCX (conj DFX DKX)))|]. split; [exact DIN|]. split.
      { rewrite (GzSlotUpdatesA.get_stored _ _ _ DIX SI), DH, EE. reflexivity. }
      split; [exact PW|]. split; [exact PRES|].
      unfold GzSlotUpdatesA.store. eapply Restore.model_frame; [exact ZE|exact TICK| |lia]. pose proof (vw_cur _ (di_wf _ DI)); lia.
  Qed.
End Call.
