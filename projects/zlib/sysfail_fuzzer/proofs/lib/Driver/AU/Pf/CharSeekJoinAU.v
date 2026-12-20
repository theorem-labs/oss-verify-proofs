(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CharContinuation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharClearedAU CharCallStateAU CharEffectsAU CharSeekCallAU CharNativeGuardAU WriterBindingAU WriterDirectAU WriterHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzOpenSAU GzCallInstSAU GzCallAU GzWriteSAU GzRepsCAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU DriverCloseDepthA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require CharCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeStartAU CharNativeJoinAU CharCalleeErrorAU CharAfterErrorAU
  CharNativeEntryAU CharByteWriteAU CharCalleePreAU CharPrivateFrameAU CharLiveReturnAU GzipRuntimePinAU GzWriteIdlePfAU PublicWriteFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation pc n := (wz (addr! (AddrAUS.f_gzputc+n))).
#[local] Abbreviation gd := GzRepsCAU.gz_defrepCA.
#[local] Abbreviation gi := GzRepsCAU.gz_infrepCA.
#[local] Abbreviation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
#[local] Abbreviation writer := (GzWriteSAU.gz_whandleAU gd gi).
#[local] Abbreviation aligned := CharNativeStartAU.aligned.
#[local] Abbreviation base := CharNativeStartAU.local_base.
#[local] Abbreviation localsp := CharNativeStartAU.local_sp.
#[local] Abbreviation nest := CharCalleePreAU.nested_fake.
#[local] Abbreviation clear g := (gz_error_m g 0 None None).
#[local] Abbreviation errx d bs p g := (GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) bs) p g).
Section GzipPutc.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation args f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
      GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
      GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation result := (args (@GzWriteSAU.gz_w_postAU rc) DriverCloseDepthA.depth handle).
  #[local] Abbreviation post := (args (@GzOpenSAU.cpostA rc)).
  #[local] Abbreviation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
  #[local] Abbreviation D := CharByteWriteAU.depth.
  #[local] Abbreviation T := CharCallAU.GZPUTC_TICKS_A.
  #[local] Abbreviation pre := (write_prekit44 AI resv).
  #[local] Abbreviation pin := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
  #[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.

  Definition joined_at (entry:word) (guard:gzst->Prop) (combine:Prop->Prop->Prop) := forall R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      st d L LB bs FK lo B sp p g c ab fake mm,
    let t:=aligned sp in let b:=base t fake in let q:=localsp t fake in let fs:=nest fake FK in
    let Q:=result ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
    0<=sp<2^64 -> 0<p -> -2^31<=c<2^31 ->
    pre DriverCloseDepthA.depth T L R m st d LB bs FK ra (wz sp) tp fc lo B ->
    CharNativeStartAU.frame R m ra s0 s1 s2 s3 s4 s5 s6 s7 L st d LB bs FK lo sp p g fake mm ->
    pre D T L R mm st d LB bs fs (pc 0x174) (wz q) tp fc lo B ->
    forall g' d' st' R' fc' m' bs',
    pre D GzWriteSAU.GZWRITE_TICKS_AU L R' m' st' d' LB bs' fs (pc 0x32c) (wz q) tp fc' lo B ->
    pin m' tp -> writer m' d' bs' p g' -> gz_pos g'+gz_skip g'+gz_have g'+1<=GzBoundS.GZ_OFF_MAX ->
    CharEffectsAU.effects D (wz q) tp L R LB bs fs p g d lo mm st' d' m' bs' fc' B R' g' ->
    DrvAgree.magree psegsAUS (CharPrivateFrameAU.protected fs q) mm m' ->
    forall F' x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : _,
    combine (guard g' -> impl R' (lift (CharContinuation.after_seek ab c (0,g')) d') st' Q
      (MS (mkR x1 (wz q) gp tp t0 t1 t2 (wz sp) (wz t) a0 a1 a2 a3 a4 a5 a6 a7
        (wz fake) (wz c) (wz p) (wz b) (wz (shadow_of b)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
        F' entry fc' None m' (seg_rom psegsAUS)))
    (evtF psegsAUS R' (Q ((-1,g'),d') st' R')
      (MS (mkR x1 (wz q) gp tp t0 t1 t2 (wz sp) (wz t) (wz (-1)) a1 a2 a3 a4 a5 a6 a7
        (wz fake) (wz c) (wz p) (wz b) (wz (shadow_of b)) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
        F' (pc 0x2d0) fc' None m' (seg_rom psegsAUS))).
  Definition joined_with := joined_at (pc 0x1a4) (fun g=>gz_skip g=0).
  Definition joined := joined_with and.
  Definition buffered := joined_with (fun accepted _ => accepted).

  Lemma route (zero:WriterBindingAU.zero resv) (resume:joined) : CharClearedAU.branches resv.
  Proof.
    intros R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm t b q fs Q
      SP P C MODE SUM SZ PRE FR START d1 st1 R1 F1 fc1 m1 bs1 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 term
      AT1 PIN1 W1 CP1 BK1 LK1 LOOK S1 C1 N1 KEEP1.
    set (gc:=clear g) in *.
    pose proof FR as [_ [_ IH] _ _ _ _ _ _ _ _ _ _].
    pose proof (CharEffectsAU.cleared D (wz q) tp L R LB bs fs p g d lo mm st1 d1 m1 bs1 fc1 B R1 IH CP1 BK1 LK1 N1) as E1.
    pose proof (resume R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm
      SP P C PRE FR START) as JOIN. fold t b q fs Q in JOIN.
    assert (SUM1:gz_pos gc+gz_skip gc+gz_have gc+1<=GzBoundS.GZ_OFF_MAX) by exact SUM.
    pose proof W1 as (_ & REP & _ & _ & HEAP1).
    destruct (GzWriteIdlePfAU.gzwi_cellsA gd gi m1 _ p gc REP) as (_ & _ & (_ & _ & ADDRESS) & RANGES & _).
    pose proof (proj1 RANGES) as HAVE. assert (POS:gz_posbound gc) by (unfold gz_ranges in RANGES;tauto).
    assert (P64:bv_unsigned (wz p)=p) by (apply Mem.wa_unsigned;unfold amem_rng,SHB,HIGHMEM_LO in ADDRESS;lia).
    assert (JOIN1: pre D GzWriteSAU.GZWRITE_TICKS_AU L R1 m1 st1 d1 LB bs1 fs (pc 0x32c) (wz q) tp fc1 lo B).
    { eapply CharCallStateAU.narrow;[exact AT1|split;[apply Z.ltb_lt|apply Z.leb_le];reflexivity|apply Z.leb_le;reflexivity|reflexivity]. }
    split.
    - intro idle. apply CharByteWriteAU.no_seek;[exact idle|].
      apply (proj1 (JOIN gc d1 st1 R1 fc1 m1 bs1 JOIN1 PIN1 W1 SUM1 E1 KEEP1 F1 (pc 0x174) t0 t1 t2
        (wz (gz_skip gc)) (wz 0) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) idle).
    - intro nz. unfold term.
      eapply (CharSeekCallAU.pending resv zero);[exact P64|unfold gz_posbound in POS;lia|exact W1|lia|exact SZ|exact PIN1| |].
      + eapply CharCallStateAU.narrow;[exact AT1|split;[apply Z.ltb_lt|apply Z.leb_le];reflexivity|apply Z.leb_le;reflexivity|reflexivity].
      + intros r gr d2 st2 R2 ms2 (u0 & u1 & u2 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u3 & u4 & u5 & u6 &
          F2 & fc2 & m2 & bs2 & -> & CP2 & BK2 & LK2 & W2) RR SK BND S2 C2 N2 SELF OLD FRESH.
        pose proof AT1 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & IMG & _) & _)
          (_ & ALIGN & _ & _ & _ & _ & _ & _ & BUD & _)].
        assert (DEP:0<CharSeekCallAU.depth<=D) by (split;[apply Z.ltb_lt|apply Z.leb_le];reflexivity).
        assert (AL:(bv_unsigned (wz q)-CharSeekCallAU.depth) mod 8=0).
        { let v:=eval vm_compute in CharSeekCallAU.depth in change CharSeekCallAU.depth with v. Z.div_mod_to_equations;lia. }
        destruct (CharCallStateAU.next resv D T CharSeekCallAU.depth GzWriteSAU.GZWRITE_TICKS_AU L R1 R2 m1 st1 d1 LB bs1 fs
          (pc 0x174) (pc 0x32c) (wz q) tp fc1 lo B p gc st2 d2 m2 bs2 fc2 AT1 PIN1 W1 DEP AL eq_refl CP2 S2 C2 (proj1 N2)
          ltac:(change T with 41 in BUD;change GzWriteSAU.GZWRITE_TICKS_AU with 24;lia)) as (JOIN2 & PIN2 & FULL2).
        pose proof (CharEffectsAU.compose resv D T (wz q) tp L R R1 R2 LB bs bs1 bs2 fs p g gc gr lo B mm m1 m2 st st1 st2 d d1 d2
          (pc 0x174) fc fc1 fc2 START ltac:(apply Z.ltb_lt;reflexivity) E1 FULL2 BK2 LK2 (proj1 N2) SELF OLD FRESH) as E2.
        assert (SUM2:gz_pos gr+gz_skip gr+gz_have gr+1<=GzBoundS.GZ_OFF_MAX).
        { specialize (BND POS HAVE). change (gz_pos gr+gz_skip gr+gz_have gr<=gz_pos gc+gz_skip gc+gz_have gc) in BND;lia. }
        assert (KEEP2:DrvAgree.magree psegsAUS (CharPrivateFrameAU.protected fs q) mm m2).
        { eapply DrvAgree.magree_trans;[exact KEEP1|].
          pose proof (CharPrivateFrameAU.preserved resv D T D L R1 R2 m1 st1 d1 LB bs1 fs (pc 0x174) (wz q) tp fc1 lo B
            _ st2 d2 m2 bs2 fc2 AT1 FULL2) as NEXT.
          assert (PTR:bv_unsigned (wz q)=q).
          { unfold q,localsp,base. pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
            cbv zeta in EF. rewrite (Mem.wa_unsigned sp SP) in EF. destruct EF as (_ & _ & _ & _ & _ & LOW & ROOM & UP & _).
            pose proof (@RunDraw.atop_range rc). unfold t,aligned. change (2^64-32) with 18446744073709551584.
            rewrite ShadowKitA.land_m32 by lia. destruct (fake=?0);apply Mem.wa_unsigned;Z.div_mod_to_equations;lia. }
          rewrite PTR in NEXT. intros a range protected. eapply NEXT;[|apply Z.ltb_lt;reflexivity|exact range|exact protected].
          intros x touch. destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p gc bs1 m1 x REP HEAP1 touch) as (k & I & BOUND).
          exists k;split;[apply in_or_app;auto|exact BOUND]. }
        pose proof (JOIN gr d2 st2 R2 fc2 m2 bs2 JOIN2 PIN2 W2 SUM2 E2 KEEP2 F2 (pc 0x198) u0 u1 u2
          (wz (-1)) (wz r) u12 u13 u14 u15 u16 u17 u3 u4 u5 u6) as [OK BAD].
        rewrite (ret_pc_even (addr! (AddrAUS.f_gzputc+0x198))) by (vm_compute;repeat split;congruence).
        eapply WriterDirectAU.gwdA_impl_evt with (P:=impl R2 (lift (CharContinuation.after_seek ab c (r,gr)) d2) st2 Q);[|auto].
        eapply CharNativeGuardAU.zero_result;[exact RR| | |].
        * pose proof JOIN2 as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & image & _) & _) _]. exact image.
        * intros ->. apply evtF_done. apply OK. apply SK;lia.
        * intros ->. apply evtF_done. apply CharByteWriteAU.failed;exact BAD.
  Qed.
End GzipPutc.
