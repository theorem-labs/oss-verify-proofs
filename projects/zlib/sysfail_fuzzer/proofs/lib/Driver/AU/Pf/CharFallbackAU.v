(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Spec Combined.
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CharContinuation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharOuterPostAU CharSeekJoinAU CharClearedAU CharCallStateAU CharEffectsAU CharSeekCallAU CharNativeGuardAU WriterBindingAU WriterDirectAU WriterHandleAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharFinishAU CharBufferRouteAU CharBufferAppendAU CharBufferPostAU
  CharNativeRepresentationAU WriterBufferInputAU WriterBufferModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharBufferBindAU CharScratchSlotAU CharScratchPreAU
  CharScratchEffectsAU CharScratchAU CharNativeResultAU WriterCommitAU.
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

  #[local] Abbreviation blocks := GzCallAU.gz_blocksA.

  Lemma run (write : GzipWrite.Spec.contract (GzipWrite.Combined.image resv)) : CharBufferBindAU.slow resv.
  Proof.
    intros R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm t b q fs Q
      SP P C PRE FR START gr dc sc Rc fcc mc bc CALL PIN W SUM E KEEP F x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 [SK FULL].
    pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
    cbv zeta in EF. pose proof (Mem.wa_unsigned sp SP) as S64. rewrite S64 in EF.
    destruct EF as (_ & _ & _ & _ & TP & LOW & ROOM & S47 & _).
    pose proof (@RunDraw.atop_range rc) as ATR.
    assert (AT:sp-127<=t<=sp-96 /\ t mod 32=0).
    { unfold t,aligned. change (2^64-32) with 18446744073709551584. rewrite ShadowKitA.land_m32 by lia. Z.div_mod_to_equations;lia. }
    assert (QPOS:ATOP+4096<=q /\ (q<=b \/ fake<>0) /\ 0<=q<2^47 /\ q<=sp).
    { unfold q,b,localsp,base. destruct (Z.eqb_spec fake 0);intuition lia. }
    assert (Q64:bv_unsigned (wz q)=q) by (apply Mem.wa_unsigned;lia).
    pose proof PRE as [(_ & _ & _ & _ & SB & _) _]. change (bv_unsigned (wz sp)<=B) in SB. rewrite S64 in SB.
    pose proof CALL as [(HE & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & (_ & _ & IMG & _) & _) _].
    assert (Hc:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L Rc (ModelA.psa_m sc)
      (if fake=?0 then blocks LB bc FK else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake 0) fake 64::blocks LB bc FK) mc).
    { unfold fs,nest,blocks in HE |- *. destruct (fake=?0);[exact HE|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm;[apply Permutation_sym,Permutation_middle|exact HE]. }
    pose proof (CharFinishAU.above resv R fc m ra tp s0 s1 s2 s3 s4 s5 s6 s7 st d L LB bs FK lo B sp p g fake mm mc SP PRE FR KEEP) as HIGHc.
    destruct (CharScratchSlotAU.holds L Rc _ (blocks LB bc FK) mc lo sp t fake Hc LOW ltac:(lia) ltac:(lia) S47 HIGHc) as [old SLOT].
    destruct (CharScratchSlotAU.bounds L t fake lo sp LOW ltac:(lia) ltac:(lia) S47
      (CharScratchSlotAU.locate L Rc _ (blocks LB bc FK) mc t fake Hc)) as (B0 & BHI & _). fold b in B0,BHI.
    assert (MGc:DrvAgree.magree psegsAUS (CharLiveReturnAU.preserved t fake FK) mm mc) by
      (intros a range [protected _];exact (KEEP a range protected)).
    pose proof (proj1 (proj1 (proj1 E))) as FPK.
    pose proof (CharScratchAU.input resv T L R Rc m st d LB bs FK lo B sp tp fc p g fake mm mc _ bc ra s0 s1 s2 s3 s4 s5 s6 s7
      SP PRE FR FPK HE MGc) as (HBUF & BUF & AS). fold t b in HBUF,BUF,AS.
    assert (RF:rng Rc (b+32) 1) by (destruct AS as [zero|(_ & _ & _ & rd)];[lia|exact rd]).
    pose proof FR as [H0 _ _ _ _ _ _ _ _ _ _ _].
    pose proof (CharScratchSlotAU.private L R _ (blocks LB bs FK) mm lo sp t fake H0 LOW ltac:(lia) ltac:(lia) S47) as PRIVATE.
    set (inner:=fun a=>GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g a \/ a=b+32).
    assert (narrow:forall a,inner a -> GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g a \/ ~GzCallInstSAU.gzc_aclientA AI (blocks LB bs FK) sp a).
    { intros a [touch | ->];auto. }
    pose proof W as (_ & REP & _ & _ & IH).
    destruct (GzWriteIdlePfAU.gzwi_cellsA gd gi mc _ p gr REP) as (_ & _ & (_ & _ & ADDRESS) & _).
    assert (P64:bv_unsigned (wz p)=p) by (apply Mem.wa_unsigned;unfold amem_rng,SHB,HIGHMEM_LO in ADDRESS;lia).
    assert (DEP:0<D) by (apply Z.ltb_lt;reflexivity).
    eapply WriterDirectAU.gwdA_impl_evt with (P:=impl Rc (lift (CharContinuation.after_seek ab c (0,gr)) dc) sc Q);[|auto].
    eapply CharNativeResultAU.slow_write with (old:=old);[exact B0|lia|exact MI|exact SLOT|exact RF|exact IMG|].
    intros mw CELL MU WM MIM. apply evtF_done.
    destruct (CharScratchPreAU.store resv D GzWriteSAU.GZWRITE_TICKS_AU L Rc mc mw sc dc LB bc FK (pc 0x32c) tp fcc lo B sp t fake p gr
      CALL PIN W DEP ltac:(lia) ltac:(lia) S47 SB ltac:(Z.div_mod_to_equations;lia) MIM WM MU) as (CW & PW & WW).
    assert (MU1:munch [(b+32,b+32+1)] mc mw) by (replace (b+32+1) with (b+33) by lia;exact MU).
    pose proof (CharScratchEffectsAU.stored resv D GzWriteSAU.GZWRITE_TICKS_AU (wz q) tp L R Rc LB bs bc fs p g gr d dc lo B mm mc mw sc
      (pc 0x32c) fcc (b+32) E CW WM MU1) as EW.
    assert (MGW:DrvAgree.magree psegsAUS (CharLiveReturnAU.preserved t fake FK) mm mw).
    { eapply DrvAgree.magree_trans;[exact MGc|]. apply (CharScratchEffectsAU.retained mc mw (b+32) (CharPrivateFrameAU.protected fs q) MU1 WM). }
    pose proof (proj1 (proj1 CW)) as HW.
    destruct (CharScratchAU.input resv T L R Rc m st d LB bs FK lo B sp tp fc p g fake mm mw _ bc ra s0 s1 s2 s3 s4 s5 s6 s7
      SP PRE FR FPK HW MGW) as (_ & _ & ASW).
    destruct (CharScratchAU.survives L Rc _ mw dc LB bc FK tp t fake p gr (proj1 QPOS) (proj1 (proj2 QPOS)) ltac:(change (0<=q<2^47);lia)
      B0 ltac:(fold b;lia) TP HW WW) as [KEPT OFF].
    eapply (CharByteWriteAU.fallback resv (GzipWrite.Combined.lower resv write)) with (L:=L) (LB:=LB) (bs:=bc) (FK:=fs) (lo:=lo) (B:=B);
      [exact P64|apply Mem.wa_unsigned;lia|exact HBUF|lia|exact WW|exact SUM|apply CharScratchAU.byte_input;exact CELL|
       exact KEPT|exact ASW|exact OFF| |exact PW|exact CW|].
    - intros _. pose proof (proj1 (proj1 (proj1 (proj2 (proj2 (proj2 WW)))))) as WK.
      destruct WK as (_ & _ & bound & _).
      match goal with |- Z.le ?a ?c => let v:=eval vm_compute in c in change (Z.le a v) end;lia.
    - intros r gf df sf Rf msf (u0 & u1 & u2 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u3 & u4 & u5 & u6 &
        Ff & fcf & mf & bf & -> & CP & BK & LK & WF) RR sched cfg ticks self oldhist fresh.
      pose proof (CharEffectsAU.compose_at inner resv D T (wz q) tp L R Rc Rf LB bs bc bf fs p g gr gf lo B mm mw mf st sc sf d dc df
        (pc 0x174) fc fcc fcf START DEP (fun a h=>or_introl h) EW CP BK LK (proj1 ticks) self oldhist fresh) as FINAL.
      pose proof WW as (_ & REPW & _ & _ & IHW).
      assert (KWRITE:DrvAgree.magree psegsAUS (CharPrivateFrameAU.protected fs q) mw mf).
      { pose proof (CharPrivateFrameAU.preserved resv D GzWriteSAU.GZWRITE_TICKS_AU D L Rc Rf mw sc dc LB bc fs (pc 0x32c) (wz q) tp fcc lo B
          _ sf df mf bf fcf CW CP) as NEXT. rewrite Q64 in NEXT. apply NEXT;[|exact DEP].
        intros x touch. destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p gr bc mw x REPW IHW touch) as (k & member & range).
        exists k;split;[apply in_or_app;auto|exact range]. }
      assert (MGF:DrvAgree.magree psegsAUS (CharLiveReturnAU.preserved t fake FK) mm mf) by
        (eapply DrvAgree.magree_trans;[exact MGW|intros a range [protected _];exact (KWRITE a range protected)]).
      assert (HIGHf:stk psegsAUS mf q sp).
      { eapply CharOuterPostAU.stack_agrees;[eapply WriterCommitAU.stack_up;[exact HIGHc|exact WM|]|].
        - assert (AddrAUS.img_hi<0x200000000000) by (vm_compute;reflexivity);lia.
        - intros a range inside. apply KWRITE;[exact range|left;left;lia]. }
      assert (IMGf:rng Rf AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk;[exact (proj1 (proj1 CP))|exact IMG|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img.
        change (AddrAUS.img_lo+(AddrAUS.img_hi-AddrAUS.img_lo)<=AddrAUS.img_hi);lia. }
      rewrite (ret_pc_even (addr! (AddrAUS.f_gzputc+0x32c))) by (vm_compute;repeat split;congruence).
      eapply CharNativeResultAU.after_write;[exact C|exact RR|exact IMGf|].
      exact (CharFinishAU.finish_at resv inner R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g fake mm
        Rf sf df bf fcf mf gf _ (pc 0x32c) (wz q) (wz t) (wz c) (wz p) (wz SHB) u0 u1 u2 (wz (c mod 256)) u12 u13 u14 u15 u16 u17
        u3 u4 u5 u6 Ff true SP PRE FR narrow FINAL WF HIGHf MGF).
  Qed.
  Theorem native (write : GzipWrite.Spec.contract (GzipWrite.Combined.image resv)) (zero:WriterBindingAU.zero resv) : CharCallAU.spec resv.
  Proof.
    apply CharNativeJoinAU.native, CharClearedAU.writable, (CharSeekJoinAU.route resv zero),
      CharFinishAU.failures, CharBufferBindAU.buffer, (run write).
  Qed.
End GzipPutc.
