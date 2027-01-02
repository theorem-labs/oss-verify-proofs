(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Spec Asan.
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CharContinuation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharOuterPostA CharSeekJoinA CharClearedA CharCallStateA CharEffectsA CharSeekCallA CharNativeGuardA WriterBindingA WriterDirectA WriterHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzOpenSA GzCallInstSA GzCallA GzWriteSA GzRepsCA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA DriverCloseDepthA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require CharCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharNativeStartA CharNativeJoinA CharCalleeErrorA CharAfterErrorA
  CharNativeEntryA CharByteWriteA CharCalleePreA CharPrivateFrameA CharLiveReturnA GzipRuntimePinA GzWriteIdlePfA PublicWriteFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharFinishA CharBufferRouteA CharBufferAppendA CharBufferPostA
  CharNativeRepresentationA WriterBufferInputA WriterBufferModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharBufferBindA CharScratchSlotA CharScratchPreA
  CharScratchEffectsA CharScratchA CharNativeResultA WriterCommitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation pc n := (wz (addr! (AddrAS.f_gzputc+n))).
#[local] Abbreviation gd := GzRepsCA.gz_defrepCA.
#[local] Abbreviation gi := GzRepsCA.gz_infrepCA.
#[local] Abbreviation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
#[local] Abbreviation writer := (GzWriteSA.gz_whandleA gd gi).
#[local] Abbreviation aligned := CharNativeStartA.aligned.
#[local] Abbreviation base := CharNativeStartA.local_base.
#[local] Abbreviation localsp := CharNativeStartA.local_sp.
#[local] Abbreviation nest := CharCalleePreA.nested_fake.
#[local] Abbreviation clear g := (gz_error_m g 0 None None).
#[local] Abbreviation errx d bs p g := (GzOpenSA.gz_error_xA (bmapA (DState.d_blocks d) bs) p g).
Section GzipPutc.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation args f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA
      GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  #[local] Abbreviation result := (args (@GzWriteSA.gz_w_postA rc) DriverCloseDepthA.depth handle).
  #[local] Abbreviation post := (args (@GzOpenSA.cpostA rc)).
  #[local] Abbreviation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
  #[local] Abbreviation D := CharByteWriteA.depth.
  #[local] Abbreviation T := CharCallA.GZPUTC_TICKS_A.
  #[local] Abbreviation pre := (write_prekit44 AI resv).
  #[local] Abbreviation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
  #[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.

  #[local] Abbreviation blocks := GzCallA.gz_blocksA.

  Lemma run (write : GzipWrite.Spec.contract (GzipWrite.Asan.image resv)) : CharBufferBindA.slow resv.
  Proof.
    intros R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm t b q fs Q
      SP P C PRE FR START gr dc sc Rc fcc mc bc CALL PIN W SUM E KEEP F x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 [SK FULL].
    pose proof (CharNativeEntryA.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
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
    assert (Hc:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L Rc (ModelA.psa_m sc)
      (if fake=?0 then blocks LB bc FK else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 0) fake 64::blocks LB bc FK) mc).
    { unfold fs,nest,blocks in HE |- *. destruct (fake=?0);[exact HE|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_perm;[apply Permutation_sym,Permutation_middle|exact HE]. }
    pose proof (CharFinishA.above resv R fc m ra tp s0 s1 s2 s3 s4 s5 s6 s7 st d L LB bs FK lo B sp p g fake mm mc SP PRE FR KEEP) as HIGHc.
    destruct (CharScratchSlotA.holds L Rc _ (blocks LB bc FK) mc lo sp t fake Hc LOW ltac:(lia) ltac:(lia) S47 HIGHc) as [old SLOT].
    destruct (CharScratchSlotA.bounds L t fake lo sp LOW ltac:(lia) ltac:(lia) S47
      (CharScratchSlotA.locate L Rc _ (blocks LB bc FK) mc t fake Hc)) as (B0 & BHI & _). fold b in B0,BHI.
    assert (MGc:DrvAgree.magree psegsAS (CharLiveReturnA.preserved t fake FK) mm mc) by
      (intros a range [protected _];exact (KEEP a range protected)).
    pose proof (proj1 (proj1 (proj1 E))) as FPK.
    pose proof (CharScratchA.input resv T L R Rc m st d LB bs FK lo B sp tp fc p g fake mm mc _ bc ra s0 s1 s2 s3 s4 s5 s6 s7
      SP PRE FR FPK HE MGc) as (HBUF & BUF & AS). fold t b in HBUF,BUF,AS.
    assert (RF:rng Rc (b+32) 1) by (destruct AS as [zero|(_ & _ & _ & rd)];[lia|exact rd]).
    pose proof FR as [H0 _ _ _ _ _ _ _ _ _ _ _].
    pose proof (CharScratchSlotA.private L R _ (blocks LB bs FK) mm lo sp t fake H0 LOW ltac:(lia) ltac:(lia) S47) as PRIVATE.
    set (inner:=fun a=>GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g a \/ a=b+32).
    assert (narrow:forall a,inner a -> GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g a \/ ~GzCallInstSA.gzc_aclientA AI (blocks LB bs FK) sp a).
    { intros a [touch | ->];auto. }
    pose proof W as (_ & REP & _ & _ & IH).
    destruct (GzWriteIdlePfA.gzwi_cellsA gd gi mc _ p gr REP) as (_ & _ & (_ & _ & ADDRESS) & _).
    assert (P64:bv_unsigned (wz p)=p) by (apply Mem.wa_unsigned;unfold amem_rng,SHB,HIGHMEM_LO in ADDRESS;lia).
    assert (DEP:0<D) by (apply Z.ltb_lt;reflexivity).
    eapply WriterDirectA.gwdA_impl_evt with (P:=impl Rc (lift (CharContinuation.after_seek ab c (0,gr)) dc) sc Q);[|auto].
    eapply CharNativeResultA.slow_write with (old:=old);[exact B0|lia|exact MI|exact SLOT|exact RF|exact IMG|].
    intros mw CELL MU WM MIM. apply evtF_done.
    destruct (CharScratchPreA.store resv D GzWriteSA.GZWRITE_TICKS_A L Rc mc mw sc dc LB bc FK (pc 0x2ec) tp fcc lo B sp t fake p gr
      CALL PIN W DEP ltac:(lia) ltac:(lia) S47 SB ltac:(Z.div_mod_to_equations;lia) MIM WM MU) as (CW & PW & WW).
    assert (MU1:munch [(b+32,b+32+1)] mc mw) by (replace (b+32+1) with (b+33) by lia;exact MU).
    pose proof (CharScratchEffectsA.stored resv D GzWriteSA.GZWRITE_TICKS_A (wz q) tp L R Rc LB bs bc fs p g gr d dc lo B mm mc mw sc
      (pc 0x2ec) fcc (b+32) E CW WM MU1) as EW.
    assert (MGW:DrvAgree.magree psegsAS (CharLiveReturnA.preserved t fake FK) mm mw).
    { eapply DrvAgree.magree_trans;[exact MGc|]. apply (CharScratchEffectsA.retained mc mw (b+32) (CharPrivateFrameA.protected fs q) MU1 WM). }
    pose proof (proj1 (proj1 CW)) as HW.
    destruct (CharScratchA.input resv T L R Rc m st d LB bs FK lo B sp tp fc p g fake mm mw _ bc ra s0 s1 s2 s3 s4 s5 s6 s7
      SP PRE FR FPK HW MGW) as (_ & _ & ASW).
    destruct (CharScratchA.survives L Rc _ mw dc LB bc FK tp t fake p gr (proj1 QPOS) (proj1 (proj2 QPOS)) ltac:(change (0<=q<2^47);lia)
      B0 ltac:(fold b;lia) TP HW WW) as [KEPT OFF].
    eapply (CharByteWriteA.fallback resv (GzipWrite.Asan.lower resv write)) with (L:=L) (LB:=LB) (bs:=bc) (FK:=fs) (lo:=lo) (B:=B);
      [exact P64|apply Mem.wa_unsigned;lia|exact HBUF|lia|exact WW|exact SUM|apply CharScratchA.byte_input;exact CELL|
       exact KEPT|exact ASW|exact OFF| |exact PW|exact CW|].
    - intros _. pose proof (proj1 (proj1 (proj1 (proj2 (proj2 (proj2 WW)))))) as WK.
      destruct WK as (_ & _ & bound & _). unfold ABase.AREQMAX;lia.
    - intros r gf df sf Rf msf (u0 & u1 & u2 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u3 & u4 & u5 & u6 &
        Ff & fcf & mf & bf & -> & CP & BK & LK & WF) RR sched cfg ticks self oldhist fresh.
      pose proof (CharEffectsA.compose_at inner resv D T (wz q) tp L R Rc Rf LB bs bc bf fs p g gr gf lo B mm mw mf st sc sf d dc df
        (pc 0x16c) fc fcc fcf START DEP (fun a h=>or_introl h) EW CP BK LK (proj1 ticks) self oldhist fresh) as FINAL.
      pose proof WW as (_ & REPW & _ & _ & IHW).
      assert (KWRITE:DrvAgree.magree psegsAS (CharPrivateFrameA.protected fs q) mw mf).
      { pose proof (CharPrivateFrameA.preserved resv D GzWriteSA.GZWRITE_TICKS_A D L Rc Rf mw sc dc LB bc fs (pc 0x2ec) (wz q) tp fcc lo B
          _ sf df mf bf fcf CW CP) as NEXT. rewrite Q64 in NEXT. apply NEXT;[|exact DEP].
        intros x touch. destruct (WriterHandleA.hnd_fp_blkA gd gi _ p gr bc mw x REPW IHW touch) as (k & member & range).
        exists k;split;[apply in_or_app;auto|exact range]. }
      assert (MGF:DrvAgree.magree psegsAS (CharLiveReturnA.preserved t fake FK) mm mf) by
        (eapply DrvAgree.magree_trans;[exact MGW|intros a range [protected _];exact (KWRITE a range protected)]).
      assert (HIGHf:stk psegsAS mf q sp).
      { eapply CharOuterPostA.stack_agrees;[eapply WriterCommitA.stack_up;[exact HIGHc|exact WM|]|].
        - assert (AddrAS.img_hi<0x200000000000) by (vm_compute;reflexivity);lia.
        - intros a range inside. apply KWRITE;[exact range|left;left;lia]. }
      assert (IMGf:rng Rf AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo)).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk;[exact (proj1 (proj1 CP))|exact IMG|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img.
        change (AddrAS.img_lo+(AddrAS.img_hi-AddrAS.img_lo)<=AddrAS.img_hi);lia. }
      rewrite (ret_pc_even (addr! (AddrAS.f_gzputc+0x2ec))) by (vm_compute;repeat split;congruence).
      eapply CharNativeResultA.after_write;[exact C|exact RR|exact IMGf|].
      exact (CharFinishA.finish_at resv inner R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g fake mm
        Rf sf df bf fcf mf gf _ (pc 0x2ec) (wz q) (wz t) (wz c) (wz p) (wz SHB) u0 u1 u2 (wz (c mod 256)) u12 u13 u14 u15 u16 u17
        u3 u4 u5 u6 Ff true SP PRE FR narrow FINAL WF HIGHf MGF).
  Qed.
  Theorem native (write : GzipWrite.Spec.contract (GzipWrite.Asan.image resv)) (zero:WriterBindingA.zero resv) : CharCallA.spec resv.
  Proof.
    apply CharNativeJoinA.native, CharClearedA.writable, (CharSeekJoinA.route resv zero),
      CharFinishA.failures, CharBufferBindA.buffer, (run write).
  Qed.
End GzipPutc.
