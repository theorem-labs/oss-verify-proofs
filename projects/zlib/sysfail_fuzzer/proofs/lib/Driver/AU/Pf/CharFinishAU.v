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

  Lemma above R fc m ra tp s0 s1 s2 s3 s4 s5 s6 s7 st d L LB bs FK lo B sp p g fake mm m' :
    let t:=aligned sp in let q:=localsp t fake in
    0<=sp<2^64 -> pre DriverCloseDepthA.depth T L R m st d LB bs FK ra (wz sp) tp fc lo B ->
    CharNativeStartAU.frame R m ra s0 s1 s2 s3 s4 s5 s6 s7 L st d LB bs FK lo sp p g fake mm ->
    DrvAgree.magree psegsAUS (CharPrivateFrameAU.protected (nest fake FK) q) mm m' -> stk psegsAUS m' q sp.
  Proof.
    intros t q SP PRE FR KEEP. pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
    cbv zeta in EF. rewrite (Mem.wa_unsigned sp SP) in EF. destruct EF as (_ & _ & _ & ST & _ & LOW & ROOM & HIGH & _).
    assert (RANGE:lo<=q<=sp).
    { unfold q,localsp,base,t,aligned. change (2^64-32) with 18446744073709551584.
      rewrite ShadowKitA.land_m32 by lia. destruct (fake=?0);Z.div_mod_to_equations;lia. }
    pose proof FR as [_ _ _ WM _ _ _ _ _ _ _ _].
    pose proof (@RunDraw.atop_range rc). eapply (CharOuterPostAU.stack_agrees q sp mm m').
    - apply (proj2 (stk_split psegsAUS mm lo q sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA m mm lo sp ST ltac:(lia) WM) RANGE)).
    - intros a bound inside. apply KEEP;[exact bound|left;left;lia].
  Qed.

  Lemma finish_at (inner:Z->Prop) R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g fake mm
    R' st' d' bs' fc' m' g' amount r0 r2 r9 r19 r20 r23 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' (from_write:bool) :
    let t:=aligned sp in let b:=base t fake in let q:=localsp t fake in
    let Q:=result ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
    0<=sp<2^64 -> pre DriverCloseDepthA.depth T L R m st d LB bs FK ra (wz sp) tp fc lo B ->
    CharNativeStartAU.frame R m ra s0 s1 s2 s3 s4 s5 s6 s7 L st d LB bs FK lo sp p g fake mm ->
    (forall a,inner a -> GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g a \/
      ~GzCallInstSAU.gzc_aclientA AI (GzCallAU.gz_blocksA LB bs FK) sp a) ->
    CharEffectsAU.effects_at inner D (wz q) tp L R LB bs (nest fake FK) g d lo mm st' d' m' bs' fc' B R' g' ->
    writer m' d' bs' p g' -> stk psegsAUS m' q sp -> DrvAgree.magree psegsAUS (CharLiveReturnAU.preserved t fake FK) mm m' ->
    evtF psegsAUS R' (Q ((amount,g'),d') st' R')
      (MS (mkR r0 r2 gp tp t0 t1 t2 (wz sp) r9 (wz amount) a1 a2 a3 a4 a5 a6 a7
        (wz fake) r19 r20 (wz b) (wz (shadow_of b)) r23 s8 s9 s10 s11 t3 t4 t5 t6)
        F' (if from_write then pc 0x340 else pc 0x2d0) fc' None m' (seg_rom psegsAUS)).
  Proof.
    intros t b q Q SP PRE FR NARROW E W HIGH MG. pose proof E as (POST & BK & LK & _).
    pose proof POST as [(_ & MI & _ & _ & HP & _) _].
    assert (ANY:handle m' d' bs' p g').
    { destruct W as (mode & rep & have & inv & ih). split;[split;[exact rep|split]|exact ih].
      - intros read. rewrite mode in read;discriminate.
      - intros _. exact (conj have inv). }
    eapply (CharLiveReturnAU.restore resv T L R R' m st d LB bs FK lo B sp tp fc p g fake mm m' st' d' bs' g'
      ra s0 s1 s2 s3 s4 s5 s6 s7);[exact SP|exact PRE|exact FR|exact (proj1 (proj1 POST))|exact HP|exact MI|exact ANY|exact MG|].
    intros mf v VALID WM MU MARK FINAL H. apply evtF_done.
    exists t0,t1,t2,v,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,F',fc',mf,bs'. split;[reflexivity|].
    split;[|split;[|exact (conj LK H)]].
    2:{ intros x e seen. destruct (BK x e seen) as [e0|gone];[now left|right].
        intros k present key a range. destruct (NARROW a (gone k present key a range)) as [touch|no];[exact touch|exfalso;apply no].
        eapply (GzCallInstSAU.gzc_aclient_heapA AI _ sp a k);[unfold GzCallAU.gz_blocksA;apply in_or_app;left;apply in_map;apply in_or_app;now right|exact range]. }
    eapply (CharOuterPostAU.pop inner resv D T L R R' m mm m' mf st st' d d' LB bs bs' FK lo B sp p g g' fake fc fc' ra tp s0 s1 s2 s3 s4 s5 s6 s7);
      eassumption.
  Qed.

  Lemma finish R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g fake mm
    R' st' d' bs' fc' m' g' amount r0 r2 r9 r19 r20 r23 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' (from_write:bool) :
    let t:=aligned sp in let b:=base t fake in let q:=localsp t fake in
    let Q:=result ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
    0<=sp<2^64 -> pre DriverCloseDepthA.depth T L R m st d LB bs FK ra (wz sp) tp fc lo B ->
    CharNativeStartAU.frame R m ra s0 s1 s2 s3 s4 s5 s6 s7 L st d LB bs FK lo sp p g fake mm ->
    CharEffectsAU.effects D (wz q) tp L R LB bs (nest fake FK) p g d lo mm st' d' m' bs' fc' B R' g' ->
    writer m' d' bs' p g' -> stk psegsAUS m' q sp -> DrvAgree.magree psegsAUS (CharLiveReturnAU.preserved t fake FK) mm m' ->
    evtF psegsAUS R' (Q ((amount,g'),d') st' R')
      (MS (mkR r0 r2 gp tp t0 t1 t2 (wz sp) r9 (wz amount) a1 a2 a3 a4 a5 a6 a7
        (wz fake) r19 r20 (wz b) (wz (shadow_of b)) r23 s8 s9 s10 s11 t3 t4 t5 t6)
        F' (if from_write then pc 0x340 else pc 0x2d0) fc' None m' (seg_rom psegsAUS)).
  Proof.
    intros t b q Q SP PRE FR E W HIGH MG. eapply finish_at with (inner:=GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g);[exact SP|exact PRE|exact FR|intros a h;now left|exact E|exact W|exact HIGH|exact MG].
  Qed.

  Lemma failures (buffer:CharSeekJoinAU.buffered resv) : CharSeekJoinAU.joined resv.
  Proof.
    intros R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm t b q fs Q
      SP P C PRE FR INIT gr d' st' R' fc' m' bs' CALL PIN W SUM E KEEP F' x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
    split.
    - exact (buffer R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm
        SP P C PRE FR INIT gr d' st' R' fc' m' bs' CALL PIN W SUM E KEEP F' x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6).
    - eapply (finish R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g fake mm
        R' st' d' bs' fc' m' gr (-1) x1 (wz q) (wz t) (wz c) (wz p) (wz SHB) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' false);
        try eassumption.
      + exact (above R fc m ra tp s0 s1 s2 s3 s4 s5 s6 s7 st d L LB bs FK lo B sp p g fake mm m' SP PRE FR KEEP).
      + intros a range [protected _]. exact (KEEP a range protected).
  Qed.
End GzipPutc.
