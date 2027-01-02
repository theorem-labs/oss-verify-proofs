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

  Lemma above R fc m ra tp s0 s1 s2 s3 s4 s5 s6 s7 st d L LB bs FK lo B sp p g fake mm m' :
    let t:=aligned sp in let q:=localsp t fake in
    0<=sp<2^64 -> pre DriverCloseDepthA.depth T L R m st d LB bs FK ra (wz sp) tp fc lo B ->
    CharNativeStartA.frame R m ra s0 s1 s2 s3 s4 s5 s6 s7 L st d LB bs FK lo sp p g fake mm ->
    DrvAgree.magree psegsAS (CharPrivateFrameA.protected (nest fake FK) q) mm m' -> stk psegsAS m' q sp.
  Proof.
    intros t q SP PRE FR KEEP. pose proof (CharNativeEntryA.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
    cbv zeta in EF. rewrite (Mem.wa_unsigned sp SP) in EF. destruct EF as (_ & _ & _ & ST & _ & LOW & ROOM & HIGH & _).
    assert (RANGE:lo<=q<=sp).
    { unfold q,localsp,base,t,aligned. change (2^64-32) with 18446744073709551584.
      rewrite ShadowKitA.land_m32 by lia. destruct (fake=?0);Z.div_mod_to_equations;lia. }
    pose proof FR as [_ _ _ WM _ _ _ _ _ _ _ _].
    pose proof (@RunDraw.atop_range rc). eapply (CharOuterPostA.stack_agrees q sp mm m').
    - apply (proj2 (stk_split psegsAS mm lo q sp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.A_dkitF.stk_wmonoA m mm lo sp ST ltac:(lia) WM) RANGE)).
    - intros a bound inside. apply KEEP;[exact bound|left;left;lia].
  Qed.

  Lemma finish_at (inner:Z->Prop) R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g fake mm
    R' st' d' bs' fc' m' g' amount r0 r2 r9 r19 r20 r23 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' (from_write:bool) :
    let t:=aligned sp in let b:=base t fake in let q:=localsp t fake in
    let Q:=result ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
    0<=sp<2^64 -> pre DriverCloseDepthA.depth T L R m st d LB bs FK ra (wz sp) tp fc lo B ->
    CharNativeStartA.frame R m ra s0 s1 s2 s3 s4 s5 s6 s7 L st d LB bs FK lo sp p g fake mm ->
    (forall a,inner a -> GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g a \/
      ~GzCallInstSA.gzc_aclientA AI (GzCallA.gz_blocksA LB bs FK) sp a) ->
    CharEffectsA.effects_at inner D (wz q) tp L R LB bs (nest fake FK) g d lo mm st' d' m' bs' fc' B R' g' ->
    writer m' d' bs' p g' -> stk psegsAS m' q sp -> DrvAgree.magree psegsAS (CharLiveReturnA.preserved t fake FK) mm m' ->
    evtF psegsAS R' (Q ((amount,g'),d') st' R')
      (MS (mkR r0 r2 gp tp t0 t1 t2 (wz sp) r9 (wz amount) a1 a2 a3 a4 a5 a6 a7
        (wz fake) r19 r20 (wz b) (wz (shadow_of b)) r23 s8 s9 s10 s11 t3 t4 t5 t6)
        F' (if from_write then pc 0x300 else pc 0x290) fc' None m' (seg_rom psegsAS)).
  Proof.
    intros t b q Q SP PRE FR NARROW E W HIGH MG. pose proof E as (POST & BK & LK & _).
    pose proof POST as [(_ & MI & _ & _ & HP & _) _].
    assert (ANY:handle m' d' bs' p g').
    { destruct W as (mode & rep & have & inv & ih). split;[split;[exact rep|split]|exact ih].
      - intros read. rewrite mode in read;discriminate.
      - intros _. exact (conj have inv). }
    eapply (CharLiveReturnA.restore resv T L R R' m st d LB bs FK lo B sp tp fc p g fake mm m' st' d' bs' g'
      ra s0 s1 s2 s3 s4 s5 s6 s7);[exact SP|exact PRE|exact FR|exact (proj1 (proj1 POST))|exact HP|exact MI|exact ANY|exact MG|].
    intros mf v VALID WM MU MARK FINAL H. apply evtF_done.
    exists t0,t1,t2,v,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,F',fc',mf,bs'. split;[reflexivity|].
    split;[|split;[|exact (conj LK H)]].
    2:{ intros x e seen. destruct (BK x e seen) as [e0|gone];[now left|right].
        intros k present key a range. destruct (NARROW a (gone k present key a range)) as [touch|no];[exact touch|exfalso;apply no].
        eapply (GzCallInstSA.gzc_aclient_heapA AI _ sp a k);[unfold GzCallA.gz_blocksA;apply in_or_app;left;apply in_map;apply in_or_app;now right|exact range]. }
    eapply (CharOuterPostA.pop inner resv D T L R R' m mm m' mf st st' d d' LB bs bs' FK lo B sp p g g' fake fc fc' ra tp s0 s1 s2 s3 s4 s5 s6 s7);
      eassumption.
  Qed.

  Lemma finish R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g fake mm
    R' st' d' bs' fc' m' g' amount r0 r2 r9 r19 r20 r23 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' (from_write:bool) :
    let t:=aligned sp in let b:=base t fake in let q:=localsp t fake in
    let Q:=result ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
    0<=sp<2^64 -> pre DriverCloseDepthA.depth T L R m st d LB bs FK ra (wz sp) tp fc lo B ->
    CharNativeStartA.frame R m ra s0 s1 s2 s3 s4 s5 s6 s7 L st d LB bs FK lo sp p g fake mm ->
    CharEffectsA.effects D (wz q) tp L R LB bs (nest fake FK) p g d lo mm st' d' m' bs' fc' B R' g' ->
    writer m' d' bs' p g' -> stk psegsAS m' q sp -> DrvAgree.magree psegsAS (CharLiveReturnA.preserved t fake FK) mm m' ->
    evtF psegsAS R' (Q ((amount,g'),d') st' R')
      (MS (mkR r0 r2 gp tp t0 t1 t2 (wz sp) r9 (wz amount) a1 a2 a3 a4 a5 a6 a7
        (wz fake) r19 r20 (wz b) (wz (shadow_of b)) r23 s8 s9 s10 s11 t3 t4 t5 t6)
        F' (if from_write then pc 0x300 else pc 0x290) fc' None m' (seg_rom psegsAS)).
  Proof.
    intros t b q Q SP PRE FR E W HIGH MG. eapply finish_at with (inner:=GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g);[exact SP|exact PRE|exact FR|intros a h;now left|exact E|exact W|exact HIGH|exact MG].
  Qed.

  Lemma failures (buffer:CharSeekJoinA.buffered resv) : CharSeekJoinA.joined resv.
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
