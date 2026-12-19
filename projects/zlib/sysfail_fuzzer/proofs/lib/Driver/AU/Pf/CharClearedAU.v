(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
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
  #[local] Abbreviation D := CharByteWriteAU.depth.
  #[local] Abbreviation T := CharCallAU.GZPUTC_TICKS_A.
  #[local] Abbreviation pre := (write_prekit44 AI resv).
  #[local] Abbreviation pin := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
  #[local] Abbreviation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.

  Definition branches := forall R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    st d L LB bs FK lo B sp p g c ab fake mm,
    let t:=aligned sp in let b:=base t fake in let q:=localsp t fake in let fs:=nest fake FK in
    let Q:=result ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
    0<=sp<2^64 -> 0<p -> -2^31<=c<2^31 -> gz_mode g=GZ_WRITE ->
    gz_pos g+gz_skip g+gz_have g+1<=GzBoundS.GZ_OFF_MAX -> (gz_size g=0 -> 2*gz_want g<=ABase.AREQMAX) ->
    pre DriverCloseDepthA.depth T L R m st d LB bs FK ra (wz sp) tp fc lo B ->
    CharNativeStartAU.frame R m ra s0 s1 s2 s3 s4 s5 s6 s7 L st d LB bs FK lo sp p g fake mm ->
    pre D T L R mm st d LB bs fs (pc 0x174) (wz q) tp fc lo B ->
    forall d1 st1 R1 F1 fc1 m1 bs1 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    let term:=ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (G_putc_model.putc_cont ab c (clear g)) d1 in
    pre D T L R1 m1 st1 d1 LB bs1 fs (pc 0x174) (wz q) tp fc1 lo B -> pin m1 tp -> writer m1 d1 bs1 p (clear g) ->
    post D (wz q) tp L R LB bs fs (errx d bs p g) lo mm st1 d1 m1 bs1 fc1 B R1 ->
    GzCallAU.gz_bkeepA d d1 bs (errx d bs p g) -> GzCallAU.gz_lkeepA d d1 bs bs1 ->
    GzOpenSAU.gz_error_lookup_keepA g d d1 -> DState.d_sched32 d1=DState.d_sched32 d ->
    DState.d_cfg d1=DState.d_cfg d -> DState.d_alloc_n d1=DState.d_alloc_n d ->
    DrvAgree.magree psegsAUS (CharPrivateFrameAU.protected fs q) mm m1 ->
    (gz_skip (clear g)=0 -> impl R1 term st1 Q
      (MS (mkR (pc 0x174) (wz q) gp tp t0 t1 t2 (wz sp) (wz t) (wz (gz_skip (clear g))) (wz 0)
        a2 a3 a4 a5 a6 a7 (wz fake) (wz c) (wz p) (wz b) (wz (shadow_of b)) (wz SHB)
        s8 s9 s10 s11 t3 t4 t5 t6) F1 (pc 0x1a4) fc1 None m1 (seg_rom psegsAUS))) /\
    (gz_skip (clear g)<>0 -> impl R1 term st1 Q
      (MS (mkR (pc 0x198) (wz q) gp tp t0 t1 t2 (wz sp) (wz t) (wz p) (wz 0)
        a2 a3 a4 a5 a6 a7 (wz fake) (wz c) (wz p) (wz b) (wz (shadow_of b)) (wz SHB)
        s8 s9 s10 s11 t3 t4 t5 t6) F1 (wz AddrAUS.f_gz_zero) fc1 None m1 (seg_rom psegsAUS))).

  Lemma writable (resume : branches) : CharNativeJoinAU.writable resv.
  Proof.
    intros R F fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      st d L LB bs FK lo B sp p g c ab SP P C H SUM SZ PIN PRE.
    unfold CharNativeJoinAU.accepted; cbv zeta.
    intros fake mm t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 FR MODE ERR.
    set (t:=aligned sp) in *. set (b:=base t fake) in *. set (sh:=shadow_of b) in *. set (q:=localsp t fake) in *.
    pose proof FR as [_ HH _ _ _ _ _ _ _ _ _ _].
    destruct (CharCalleeErrorAU.callee_context R m ra s0 s1 s2 s3 s4 s5 s6 s7 resv st d L LB bs FK lo B sp tp fc p g fake mm D T
      (pc 0x174) SP PIN PRE FR ltac:(split; [apply Z.ltb_lt|apply Z.leb_le];reflexivity) (Z.le_refl _) eq_refl) as [PM PP].
    fold t q in PP.
    eapply (CharCalleeErrorAU.continue R m ra s0 s1 s2 s3 s4 s5 s6 s7 resv st d L LB bs FK lo B sp p g c ab fake mm F fc);
      try solve [eassumption].
    intros d1 st1 R1 ms E SCHED CFG CLOCK.
    eapply (CharAfterErrorAU.route resv D T lo B p ab c (wz q) gp tp (wz sp) (wz t) (wz fake) (wz c)
      (wz b) (wz sh) s8 s9 s10 s11 g L R R1 mm st d LB bs (nest fake FK) fc F d1 st1 ms).
    - split;[apply Z.ltb_lt|apply Z.leb_le];reflexivity.
    - pose proof PP as [_ (_ & AL & _)]. change GzStackDepthsSA.GZERROR_STACK_SA with 32768.
      Z.div_mod_to_equations;lia.
    - exact P.
    - exact MODE.
    - exact HH.
    - exact PP.
    - exact PM.
    - exact E.
    - exact SCHED.
    - exact CFG.
    - exact CLOCK.
    - intros F1 fc1 m1 bs1 u0 u1 u2 u12 u13 u14 u15 u16 u17 u3 u4 u5 u6 NEW PIN1 W CP BK LK LOOK.
      eapply (resume R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm);
        try solve [eassumption].
      assert (Q64:bv_unsigned (wz q)=q).
      { pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
        cbv zeta in EF. rewrite (Mem.wa_unsigned sp SP) in EF.
        destruct EF as (_ & _ & _ & _ & _ & LOW & ROOM & H47 & _). pose proof (@RunDraw.atop_range rc) as AT.
        unfold q,localsp,t,aligned,base. change (2^64-32) with 18446744073709551584.
        rewrite ShadowKitA.land_m32 by lia. destruct (fake=?0);apply Mem.wa_unsigned;Z.div_mod_to_equations;lia. }
      pose proof HH as [[REP _] IH]. pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB bs IH) as IH2.
      pose proof (CharPrivateFrameAU.preserved resv D T D L R R1 mm st d LB bs (nest fake FK) (pc 0x174) (wz q)
        tp fc lo B (errx d bs p g) st1 d1 m1 bs1 fc1 PP CP
        (fun a X=>PublicWriteFrameAU.w0_errx_blkA gd gi _ p g _ mm a REP IH2 X) ltac:(apply Z.ltb_lt;reflexivity)) as KEEP.
      now rewrite Q64 in KEEP.
  Qed.
End GzipPutc.
