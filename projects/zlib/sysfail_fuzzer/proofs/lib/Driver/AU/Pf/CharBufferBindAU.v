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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharFinishAU CharBufferRouteAU CharBufferAppendAU CharBufferPostAU
  CharNativeRepresentationAU WriterBufferInputAU WriterBufferModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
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

  Definition slow := CharSeekJoinAU.joined_at resv (pc 0x318)
    (fun g=>gz_skip g=0 /\ (gz_size g=0 \/ gz_size g<=WriterBufferModelAU.gzw_haveA g)) (fun accepted _=>accepted).

  Lemma buffer (fallback:slow) : CharSeekJoinAU.buffered resv.
  Proof.
    intros R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm t b q fs Q
      SP P C PRE FR START gr dc sc Rc fcc mc bc CALL PIN W SUM E KEEP F x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 SK.
    pose proof CALL as [(HE & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & (_ & _ & IMG & _) & _) _].
    pose proof W as (mode & REP & have & inv & ih).
    assert (ANY:handle mc dc bc p gr).
    { split;[split;[exact REP|split]|exact ih]. intros read;rewrite mode in read;discriminate. intros _;exact (conj have inv). }
    pose proof (CharNativeRepresentationAU.footprint L Rc _ mc dc LB bc fs p gr ANY HE) as FP.
    assert (PTR:bv_unsigned (wz q)=q).
    { pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
      cbv zeta in EF. rewrite (Mem.wa_unsigned sp SP) in EF. destruct EF as (_ & _ & _ & _ & _ & LOW & ROOM & HIGH & _).
      pose proof (@RunDraw.atop_range rc). unfold q,t,localsp,base,aligned. change (2^64-32) with 18446744073709551584.
      rewrite ShadowKitA.land_m32 by lia. destruct (fake=?0);apply Mem.wa_unsigned;Z.div_mod_to_equations;lia. }
    eapply WriterDirectAU.gwdA_impl_evt with (P:=impl Rc (lift (CharContinuation.after_seek ab c (0,gr)) dc) sc Q);[|auto].
    eapply (CharBufferRouteAU.route) with (d:=dc) (L:=L) (heap:=ModelA.psa_m sc) (LB:=LB) (bs:=bc) (FK:=fs) (g:=gr);
      [exact W|exact P|exact MI|exact FP|exact HE|exact IMG| |].
    - intros condition v10 v11 v12 v13 v14 v15 v16. apply evtF_done.
      exact (fallback R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm
        SP P C PRE FR START gr dc sc Rc fcc mc bc CALL PIN W SUM E KEEP F x1 t0 t1 t2 v10 v11 v12 v13 v14 v15 v16 a7 t3 t4 t5 t6 (conj SK condition)).
    - intros id s obj mn v17 CEL NZ ROOM MN WM MU PN. apply evtF_done.
      assert (HAVE:G_putc_model.putc_have gr=WriterBufferModelAU.gzw_haveA gr).
      { unfold G_putc_model.putc_have,G_putc_model.putc_ni,WriterBufferModelAU.gzw_haveA,WriterBufferModelAU.gzw_g1A.
        destruct (gz_avail_in gr=?0);reflexivity. }
      pose proof (proj1 (proj1 inv)) as WK. pose proof WK as (_ & want & maxwant & _ & _ & _ & _ & _ & _ & live).
      pose proof (proj1 (live NZ)) as size. pose proof (proj1 (WriterBufferModelAU.bufA_copy gr 1 WK NZ ltac:(lia))) as bounds.
      eapply CharByteWriteAU.inline;[exact SK|lia|unfold gz_u32;lia|lia|].
      eapply CharBufferAppendAU.append with (m0:=mc) (L:=L) (heap:=ModelA.psa_m sc) (LB:=LB) (FK:=fs) (id:=id) (s:=s) (obj:=obj);
        [exact W|exact CEL|exact HE|exact NZ|exact ROOM|exact SUM|exact P|exact C|exact FP|exact IMG|exact MN|exact WM|exact MU|exact PN|].
      intros mf z12 z14 z15 z16 z23 wf valid mono touched.
      destruct (CharBufferPostAU.store resv D GzWriteSAU.GZWRITE_TICKS_AU (wz q) tp L Rc LB bc fs p gr dc lo B (pc 0x32c) fcc mc sc mf id s obj c
        CALL ltac:(apply Z.ltb_lt;reflexivity) W NZ ROOM CEL valid mono touched) as (POST & MG & SELF & SAME).
      rewrite PTR in MG.
      assert (FINAL:CharEffectsAU.effects D (wz q) tp L R LB bs fs p g d lo mm sc dc mf bc fcc B Rc (G_putc_model.putc_g' gr c)).
      { eapply (CharEffectsAU.compose resv D T (wz q) tp L R Rc Rc LB bs bc bc fs p g gr _ lo B mm mc mf st sc sc d dc dc (pc 0x174) fc fcc fcc);
          [exact START|apply Z.ltb_lt;reflexivity|exact E|exact POST| | |lia|exact SELF| |].
        - intros id0 e0 hit;now left.
        - intros id0 e0 k _ _ BM;eapply bmapA_In;exact BM.
        - intros id0 e0 _ lookup;exact lookup.
        - intros id0 member;left;now rewrite SAME in member. }
      assert (ALL:DrvAgree.magree psegsAUS (CharPrivateFrameAU.protected fs q) mm mf) by
        (eapply DrvAgree.magree_trans;[exact KEEP|exact MG]).
      eapply (CharFinishAU.finish resv R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g fake mm
        Rc sc dc bc fcc mf _ (c mod 256) x1 (wz q) (wz t) (wz c) (wz p) z23 t0 t1 t2 (wz (gz_pos gr+1)) z12 (wz (shadow_of (p+144))) z14 z15 z16 v17
        t3 t4 t5 t6 F false);try eassumption.
      + exact (CharFinishAU.above resv R fc m ra tp s0 s1 s2 s3 s4 s5 s6 s7 st d L LB bs FK lo B sp p g fake mm mf SP PRE FR ALL).
      + intros a range [protected _]. exact (ALL a range protected).
  Qed.
End GzipPutc.
