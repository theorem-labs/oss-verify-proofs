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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharFinishA CharBufferRouteA CharBufferAppendA CharBufferPostA
  CharNativeRepresentationA WriterBufferInputA WriterBufferModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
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

  Definition slow := CharSeekJoinA.joined_at resv (pc 0x2d8)
    (fun g=>gz_skip g=0 /\ (gz_size g=0 \/ gz_size g<=WriterBufferModelA.gzw_haveA g)) (fun accepted _=>accepted).

  Lemma buffer (fallback:slow) : CharSeekJoinA.buffered resv.
  Proof.
    intros R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm t b q fs Q
      SP P C PRE FR START gr dc sc Rc fcc mc bc CALL PIN W SUM E KEEP F x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 SK.
    pose proof CALL as [(HE & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & (_ & _ & IMG & _) & _) _].
    pose proof W as (mode & REP & have & inv & ih).
    assert (ANY:handle mc dc bc p gr).
    { split;[split;[exact REP|split]|exact ih]. intros read;rewrite mode in read;discriminate. intros _;exact (conj have inv). }
    pose proof (CharNativeRepresentationA.footprint L Rc _ mc dc LB bc fs p gr ANY HE) as FP.
    assert (PTR:bv_unsigned (wz q)=q).
    { pose proof (CharNativeEntryA.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
      cbv zeta in EF. rewrite (Mem.wa_unsigned sp SP) in EF. destruct EF as (_ & _ & _ & _ & _ & LOW & ROOM & HIGH & _).
      pose proof (@RunDraw.atop_range rc). unfold q,t,localsp,base,aligned. change (2^64-32) with 18446744073709551584.
      rewrite ShadowKitA.land_m32 by lia. destruct (fake=?0);apply Mem.wa_unsigned;Z.div_mod_to_equations;lia. }
    eapply WriterDirectA.gwdA_impl_evt with (P:=impl Rc (lift (CharContinuation.after_seek ab c (0,gr)) dc) sc Q);[|auto].
    eapply (CharBufferRouteA.route) with (d:=dc) (L:=L) (heap:=ModelA.psa_m sc) (LB:=LB) (bs:=bc) (FK:=fs) (g:=gr);
      [exact W|exact P|exact MI|exact FP|exact HE|exact IMG| |].
    - intros condition v10 v11 v12 v13 v14 v15 v16. apply evtF_done.
      exact (fallback R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g c ab fake mm
        SP P C PRE FR START gr dc sc Rc fcc mc bc CALL PIN W SUM E KEEP F x1 t0 t1 t2 v10 v11 v12 v13 v14 v15 v16 a7 t3 t4 t5 t6 (conj SK condition)).
    - intros id s obj mn v17 CEL NZ ROOM MN WM MU PN. apply evtF_done.
      assert (HAVE:G_putc_model.putc_have gr=WriterBufferModelA.gzw_haveA gr).
      { unfold G_putc_model.putc_have,G_putc_model.putc_ni,WriterBufferModelA.gzw_haveA,WriterBufferModelA.gzw_g1A.
        destruct (gz_avail_in gr=?0);reflexivity. }
      pose proof (proj1 (proj1 inv)) as WK. pose proof WK as (_ & want & maxwant & _ & _ & _ & _ & _ & _ & live).
      pose proof (proj1 (live NZ)) as size. pose proof (proj1 (WriterBufferModelA.bufA_copy gr 1 WK NZ ltac:(lia))) as bounds.
      eapply CharByteWriteA.inline;[exact SK|lia|unfold gz_u32;lia|lia|].
      eapply CharBufferAppendA.append with (m0:=mc) (L:=L) (heap:=ModelA.psa_m sc) (LB:=LB) (FK:=fs) (id:=id) (s:=s) (obj:=obj);
        [exact W|exact CEL|exact HE|exact NZ|exact ROOM|exact SUM|exact P|exact C|exact FP|exact IMG|exact MN|exact WM|exact MU|exact PN|].
      intros mf z12 z14 z15 z16 z23 wf valid mono touched.
      destruct (CharBufferPostA.store resv D GzWriteSA.GZWRITE_TICKS_A (wz q) tp L Rc LB bc fs p gr dc lo B (pc 0x2ec) fcc mc sc mf id s obj c
        CALL ltac:(apply Z.ltb_lt;reflexivity) W NZ ROOM CEL valid mono touched) as (POST & MG & SELF & SAME).
      rewrite PTR in MG.
      assert (FINAL:CharEffectsA.effects D (wz q) tp L R LB bs fs p g d lo mm sc dc mf bc fcc B Rc (G_putc_model.putc_g' gr c)).
      { eapply (CharEffectsA.compose resv D T (wz q) tp L R Rc Rc LB bs bc bc fs p g gr _ lo B mm mc mf st sc sc d dc dc (pc 0x16c) fc fcc fcc);
          [exact START|apply Z.ltb_lt;reflexivity|exact E|exact POST| | |lia|exact SELF| |].
        - intros id0 e0 hit;now left.
        - intros id0 e0 k _ _ BM;eapply bmapA_In;exact BM.
        - intros id0 e0 _ lookup;exact lookup.
        - intros id0 member;left;now rewrite SAME in member. }
      assert (ALL:DrvAgree.magree psegsAS (CharPrivateFrameA.protected fs q) mm mf) by
        (eapply DrvAgree.magree_trans;[exact KEEP|exact MG]).
      eapply (CharFinishA.finish resv R fc m ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st d L LB bs FK lo B sp p g fake mm
        Rc sc dc bc fcc mf _ (c mod 256) x1 (wz q) (wz t) (wz c) (wz p) z23 t0 t1 t2 (wz (gz_pos gr+1)) z12 (wz (shadow_of (p+144))) z14 z15 z16 v17
        t3 t4 t5 t6 F false);try eassumption.
      + exact (CharFinishA.above resv R fc m ra tp s0 s1 s2 s3 s4 s5 s6 s7 st d L LB bs FK lo B sp p g fake mm mf SP PRE FR ALL).
      + intros a range [protected _]. exact (ALL a range protected).
  Qed.
End GzipPutc.
