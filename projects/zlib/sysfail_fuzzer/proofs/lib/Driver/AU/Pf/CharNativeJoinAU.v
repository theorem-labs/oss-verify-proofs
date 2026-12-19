(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst AddrEval Frame Cells Arr Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require CharCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeEntryAU CharNativeStartAU CharNativeReturnAU CharNativePostAU WriterDirectAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU ZliftSKitA AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m GzBoundS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation heap:= (AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
Section Native.
  Context {rc:runConstT}.
  Variables (R:footprint) (F:bvmap 5 word) (fc:bv 32) (m:word->option BvBase.byte).
  Variables x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  Local Notation machine mm ip regs := (MS regs F ip fc None mm (seg_rom psegsAUS)).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc+ofs))).
  Local Notation blocks LB LBL FK := (GzCallAU.gz_blocksA LB LBL FK).
  Local Notation live f bs := (if f=?0 then bs else ABase.mkABlock (ABase.ABFake 0) f 64::bs).

  Local Notation AI:=AInstanceFSAU.AI_SA.
  Local Notation post:=(@GzWriteSAU.gz_w_postAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    DriverCloseDepthA.depth handle).
  Local Notation frame:=(CharNativeStartAU.frame R m x1 x8 x9 x18 x19 x20 x21 x22 x23).
  Local Notation aligned:=CharNativeStartAU.aligned.
  Local Notation local_base:=CharNativeStartAU.local_base.
  Local Notation local_sp:=CharNativeStartAU.local_sp.
  Variable resv : list (Z*Z).
  Definition accepted st d L LB LBL FK lo B sp p g c ab : Prop :=
    let top:=aligned sp in
    forall fake mm t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6,
    let fb:=local_base top fake in let sh:=shadow_of fb in let ls:=local_sp top fake in
    frame L st d LB LBL FK lo sp p g fake mm ->
    gz_mode g=GZ_WRITE -> gz_err g=0 \/ gz_again g<>0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (CharCallAU.gzputc_zA resv g ab c d) st
      (post x1 (wz sp) x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 L LB LBL FK lo B p m R g d)
      (machine mm (wz AddrAUS.f_gz_error) (mkR (pc 0x174) (wz ls) x3 x4 t0 t1 t2 (wz sp) (wz top)
        (wz p) (wz 0) (wz 0) (wz (-13)) a4 a5 a6 a7 (wz fake) (wz c) (wz p) (wz fb) (wz sh)
        (wz SHB) x24 x25 x26 x27 t3 t4 t5 t6)).
  Lemma join st d L LB LBL FK lo B sp p g c ab :
    0<=sp<2^64 -> 0<p -> handle m d LBL p g ->
    write_prekit44 AI resv DriverCloseDepthA.depth CharCallAU.GZPUTC_TICKS_A L R m st d LB LBL FK x1 (wz sp) x4 fc lo B ->
    accepted st d L LB LBL FK lo B sp p g c ab ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (CharCallAU.gzputc_zA resv g ab c d) st
      (post x1 (wz sp) x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 L LB LBL FK lo B p m R g d)
      (machine m (wz AddrAUS.f_gzputc) (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz c) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)).
  Proof.
    intros SP POS H PRE OK.
    lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA _ ?comp _ ?q _ =>
      apply (WriterDirectAU.gwdA_impl_evt _ R comp st q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R comp st q)) end;[|intros ms HC;exact HC].
    eapply CharNativeStartAU.enter;try solve [eassumption].
    - intros fake mm t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 fb sh ls FR MODE ERR. apply evtF_done.
      exact (OK fake mm t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 FR MODE ERR).
    - intros fake mm t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 fb sh ls FR MODE u v.
      assert (GUARD:GzPut_m.gz_guard_w g=false).
      { unfold GzPut_m.gz_guard_w. change (GzStateS.Z_OK) with 0.
        destruct MODE as [BAD|[ERR AGAIN]].
        - rewrite (proj2 (Z.eqb_neq _ _) BAD). reflexivity.
        - rewrite (proj2 (Z.eqb_neq _ _) ERR),AGAIN,Z.eqb_refl. now rewrite Bool.andb_false_r. }
      eapply CharNativeReturnAU.reject;try solve [eassumption].
      intros mf ret (HPF & HF & MI & WM & MU & KEEP). apply evtF_done.
      unfold CharCallAU.gzputc_zA.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
        (fun hk=>GzPut_m.gzputc_m hk g ab c) (-1,g) d st).
      + unfold GzPut_m.gzputc_m. rewrite GUARD. reflexivity.
      + apply evtF_done. unfold GzWriteSAU.gz_w_postAU;cbv beta iota.
        exists t0,t1,t2,ret,v,(wz (-13)),a4,a5,a6,a7,t3,t4,t5,t6,F,fc,mf,LBL.
        split;[reflexivity|]. split.
        * pose proof (CharNativeEntryAU.entry_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PRE) as EF.
          assert (U:bv_unsigned (wz sp)=sp) by (rewrite Z_to_bv_unsigned;change (sp mod (2^64)=sp);now apply Z.mod_small).
          cbv zeta in EF. rewrite U in EF. destruct EF as (_ & _ & _ & _ & _ & LOW & ROOM & S47 & _).
          pose proof (@RunDraw.atop_range rc) as ATR.
          assert (T:sp-127<=aligned sp<=sp-96 /\ aligned sp mod 8=0).
          { unfold aligned. change (2^64-32) with 18446744073709551584. rewrite ShadowKitA.land_m32 by lia.
            Z.div_mod_to_equations;lia. }
          eapply CharNativePostAU.post with (resv:=resv) (top:=aligned sp);try rewrite U;
            try solve [eassumption|lia].
        * split;[intros x e HB;left;exact HB|]. split;[intros x e k b1 b2 lk;eapply LibBlkMapA.bmapA_In;exact lk|exact HF].
  Qed.
End Native.
Section Binding.
  Context {rc:runConstT}.
  Local Notation AI:=AInstanceFSAU.AI_SA.
  Definition writable resv : Prop :=
    forall R F fc m x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      st d L LB LBL FK lo B sp p g c ab,
    0<=sp<2^64 -> 0<p -> -2^31<=c<2^31 -> handle m d LBL p g ->
    gz_pos g+gz_skip g+gz_have g+1<=GzBoundS.GZ_OFF_MAX ->
    (gz_size g=0 -> 2*gz_want g<=ABase.AREQMAX) ->
    GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m x4 ->
    write_prekit44 AI resv DriverCloseDepthA.depth CharCallAU.GZPUTC_TICKS_A L R m st d LB LBL FK x1 (wz sp) x4 fc lo B ->
    accepted R F fc m x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 resv
      st d L LB LBL FK lo B sp p g c ab.
  Theorem native resv : writable resv -> CharCallAU.spec resv.
  Proof.
    intros RUN. unfold CharCallAU.spec,CharCallAU.call.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m L R st d LB LBL FK p c g ab lo B AP P AC C H SUM SZ PIN PRE. subst a1.
    remember (bv_unsigned sp) as z eqn:Z.
    assert (BOUND:0<=z<2^64) by (rewrite Z;apply bv_unsigned_in_range).
    assert (S:sp=wz z) by (rewrite Z;apply eq_sym,Z_to_bv_bv_unsigned). subst sp.
    assert (A:a0=wz p) by (rewrite <- AP;apply eq_sym,Z_to_bv_bv_unsigned). subst a0.
    eapply join;try solve [eassumption]. apply RUN;eassumption.
  Qed.
End Binding.
