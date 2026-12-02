(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcHeadAU CharNativeMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcStatusAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzReadFuel GzErrorS StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReleaseAU GzipGetcModeAU GzWriteIdlePfAU CharNativeRepresentationAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Mem := CharNativeMemoryAU.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
Section Release.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Variable resv : list (Z*Z).
Variable depth : Z.
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth 0).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA depth).

Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation free := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free.
Local Notation law := CharNativeRepresentationAU.handle_kept.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.

Lemma preserve L R m mf st d lb lib fk lo bound ra sp tp fc p g :
  4224<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  handle m d lib p g -> wmono image m mf -> munch (Mem.completed (B.al_fake L) lo (bv_unsigned sp)) m mf ->
  handle mf d lib p g.
Proof.
  intros deep orig hand wm mu.
  destruct orig as [(hp & _ & _ & _ & sb & sys & _ & _ & floor & _) (_ & al & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  change (ATOP+4096<=lo) in floor. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  pose proof (ALayout.ao_stack L (proj1 hp)) as (_ & _ & high & _).
  set (q:=32*((bv_unsigned sp-96)/32)).
  assert (qr:bv_unsigned sp-112<=q<=bv_unsigned sp-96) by (unfold q;Z.div_mod_to_equations;lia).
  eapply (law m mf d lb lib fk p g);[exact hand|exact wm|].
  eapply (Mem.allocated_bytes L R _ (blocks lb lib fk) m mf lo (bv_unsigned sp) q);
    try solve [eassumption|lia|unfold q;Z.div_mod_to_equations;lia].
  exact (Mem.entered_within _ lo (bv_unsigned sp) q 1 m mf mu).
Qed.

Theorem rejected L R m st d lb lib fk lo bound X p g fuel skip_fuel fetch_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  4224<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  free L (blocks lb lib fk) 0 -> bv_unsigned a0=p -> handle m d lib p g -> (gz_mode g<>GZ_READ \/ (GzReadM.gz_serious g=true /\ gz_again g=0 /\ gz_have g=0)) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
        (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel skip_fuel fetch_fuel g) d) st
    (fun result st' R' ms=>let '(res,d'):=result in
      res=(-1,g) /\ d'=d /\ st'=st /\ R'=R /\
      exists i0 i1 i2 x1 x2 x3 x4 x5 x6 x7 i3 i4 i5 i6 mf,
      ms=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (fst res)) x1 x2 x3 x4 x5 x6 x7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom image) /\
      post sp tp L R lb lib fk X lo m st' d' mf lib fc bound R' /\ handle mf d' lib p (snd res))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (pc 0) fc None m (seg_rom image)).
Proof.
  intros deep orig available file hand reject.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (-1,g) d st).
  { unfold GzRdOpsM.gzgetc_m. destruct reject as [mode|(serious & again & count)].
    - rewrite (proj2 (Z.eqb_neq _ _) mode);reflexivity.
    - rewrite serious,again,count. destruct (gz_mode g=?GZ_READ);reflexivity. }
  eapply (GzipGetcHeadAU.enter resv depth 0 L R m st d lb lib fk lo bound);try eassumption.
  intros mm fb i0 i1 i2 x4 x5 x6 x7 i3 i4 i5 i6 ready.
  assert (arg:a0=wz p) by (rewrite <-file;now rewrite Z_to_bv_bv_unsigned).
  rewrite arg. pose proof (proj1 (proj1 orig)) as hp.
  pose proof ready as (_ & _ & _ & _ & _ & _ & _ & wm & mu & _).
  pose proof (preserve L R m mm st d lb lib fk lo bound ra sp tp fc p g deep orig hand wm mu) as present.
  pose proof (CharNativeRepresentationAU.footprint L R (ModelA.psa_m st) m d lb lib fk p g hand hp) as fp.
  destruct (GzWriteIdlePfAU.gzwi_cellsA gd gi mm _ p g (proj1 (proj1 present))) as (mode_cell & _ & blk & _ & modes).
  assert (range:0<=gz_mode g<2^31) by (destruct modes as [->| ->];unfold GZ_READ,GZ_WRITE;lia).
  assert (low:0<=p) by (destruct blk as (_ & _ & geo);unfold LayoutA.amem_rng,LayoutA.HIGHMEM_LO in geo;lia).
  destruct (Z.eq_dec p 0) as [->|pos].
  1: eapply GzipGetcModeAU.null.
  2: eapply GzipGetcModeAU.dispatch with (mode:=gz_mode g);try solve [eassumption|lia].
  2: intros ? _.
  3: {
    intros v4 reading. destruct reject as [reject|(err & again & count)];[contradiction|].
    pose proof (proj1 (proj1 present)) as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
      pad & pad2 & zr1 & zr2 & self & cells & _ & _ & _ & _ & ranges & _).
    unfold GzStateP.gz_cells,GzStateP.c4,GzStateP.c8 in cells.
    rdk_split_groups cells [1;13;1;8;1;8]%nat.
    destruct (rdk_serious_ne g err) as [ne0 ne5].
    pose proof (rdk_ranges_err g ranges) as small.
    rewrite again,count in *. eapply GzipGetcStatusAU.serious with (err:=gz_err g) (again:=0) (have:=0);
      try solve [eassumption|lia|intros;contradiction].
    intros _ _. eapply (GzipGetcReleaseAU.finish resv depth 0 L R m mm st d lb lib fk lo bound _ X fb);try eassumption.
    intros mf hp' wm' mu';apply evtF_done;repeat (split;[reflexivity|]);
      do 15 eexists;split;[reflexivity|];split;[exact hp'|].
    eapply preserve;eassumption. }
  all: eapply (GzipGetcReleaseAU.finish resv depth 0 L R m mm st d lb lib fk lo bound _ X fb);try eassumption.
  all: intros mf hp' wm' mu';apply evtF_done;repeat (split;[reflexivity|]);
    do 15 eexists;split;[reflexivity|];split;[exact hp'|].
  all: eapply preserve; eassumption.
Qed.
Theorem wrong_mode L R m st d lb lib fk lo bound X p g fuel skip_fuel fetch_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  4224<=depth -> pre L R m st d lb lib fk ra sp tp fc lo bound ->
  free L (blocks lb lib fk) 0 -> bv_unsigned a0=p -> handle m d lib p g -> gz_mode g<>GZ_READ ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
        (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel skip_fuel fetch_fuel g) d) st
    (fun result st' R' ms=>let '(res,d'):=result in
      res=(-1,g) /\ d'=d /\ st'=st /\ R'=R /\
      exists i0 i1 i2 x1 x2 x3 x4 x5 x6 x7 i3 i4 i5 i6 mf,
      ms=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz (fst res)) x1 x2 x3 x4 x5 x6 x7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom image) /\
      post sp tp L R lb lib fk X lo m st' d' mf lib fc bound R' /\ handle mf d' lib p (snd res))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (pc 0) fc None m (seg_rom image)).
Proof. intros deep orig available file hand mode. eapply rejected;try eassumption. now left. Qed.
End Release.
