(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcStatusAU GzipGetcReadAU
  GzipGetcBufferedReturnAU GzipGetcBufferedFrameAU GzipGetcBufferAU GzipGetcNativeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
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
Module BF := GzipGetcBufferedFrameAU.
Local Notation sh := ShadowA.shadow_of.
Local Notation value g := (GzRdOpsM.gz_out_at g (gz_next g)).
Section Release.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Variable resv : list (Z*Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA depth).

Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation free := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free.
Local Notation law := CharNativeRepresentationAU.handle_kept.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.


Theorem subcall L R m st d lb lib fk lo bound p g (Q:machine_state->Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  let q:=32*((bv_unsigned sp-96)/32) in
  4224<=depth -> 0<=ticks -> pre ticks L R m st d lb lib fk ra sp tp fc lo bound ->
  free L (blocks lb lib fk) 0 -> bv_unsigned a0=p -> handle m d lib p g -> gz_mode g=GZ_READ ->
  (gz_again g<>0 \/ (gz_have g=0 /\ GzReadM.gz_serious g=false)) ->
  (forall first fb i0 i1 i2 x4 x5 x6 x7 i3 i4 i5 i6 (v4:word),
    GzipGetcHeadAU.ready L R m first (ModelA.psa_m st) (blocks lb lib fk) (bv_unsigned sp) lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
    gz_again g<>0 ->
    evtF image R Q (MS (mkR (pc 0x1ac) (wz q) gp tp i0 i1 i2 (wz (bv_unsigned sp)) (wz q)
      (wz p) (wz 0) (wz 0) (wz (-5)) x4 x5 x6 x7 (wz fb) (wz p) v4 (wz fb) (wz ShadowA.SHB) (wz (sh fb))
      (wz (Z.shiftr p 3)) s9 s10 s11 i3 i4 i5 i6) fr (wz AddrAUS.f_gz_error) fc None first (seg_rom image))) ->
  (forall first fb i0 i1 i2 x4 x5 x6 x7 i3 i4 i5 i6,
    GzipGetcHeadAU.ready L R m first (ModelA.psa_m st) (blocks lb lib fk) (bv_unsigned sp) lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
    gz_again g=0 -> gz_have g=0 -> GzReadM.gz_serious g=false ->
    evtF image R Q (MS (mkR (pc 0x244) (wz q) gp tp i0 i1 i2 (wz (bv_unsigned sp)) (wz q)
      (wz p) (wz (fb+32)) (wz 1) (wz (-5)) x4 x5 x6 x7 (wz fb) (wz p) (wz (fb+32)) (wz fb) (wz ShadowA.SHB)
      (wz (sh fb)) (wz (sh p)) s9 s10 s11 i3 i4 i5 i6) fr (wz AddrAUS.f_gz_read) fc None first (seg_rom image))) ->
  evtF image R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6) fr (pc 0) fc None m (seg_rom image)).
Proof.
  intros q deep budget orig available file hand read branch on_error on_read.
  assert (weak:pre 0 L R m st d lb lib fk ra sp tp fc lo bound).
  { destruct orig as [dp (resident & aligned & even & round & limit & locale & schedule & allocated & room & rest)].
    split;[exact dp|]. repeat first [assumption|solve [lia]|split]. }
  destruct (BF.block m d lib p g hand) as (k & member & loc & extent).
  assert (listed:In (GzCallAU.to_ablockS k) (blocks lb lib fk)).
  { apply in_or_app;left;apply in_map,in_or_app;right;exact member. }
  pose proof (proj1 (proj1 orig)) as hp.
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ hp listed) as (above & _).
  change (B.AIMG_HI<=LibBlkMapA.ab3_addr k) in above. unfold B.AIMG_HI in above.
  assert (positive:0<p) by lia.
  pose proof (CharNativeRepresentationAU.footprint L R (ModelA.psa_m st) m d lb lib fk p g hand hp) as fp.
  eapply (GzipGetcHeadAU.enter resv depth ticks L R m st d lb lib fk lo bound);try eassumption.
  intros first fb i0 i1 i2 x4 x5 x6 x7 i3 i4 i5 i6 ready.
  assert (arg:a0=wz p) by (rewrite <-file;now rewrite Z_to_bv_bv_unsigned). rewrite arg.
  pose proof ready as (_ & _ & _ & _ & _ & active & inv & mono & mu & _).
  pose proof (GzipGetcNativeAU.preserve resv depth L R m first st d lb lib fk lo bound ra sp tp fc p g
    deep weak hand mono mu) as present.
  destruct (GzWriteIdlePfAU.gzwi_cellsA gd gi first _ p g (proj1 (proj1 present))) as (mode_cell & _ & blk & ranges & modes).
  eapply GzipGetcModeAU.dispatch with (mode:=gz_mode g);try solve [eassumption|rewrite read;unfold GZ_READ;lia|intros v wrong;unfold GZ_READ,GZ_WRITE in *;lia].
  intros v4 reading. pose proof (proj1 (proj1 present)) as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
    pad & pad2 & zr1 & zr2 & self & cells & _).
  unfold GzStateP.gz_cells,GzStateP.c4,GzStateP.c8 in cells.
  rdk_split_groups cells [1;13;1;8;1;8]%nat.
  pose proof (rdk_ranges_err g ranges) as small.

  pose proof (proj1 ((proj1 (proj2 (proj1 present))) read)) as rh.
  destruct rh as (_ & _ & _ & have_nonneg & nx_size & _ & _ & _ & again_ok & _ & _ & _ & _ & _ & maxsz & _).
  assert (have_ok:0<=gz_have g<2^31) by (destruct (Z.eq_dec (gz_have g) 0);[lia|specialize (nx_size ltac:(lia));lia]).
  assert (body:forall z2,evtF image R Q (MS (mkR (pc 0x64) (wz (32*((bv_unsigned sp-96)/32))) gp tp i0 i1 i2
    (wz (bv_unsigned sp)) (wz (32*((bv_unsigned sp-96)/32))) (wz (-1)) (wz (p+76)) (wz z2) (wz (-5))
    x4 x5 x6 x7 (wz fb) (wz p) v4 (wz fb) (wz ShadowA.SHB) (wz (sh fb))
    (wz (Z.shiftr p 3)) s9 s10 s11 i3 i4 i5 i6) fr (pc 0x184) fc None first (seg_rom image))).
  2: { destruct (Z.eq_dec (gz_err g) 0) as [normal|ne0].
       - eapply GzipGetcReadAU.status;try solve [eassumption|left;exact normal|apply body].
       - destruct (Z.eq_dec (gz_err g) (-5)) as [short|ne5].
         + eapply GzipGetcReadAU.status;try solve [eassumption|right;exact short|apply body].
         + pose proof (rdk_serious_of g ne0 ne5) as serious. assert (retry:gz_again g<>0) by intuition congruence.
           eapply GzipGetcStatusAU.serious with (err:=gz_err g) (again:=gz_again g) (have:=gz_have g);
             try solve [eassumption|lia|intros;apply body|intros;contradiction]. }
  intro z2. eapply GzipGetcReadAU.retry with (again:=gz_again g);try solve [eassumption|lia].
  - intro clear. destruct branch as [retry|[empty normal]];[contradiction|].
    eapply GzipGetcReadAU.pending with (have:=gz_have g);try solve [eassumption|intros;contradiction].
    intros _. apply GzipGetcReadAU.request. apply on_read;assumption.
  - intro retry. apply (on_error first fb i0 i1 i2 x4 x5 x6 x7 i3 i4 i5 i6 v4);assumption.
Qed.
End Release.
