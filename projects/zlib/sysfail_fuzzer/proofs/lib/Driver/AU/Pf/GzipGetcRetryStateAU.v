(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS GzBoundS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipMemErrorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzWriteRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzReadSAUW2 GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcNestedAU GzipGetcScratchAU GzipGetcHeadAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Err := GzipMemErrorAU.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Notation thread := (wz C.gzc_RATPA).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation blocks := GzCallAU.gz_blocksA.
Section Refill.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Local Notation error_depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation error_post := (@GzOpenSAU.gz_error_postDA rc heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA gd gi error_depth).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU CharErrorStateAU WriterHandleAU PublicWriteFrameAU
 GzWriteIdlePfAU GzipGetcBufferAU GzipGetcBufferedFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
Local Notation errx d lib p g := (GzOpenSAU.gz_error_xA (table d lib) p g).
Local Notation cleared g := (gz_error_m g 0 None None).
Local Open Scope Z_scope.
Lemma reenter D T inner L R R' m st d lb lib fk ra sp tp fc lo bound p g st' d' now lib' fc' :
  0<inner<=D -> (bv_unsigned sp-inner) mod 8=0 ->
  pre D T L R m st d lb lib fk ra sp tp fc lo bound -> pin m tp -> gz_mode g=GZ_READ -> handle m d lib p g ->
  DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d -> DState.d_alloc_n d'=DState.d_alloc_n d ->
  post inner sp tp L R lb lib fk (errx d lib p g) lo m st' d' now lib' fc' bound R' ->
  GzOpenSAU.repA gd gi now (table d' lib') p (cleared g) -> GzStateBlkA.gz_in_heapA (table d' lib') (cleared g) lib' ->
  pre D T L R' now st' d' lb lib' fk ra sp tp fc' lo bound /\ pin now tp /\ handle now d' lib' p (cleared g) /\
  post D sp tp L R lb lib fk (fp d lib p g) lo m st' d' now lib' fc' bound R'.
Proof.
  intros fits align before pinned mode [[rep [read _]] owned] schedule cfg ticks err rep' owned'.
  pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g lb lib owned) as all.
  assert (foreign:forall a,errx d lib p g a -> exists k,In k (lb++lib) /\ LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k)
    by (intros a hit;exact (PublicWriteFrameAU.w0_errx_blkA gd gi _ p g _ m a rep all hit)).
  pose proof (CharErrorStateAU.extend resv D T inner L R R' m st d lb lib fk ra sp tp fc lo bound _ st' d' now lib' fc'
    fits align before foreign err) as full.
  pose proof (GzipErrorDeniedAU.heap_off_pin resv D T L R m st d lb lib fk ra sp tp fc lo bound _ before foreign) as off.
  destruct (GzipErrorDeniedAU.after_effect resv D T L R R' m now st st' d d' lb lib lib' fk ra sp tp fc fc' lo bound _
    before pinned full off schedule cfg ticks ltac:(lia)) as [next pin'].
  split;[exact next|]. split;[exact pin'|]. split.
  - split;[|exact owned']. split;[exact rep'|]. split.
    + intros _. destruct (read mode) as (rh & wq & ui & wb & copy).
      exact (conj (GzGetcAgainP.ag_rhinv0 g rh) (conj wq (conj ui (conj wb copy)))).
    + intros write. change (gz_mode g=GZ_WRITE) in write. unfold GZ_READ,GZ_WRITE in *;lia.
  - eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact full|].
    intros a hit. exact (PublicWriteFrameAU.w0_errx_fpA _ p g a (proj1 owned) hit).
Qed.
Lemma buffered_stores D T L R R' m now mf st st' d d' lb lib lib' fk ra sp tp fc fc' lo bound p g g' :
  pre D T L R m st d lb lib fk ra sp tp fc lo bound -> pin m tp -> handle m d lib p g ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m st' d' now lib' fc' bound R' -> handle now d' lib' p g' ->
  DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d -> DState.d_alloc_n d'=DState.d_alloc_n d ->
  0<D -> munch (GzipGetcBufferAU.stores p) now mf -> wmono image now mf -> mem_inv image mf ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m st' d' mf lib' fc' bound R'.
Proof.
  intros before pinned [[rep _] owned] after updated schedule cfg ticks deep writes wm inv.
  pose proof before as [(hp & _ & _ & _ & _ & sys & _ & _ & floor & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc). unfold ATOP_MIN in *.
  pose proof after as [(_ & _ & stack & _) _].
  destruct (GzipGetcBufferedFrameAU.block now d' lib' p g' updated) as (k & member & addr & size).
  assert (listed:In (GzCallAU.to_ablockS k) (blocks lb lib' fk)) by (apply in_or_app;left;apply in_map,in_or_app;now right).
  eapply (GzipErrorDeniedAU.stores_after resv D T L R R' m now mf st st' d d' lb lib lib' fk ra sp tp fc fc' lo bound (fp d lib p g)
    (GzipGetcBufferAU.stores p));try solve [eassumption|lia].
  - intros a touched. destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p g lib m a rep owned touched) as (b & inside & bounds).
    exists b;split;[apply in_or_app;now right|exact bounds].
  - unfold GzDpostSeqAU.gz_wfx_okA,GzipGetcBufferAU.stores. constructor;[|constructor;[|constructor]].
    all: right;split;[exists k;split;[exact listed|cbn;lia]|cbn;intros;left;lia].
  - eapply A_dkitF.stk_wmonoA;[exact stack| |exact wm].
    assert (AddrAUS.img_hi<0x200000000000) by (apply Z.ltb_lt;vm_compute;reflexivity);lia.
Qed.
End Refill.
