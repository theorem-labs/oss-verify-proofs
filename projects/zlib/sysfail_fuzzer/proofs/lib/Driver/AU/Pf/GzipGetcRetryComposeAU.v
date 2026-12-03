(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS GzBoundS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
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
Module Contracts := GzReadSAUW2.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharPrivateFrameAU WriterHandleAU GzipPrintfNestedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstFkSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface FsKit ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
Module Private := CharPrivateFrameAU.
Local Notation sh := ShadowA.shadow_of.
Local Notation marker z := (C1 (Z_to_bv 8 z)).
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzDpostSeqAU GzOpenSAU GzKeepTransAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzFpKeepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma error_footprint L R now st d d' lb lib lib' fk p g :
  LibBlkMapA.lbl_relA (DState.d_blocks d) lib -> LibBlkMapA.lbl_relA (DState.d_blocks d') lib' ->
  heap L R st (blocks lb lib' fk) now -> GzStateBlkA.gz_in_heapA (table d lib) g lib ->
  GzCallAU.gz_lkeepA d d' lib lib' -> GzOpenSAU.gz_error_lookup_keepA g d d' ->
  forall a,fp d' lib' p (gz_error_m g 0 None None) a -> fp d lib p g a.
Proof.
  intros relation relation' hp (ids & member & pointers) keep lookup a [window|(b & k' & kept & foreign & mapped & hit)];[now left|right].
  destruct (GzFpKeepP.err0_blks g None b (proj1 (stdpp.base.NoDup_ListNoDup _) ids) kept) as (original & distinct).
  destruct (member b original) as (k & map & live).
  pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ relation map) as entry. pose proof (lookup b _ entry distinct) as entry'.
  pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ relation' mapped) as found. rewrite entry' in found.
  assert (eqp:fst (fst k)=fst (fst k')) by congruence.
  assert (eqk:k=k').
  { eapply (C.gzc_aheap_id_eqA AI L R st (blocks lb lib' fk) now);[exact hp| | |exact eqp].
    - apply in_or_app;left;apply in_map,in_or_app;right. exact (keep b _ k entry entry' map).
    - apply in_or_app;left;apply in_map,in_or_app;right. eapply LibBlkMapA.bmapA_In;exact mapped. }
  subst k'. exists b,k. exact (conj original (conj foreign (conj map hit))).
Qed.
Lemma compose_for D T L R R1 R2 m m1 m2 st st1 st2 d d1 d2 lb lib lib1 lib2 fk ra sp tp fc fc1 fc2 lo bound p g (region:Z->Prop) :
  pre D T L R m st d lb lib fk ra sp tp fc lo bound -> handle m d lib p g ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m st1 d1 m1 lib1 fc1 bound R1 ->
  GzCallAU.gz_lkeepA d d1 lib lib1 -> GzOpenSAU.gz_error_lookup_keepA g d d1 ->
  DState.d_alloc_n d1=DState.d_alloc_n d ->
  post D sp tp L R1 lb lib1 fk (fun a=>fp d1 lib1 p (gz_error_m g 0 None None) a \/ region a)
    lo m1 st2 d2 m2 lib2 fc2 bound R2 -> GzCallAU.gz_lkeepA d1 d2 lib1 lib2 ->
  (forall x e,ZHooksD.blk_lookup x (DState.d_blocks d2)=Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d1)=Some e \/ DState.d_alloc_n d1<=Z.of_N x) ->
  post D sp tp L R lb lib fk (fun a=>fp d lib p g a \/ region a) lo m st2 d2 m2 lib2 fc2 bound R2 /\
  GzCallAU.gz_lkeepA d d2 lib lib2.
Proof.
  intros before hand first keep1 lookup tick second keep2 fresh.
  pose proof before as [(_ & relation & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  pose proof first as [(_ & _ & _ & _ & hp & relation' & _) _].
  split.
  - eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA| |].
    + eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact first|exact second].
    + intros a [error|[read|buf]];[now left|left|now right].
      exact (error_footprint L R1 m1 (ModelA.psa_m st1) d d1 lb lib lib1 fk p g relation relation' hp (proj2 hand) keep1 lookup a read).
  - eapply (GzKeepTransAU.gz_lkeep_transA heap (C.gzc_aheap_id_eqA AI) d d1 d2 lib lib1 lib2 lb fk L R1 (ModelA.psa_m st1) m1);
      try eassumption.
    intros x e old later. destruct (fresh x e later) as [kept|high];[exact kept|].
    pose proof (GzLiftSeqP.gzl_lookup_in x (DState.d_blocks d) e old) as listed.
    destruct ids as (range & _). rewrite Forall_forall in range. specialize (range _ listed). cbn [fst] in range;lia.
Qed.
Lemma compose D T L R R1 R2 m m1 m2 st st1 st2 d d1 d2 lb lib lib1 lib2 fk ra sp tp fc fc1 fc2 lo bound p g dest :
  pre D T L R m st d lb lib fk ra sp tp fc lo bound -> handle m d lib p g ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m st1 d1 m1 lib1 fc1 bound R1 ->
  GzCallAU.gz_lkeepA d d1 lib lib1 -> GzOpenSAU.gz_error_lookup_keepA g d d1 ->
  DState.d_alloc_n d1=DState.d_alloc_n d ->
  post D sp tp L R1 lb lib1 fk (fun a=>fp d1 lib1 p (gz_error_m g 0 None None) a \/ GzReadP.in_buf dest 1 a)
    lo m1 st2 d2 m2 lib2 fc2 bound R2 -> GzCallAU.gz_lkeepA d1 d2 lib1 lib2 ->
  (forall x e,ZHooksD.blk_lookup x (DState.d_blocks d2)=Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d1)=Some e \/ DState.d_alloc_n d1<=Z.of_N x) ->
  post D sp tp L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.in_buf dest 1 a) lo m st2 d2 m2 lib2 fc2 bound R2 /\
  GzCallAU.gz_lkeepA d d2 lib lib2.
Proof. apply compose_for. Qed.
End Frame.
