(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA StackA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallAU GzCallInstSAU GzDpostSeqAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookAvailEntryAU GzipAvailStartAU GzipLookAvailInvokeAU LookExistingAU GzipReadModeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0InstSAU ShadowA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module W := GzReadSAUW2.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation ticks := GzReadP.GZAVAIL_TICKS_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.

Local Notation frame_size:=GzipLookAvailInvokeAU.frame_size.
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookHeaderAU GzipLookCopyDataAU GzipLookCopyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyRepresentationAU
  GzipLookCopyPostAU GzipLookCopyEffectAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyServiceAU.
Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookAvailReturnAU GzipLookReturnedAU Gz_initKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.

Theorem finish_budget {Context:Type} (resource:(word->option byte)->Context->Prop)
    (local:LazyCallRegion.local_to image GzipGetsNativeFetchAU.destination resource) (ghost:Context)
    D T L R m st d lb lib fk ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx last :
  frame_size+4096<=D -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  gz_have h=0 -> gz_blks h=gz_blks g -> gz_pos h+gz_skip h+gz_avail_in h<=GZ_OFF_MAX ->
  GzReadRun.gz_msgok h -> GzReadRun.gz_rdWB h ->
  GzipLookCopyServiceAU.copied resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx last ->
  GzipLookAvailReturnAU.returned resource ghost D L R m d lb lib fk ra sp gp tp lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       0 (GzipLookCopyModel.state h) dx sx Rx last /\ GzReadRun.gz_msgok (GzipLookCopyModel.state h) /\ GzReadRun.gz_rdWB (GzipLookCopyModel.state h).
Proof.
  intros depth pre0 have0 names limit msg wb
    (mx & libx & src & dst & oldptr & old & fr' & fc' & prior & kept & live & repr & map & held & extent & data &
     u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mf & -> & have & cursor & how & count & bytes & suffix & writes & mono & valid & stack).
  set (top:=bv_unsigned sp) in *. set (q:=top-frame_size) in *.
  pose proof pre0 as [(_ & _ & _ & _ & _ & sys & _ & _ & page & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & bottom);fold top in bottom. change (ATOP+4096<=lo) in page.
  pose proof (proj1 prior) as (_ & _ & _ & _ & hp & _). pose proof repr as [[physical rh] (wq & ui & _)].
  pose proof (GzipLookCopyDataAU.size_positive _ _ _ _ _ _ _ _ _ data) as size.
  destruct (GzipLookCopyEffectAU.cover L Rx mx mf (ModelA.psa_m sx) (DState.d_blocks dx) lb libx fk (table d lib) p g h q top src dst oldptr _ old
    hp physical rh map names data ltac:(unfold q,frame_size;lia) ltac:(unfold q,frame_size in *;lia) writes mono) as (areas & same).
  pose proof (GzipLookCopyRepresentationAU.rebuild L Rx mx mf (ModelA.psa_m sx) (DState.d_blocks dx) lb libx fk p h q src dst oldptr old
       hp physical live rh have0 limit ltac:(unfold q,frame_size in *;lia) extent data writes mono have cursor how count bytes suffix) as result.
  destruct (GzipLookCopyModel.invariants h rh (proj1 size) wq ui msg wb) as (rhinv & wq' & ui' & msg' & wb' & ids).
  assert (finished:post D sp tp L R lb lib fk (window d lib p g) lo m sx dx mf libx fc' B Rx).
  { eapply GzipLookCopyPostAU.advance with (resv:=resv)(low:=q-4096);[exact pre0|exact prior|unfold q,frame_size in *;lia|exact writes|exact mono|exact valid|exact stack|].
    eapply Forall_impl;[|exact areas]. intros iv [here|[member allowed]];[now left|right;split;[exact member|intros a band;left;now apply allowed]]. }
  split;[|exact (conj msg' wb')]. unfold top;rewrite Z_to_bv_bv_unsigned;do 18 eexists;split;[reflexivity|].
  split;[exact finished|]. split;[exact kept|]. split;[unfold GzStateBlkA.gz_in_heapA;rewrite ids;exact live|].
  split;[exact (conj (conj (Gz_initKitSAU.native_rep gd gi mf (table dx libx) p (GzipLookCopyModel.state h) result) rhinv) (conj wq' (conj ui' (fun _=>eq_refl))))|].
  split;[intros id old_id present;apply map;[exact old_id|now rewrite <-ids]|exact (local mx mf ghost same held)].
Qed.
End Caller.
