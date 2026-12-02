(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSetparamsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AddrAUS GzSetparamsSAU
  GzCallInstSAU PinnedWriteAU GzRepsCAU GzEntryKitAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU GzSlotLeafSA GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterHandleAU CharCallStateAU GzipRuntimePinAU.
Import ListNotations.
Local Open Scope Z_scope.
Module S := GzSetparamsSAU.
Module G := GzCallInstSAU.
Module Rep := GzRepsCAU.

#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Notation pc offset := (wz (addr! (AddrAUS.f_gzsetparams + offset + 8))).

Section Return.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Variables depth ticks:Z.
  Hypothesis depth8:depth mod 8=0.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation aheap := (G.gzc_AHEAPA AI).
  #[local] Abbreviation reserve := (fun L => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L resv).
  #[local] Abbreviation pre := (S.cpreA aheap G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA G.gzc_errno_preA
    G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA reserve depth ticks).
  #[local] Abbreviation shared f := (f aheap (G.gzc_apresA AI) G.gzc_sched_repA G.gzc_sched_fpA
    G.gzc_rauxv_okA G.gzc_sys_cellsA G.gzc_errno_addrA G.gzc_sys_fpA G.gzc_rt_cellsA G.gzc_glob_shzA).
  #[local] Abbreviation bmap d blocks := (LibBlkMapA.bmapA (DState.d_blocks d) blocks).
  #[local] Abbreviation window d blocks p g := (GzStateBlkA.gzfpA (bmap d blocks) p g).
  #[local] Abbreviation handle := (PinnedWriteAU.gz_whandleAU Rep.gz_defrepCA Rep.gz_infrepCA).
  #[local] Abbreviation pin := (GzipRuntimePinAU.pin segs AciLocaleSAU.LOCP_SAU).
  #[local] Abbreviation next budget := (S.cpreA aheap G.gzc_sched_repA G.gzc_rauxv_okA G.gzc_sys_preA
    G.gzc_errno_preA G.gzc_errno_addrA G.gzc_RATPA G.gzc_rt_cellsA G.gzc_glob_shzA ArmStmtSAU.atraces_okA reserve depth budget).
  #[local] Abbreviation owned LB bs X := (forall a,X a -> exists k,In k (LB++bs) /\
    LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k).

  Lemma owns LB bs d p g m :
    handle m d bs p g -> owned LB bs (window d bs p g).
  Proof.
    intros (_ & rep & _ & _ & heap) a touched.
    destruct (WriterHandleAU.hnd_fp_blkA Rep.gz_defrepCA Rep.gz_infrepCA _ p g bs m a rep heap touched)
      as (k & hin & inside). exists k. split;[apply in_or_app;auto|exact inside].
  Qed.

  Lemma current remaining L R Rx m mx st sx d dx LB bs bsx FK ra sp tp fc fx lo B p g :
    pre L R m st d LB bs FK ra sp tp fc lo B -> pin m tp -> handle m d bs p g ->
    shared S.cpostA depth sp tp L R LB bs FK (window d bs p g) lo m sx dx mx bsx fx B Rx ->
    DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d ->
    DState.d_alloc_n d<=DState.d_alloc_n dx<=DState.d_alloc_n d+ticks-remaining -> 0<depth ->
    next remaining L Rx mx sx dx LB bsx FK ra sp tp fx lo B /\ pin mx tp.
  Proof.
    intros entry pinned live call sc cfg clock dep.
    pose proof entry as [_ (_ & align & even & _ & _ & _ & _ & _ & budget & _)].
    assert (aligned:(bv_unsigned sp-depth) mod 8=0) by (rewrite Zminus_mod,depth8; replace (bv_unsigned sp mod 8) with 0 by (Z.div_mod_to_equations;lia);reflexivity).
    destruct (CharCallStateAU.next resv depth ticks depth remaining L R Rx m st d LB bs FK ra ra sp tp fc lo B p g sx dx mx bsx fx
      entry pinned live ltac:(lia) aligned even call sc cfg ltac:(lia) ltac:(lia)) as (ready & pinx & _).
    auto.
  Qed.

  Lemma nested inner remaining L R Rx m mx st sx d dx LB bs bsx FK ra sp tp fc fx lo B p g cells :
    pre L R m st d LB bs FK ra sp tp fc lo B -> pin m tp -> handle m d bs p g ->
    shared S.cpostA inner (wz (bv_unsigned sp-80)) tp L R LB bs FK (window d bs p g) lo m sx dx mx bsx fx B Rx ->
    0<inner -> inner mod 8=0 -> 80+inner<=depth ->
    rw_cells segs m (bv_unsigned sp-80) cells -> Z.of_nat (cells_size cells)=80 ->
    DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d ->
    DState.d_alloc_n d<=DState.d_alloc_n dx<=DState.d_alloc_n d+ticks-remaining ->
    shared S.cpostA depth sp tp L R LB bs FK (window d bs p g) lo m sx dx mx bsx fx B Rx /\
    next remaining L Rx mx sx dx LB bsx FK ra sp tp fx lo B /\ pin mx tp /\ rw_cells segs mx (bv_unsigned sp-80) cells.
  Proof.
    intros entry pinned live called pos aligned fit saved len sc cfg clock.
    destruct (GzipErrorDeniedAU.caller_return resv depth ticks 80 inner L R Rx m mx st sx d dx LB bs bsx FK
      ra sp tp fc fx lo B _ cells pos aligned ltac:(lia) eq_refl fit entry called (owns LB bs d p g m live) saved len)
      as (outer & kept).
    destruct (current remaining L R Rx m mx st sx d dx LB bs bsx FK ra sp tp fc fx lo B p g
      entry pinned live outer sc cfg clock ltac:(lia)) as (resume & pinx).
    exact (conj outer (conj resume (conj pinx kept))).
  Qed.
End Return.
