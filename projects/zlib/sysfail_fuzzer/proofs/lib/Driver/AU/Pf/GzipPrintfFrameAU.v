(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInterceptorPointerAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU GzCallInstSAU GzCallInstFkSAU
  GzFkwrInstAU GzFkwrInstSAU DAUSImg GzCallAU LocPin0SAU StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeSnp6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzPrintfFkAU GzipPrintShadowAU GzipRuntimePinAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module D := GzStackDepthsSA.
Module W := GzFkwrInstAU.
Module F := GzFkwrInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.

Section Frame.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation reserved := (fun l => H.aresv_ok l resv).
#[local] Abbreviation depths f := (f D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A
  D.GZERROR_STACK_SA D.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU D.ERRNO_STACK_SA
  D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA).

Theorem push : depths (GzPrintfFkAU.gzprintf_fk_pushA_stmt heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
    ArmStmtSAU.atraces_okA reserved).
Proof.
  exact (depths (GzPrintfFkAU.gzprintf_fk_pushA heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA
      C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
      ArmStmtSAU.atraces_okA reserved)
    (C.gzc_aheap_wrA AI) (C.gzc_rauxv_wrA AI) (C.gzc_sched_wrA AI) (C.gzc_sys_wrA AI)
    (C.gzc_errno_wrA AI) (C.gzc_rt_wrA AI) (C.gzc_glob_wrA AI) (C.gzc_stksh_wrA AI)
    (C.gzc_locale_wrA AI) C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA C.gzc_sys_nextA C.gzc_errno_nextA
    C.gzc_sys_pushA C.gzc_errno_pushA F.gzv_aheap_fkwr_SA (W.gzv_rauxv_fkwrA AI)
    (W.gzv_sched_fkwrA AI) (W.gzv_sys_fkwrA AI) (W.gzv_errno_fkwrA AI) (W.gzv_rt_fkwrA AI)
    (W.gzv_glob_fkwrA AI) (W.gzv_stksh_fkwrA AI) (W.gzv_locale_fkwrA AI) (H.AI_perm AI)).
Qed.

Theorem pop : depths (GzPrintfFkAU.gzprintf_fk_popA_stmt heap (C.gzc_apresA AI) C.gzc_sched_repA
    C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA reserved).
Proof.
  exact (depths (GzPrintfFkAU.gzprintf_fk_popA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA reserved (C.gzc_aclientA AI))
    (C.gzc_aheap_wrA AI) (C.gzc_stksh_wrA AI) C.gzc_sys_pre_lawA (W.gzv_rauxv_fkwrA AI)
    (W.gzv_sched_fkwrA AI) (W.gzv_sys_fkwrA AI) (W.gzv_errno_fkwrA AI) (W.gzv_rt_fkwrA AI)
    (W.gzv_glob_fkwrA AI) (W.gzv_stksh_fkwrA AI) (H.AI_perm AI) (C.gzc_aheap_below_lawA AI)
    (C.gzc_apres_fkA AI) (C.gzc_apres_transA AI) (C.gzc_apres_listA AI) (C.gzc_apres_shiftA AI)
    (C.gzc_apres_wr_lawA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_stkshA AI)
    C.gzc_xsys_off_stkshA F.gzv_fflag_SA F.gzv_frel_SA (GzCallInstFkSAU.gzc_fk_disjA AI)).
Qed.

Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation tp := (Z_to_bv 64 C.gzc_RATPA).
Local Notation image := DAUSImg.psegsAUS.
Local Notation prefix := CalleeSnp6a.A6A_PFX.

Lemma pin_safe sp a : GzipRuntimePinAU.region loc tp a -> W.gzv_fk_safeA sp a.
Proof.
  intros [cells|[bound|slot]].
  - left. destruct cells as [tls|locale].
    + assert (bv_unsigned tp - 40 <= ABase.AIMG_HI) by (vm_compute; discriminate).
      lia.
    + pose proof AciLocaleSAU.locp_imgSAU. lia.
  - change (AsanEmbed.shad prefix <= a <= AsanEmbed.shad (prefix+8)) in bound.
    assert (AsanEmbed.shad (prefix+8) = AsanEmbed.shad prefix+1) as adjacent by reflexivity.
    assert (ends : a = AsanEmbed.shad prefix \/ a = AsanEmbed.shad (prefix+8)) by lia.
    right; right. destruct ends as [->| ->].
    + exists prefix. split; [left; split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity].
    + exists (prefix+8). split; [left; split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity].
  - left. unfold GzipInterceptorPointerAU.byte_at in slot. unfold ABase.AIMG_HI. lia.
Qed.

Lemma preserve_pin L R st blocks m m' lo sp windows :
    heap L R st blocks m -> ATOP + GzCallAU.GZA_PAGE <= lo ->
    GzPrintfFkAU.gz_fk_okA L lo sp windows ->
    Frame.munch windows m m' -> Frame.wmono image m m' ->
    GzipRuntimePinAU.pin image loc m tp -> GzipRuntimePinAU.pin image loc m' tp.
Proof.
  intros allocated lower ranges stores mapped pinned.
  pose proof (W.gzv_fk_magreeA AI L R st blocks m m' lo sp windows allocated lower ranges stores mapped) as same.
  apply GzipRuntimePinAU.make_pin.
  - eapply LocPin0SAU.gz_locale_pin0A_magree; [exact same| |exact (GzipRuntimePinAU.zero_pin _ _ _ _ pinned)].
    intros a cell. apply pin_safe. now left.
  - eapply Shadow.unpoisoned_agree; [exact (proj2 (proj2 pinned))|].
    intros a bound. change (GzipPrintShadowAU.prefix_byte a) in bound.
    exact (proj1 (same a (proj1 (GzipPrintShadowAU.prefix_bounds _ bound)) (pin_safe sp a (or_intror (or_introl bound))))).
  - unfold GzipInterceptorPointerAU.pointer.
    eapply DrvAgree.rw_cells_magree; [exact same|exact (proj2 (proj1 (proj2 pinned)))|].
    intros a inside. apply pin_safe. right;right. exact inside.
Qed.

Lemma allocate_pin L R st blocks m m' q :
    heap L R st blocks m -> ATOP + GzCallAU.GZA_PAGE <= q - FrameA.SM_STK ->
    MemRel.agree_out (FrameA.fake_out L ++ StackA.stk_out q FrameA.SM_STK) m m' ->
    StackA.stk_shz0 image m q FrameA.SM_STK -> StackA.stk_shz0 image m' q FrameA.SM_STK ->
    (forall a, m a <> None -> m' a <> None) ->
    GzipRuntimePinAU.pin image loc m tp -> GzipRuntimePinAU.pin image loc m' tp.
Proof.
  intros allocated floor untouched clear_before clear_after mapped pinned.
  assert (nonnegative : 0 <= q - FrameA.SM_STK).
  { pose proof (@ATOP_lo rc). unfold GzCallAU.GZA_PAGE in floor. lia. }
  pose proof (GzPrintfFkAU.sm_munchA L m m' q nonnegative untouched clear_before clear_after) as stores.
  eapply (preserve_pin L R st blocks m m' (q - FrameA.SM_STK) q); [exact allocated|exact floor| |exact stores| |exact pinned].
  - unfold GzPrintfFkAU.gz_fk_okA. constructor; [right;left;split;reflexivity|].
    constructor; [right;right;split;reflexivity|]. constructor; [left;split;reflexivity|constructor].
  - exact (GzPrintfFkAU.wmono_of_mappedA _ _ mapped).
Qed.
End Frame.
