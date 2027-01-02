(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA GzCallInstSA GzStackDepthsSA GzCallInstFkSA
  GzFkwrInstA GzFkwrInstSA DASImg GzCallA LocPin0SA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeSnp6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface ABase AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzPrintfFkA GzipPrintShadowA GzipRuntimePinA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module D := GzStackDepthsSA.
Module W := GzFkwrInstA.
Module F := GzFkwrInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.

Section Frame.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation reserved := (fun l => H.aresv_ok l resv).
#[local] Abbreviation depths f := (f D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA D.TSWRITE_STACK_SA
  D.GZERROR_STACK_SA D.MEMSET_STACK_SA D.STRERR_STACK_SA D.ERRNO_STACK_SA
  D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA).

Theorem push : depths (GzPrintfFkA.gzprintf_fk_pushA_stmt heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
    ArmStmtSA.atraces_okA reserved).
Proof.
  exact (depths (GzPrintfFkA.gzprintf_fk_pushA heap C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA
      C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
      ArmStmtSA.atraces_okA reserved)
    (C.gzc_aheap_wrA AI) (C.gzc_rauxv_wrA AI) (C.gzc_sched_wrA AI) (C.gzc_sys_wrA AI)
    (C.gzc_errno_wrA AI) (C.gzc_rt_wrA AI) (C.gzc_glob_wrA AI) (C.gzc_stksh_wrA AI)
    (C.gzc_locale_wrA AI) C.gzc_sys_pre_lawA C.gzc_errno_cell_lawA C.gzc_sys_nextA C.gzc_errno_nextA
    C.gzc_sys_pushA C.gzc_errno_pushA F.gzv_aheap_fkwr_SA (W.gzv_rauxv_fkwrA AI)
    (W.gzv_sched_fkwrA AI) (W.gzv_sys_fkwrA AI) (W.gzv_errno_fkwrA AI) (W.gzv_rt_fkwrA AI)
    (W.gzv_glob_fkwrA AI) (W.gzv_stksh_fkwrA AI) (W.gzv_locale_fkwrA AI) (H.AI_perm AI)).
Qed.

Theorem pop : depths (GzPrintfFkA.gzprintf_fk_popA_stmt heap (C.gzc_apresA AI) C.gzc_sched_repA
    C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA reserved).
Proof.
  exact (depths (GzPrintfFkA.gzprintf_fk_popA heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA reserved (C.gzc_aclientA AI))
    (C.gzc_aheap_wrA AI) (C.gzc_stksh_wrA AI) C.gzc_sys_pre_lawA (W.gzv_rauxv_fkwrA AI)
    (W.gzv_sched_fkwrA AI) (W.gzv_sys_fkwrA AI) (W.gzv_errno_fkwrA AI) (W.gzv_rt_fkwrA AI)
    (W.gzv_glob_fkwrA AI) (W.gzv_stksh_fkwrA AI) (H.AI_perm AI) (C.gzc_aheap_below_lawA AI)
    (C.gzc_apres_fkA AI) (C.gzc_apres_transA AI) (C.gzc_apres_listA AI) (C.gzc_apres_shiftA AI)
    (C.gzc_apres_wr_lawA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_stkshA AI)
    C.gzc_xsys_off_stkshA F.gzv_fflag_SA F.gzv_frel_SA (GzCallInstFkSA.gzc_fk_disjA AI)).
Qed.

Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation tp := (Z_to_bv 64 C.gzc_RATPA).
Local Notation image := DASImg.psegsAS.
Local Notation prefix := CalleeSnp6a.A6A_PFX.

Lemma pin_safe sp a : GzipRuntimePinA.region loc tp a -> W.gzv_fk_safeA sp a.
Proof.
  intros [cells|bound].
  - left. destruct cells as [tls|locale].
    + assert (bv_unsigned tp - 40 <= ABase.AIMG_HI) by (vm_compute; discriminate).
      lia.
    + pose proof AciLocaleSA.locp_imgSA. lia.
  - change (AsanEmbed.shad prefix <= a <= AsanEmbed.shad (prefix+8)) in bound.
    assert (AsanEmbed.shad (prefix+8) = AsanEmbed.shad prefix+1) as adjacent by reflexivity.
    assert (ends : a = AsanEmbed.shad prefix \/ a = AsanEmbed.shad (prefix+8)) by lia.
    right; right. destruct ends as [->| ->].
    + exists prefix. split; [left; split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity].
    + exists (prefix+8). split; [left; split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity|reflexivity].
Qed.

Lemma preserve_pin L R st blocks m m' lo sp windows :
    heap L R st blocks m -> ATOP + GzCallA.GZA_PAGE <= lo ->
    GzPrintfFkA.gz_fk_okA L lo sp windows ->
    Frame.munch windows m m' -> Frame.wmono image m m' ->
    GzipRuntimePinA.pin image loc m tp -> GzipRuntimePinA.pin image loc m' tp.
Proof.
  intros allocated lower ranges stores mapped pinned.
  pose proof (W.gzv_fk_magreeA AI L R st blocks m m' lo sp windows allocated lower ranges stores mapped) as same.
  apply GzipRuntimePinA.make_pin.
  - eapply LocPin0SA.gz_locale_pin0A_magree; [exact same| |exact (GzipRuntimePinA.zero_pin _ _ _ _ pinned)].
    intros a cell. apply pin_safe. now left.
  - eapply Shadow.unpoisoned_agree; [exact (proj2 (proj2 pinned))|].
    intros a bound. change (GzipPrintShadowA.prefix_byte a) in bound.
    exact (proj1 (same a (proj1 (GzipPrintShadowA.prefix_bounds _ bound)) (pin_safe sp a (or_intror bound)))).
Qed.

Lemma allocate_pin L R st blocks m m' q :
    heap L R st blocks m -> ATOP + GzCallA.GZA_PAGE <= q - FrameA.SM_STK ->
    MemRel.agree_out (FrameA.fake_out L ++ StackA.stk_out q FrameA.SM_STK) m m' ->
    StackA.stk_shz0 image m q FrameA.SM_STK -> StackA.stk_shz0 image m' q FrameA.SM_STK ->
    (forall a, m a <> None -> m' a <> None) ->
    GzipRuntimePinA.pin image loc m tp -> GzipRuntimePinA.pin image loc m' tp.
Proof.
  intros allocated floor untouched clear_before clear_after mapped pinned.
  assert (nonnegative : 0 <= q - FrameA.SM_STK).
  { pose proof (@ATOP_lo rc). unfold GzCallA.GZA_PAGE in floor. lia. }
  pose proof (GzPrintfFkA.sm_munchA L m m' q nonnegative untouched clear_before clear_after) as stores.
  eapply (preserve_pin L R st blocks m m' (q - FrameA.SM_STK) q); [exact allocated|exact floor| |exact stores| |exact pinned].
  - unfold GzPrintfFkA.gz_fk_okA. constructor; [right;left;split;reflexivity|].
    constructor; [right;right;split;reflexivity|]. constructor; [left;split;reflexivity|constructor].
  - exact (GzPrintfFkA.wmono_of_mappedA _ _ mapped).
Qed.
End Frame.
