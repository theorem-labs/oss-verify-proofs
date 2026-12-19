(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.HeapIface S8.HeapIfaceA S8.HeapIfaceAEx S8.HeapIfaceANull S9.IcptIfaceAB0 S8.LibIface S8.LibIfaceAB S8.ArtRuns S8.ArtBridge S9.EbrInv S9.EbrFsInv S9.EbrHandoffRi S9.EbrIfaceInst S9.EbrIfaceInstFree S9.EbrIfaceLayout
  S9.EbrWrapSmallocI S9.EbrIcptInst S9.Eb0DefsK S9.Eb0Drv_defs S9.Eb0DrvLib S9.Eb0DrvRead S9.ErbMainPhaseA.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.HeapIfaceAEx S8.StrictOfB S9.EbrIfaceInstAnn S9.ErbInstA S8.L5Defs S9.PeSpecsAb S9.EbrIfaceLayoutPM S9.PeBCxa.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem as0_ext_ok_pma : forall scfg BUDGET, sc_alloc scfg = false -> ext_ok_stmt scfg art_L PMB.EXT BUDGET.
Proof.
  intros scfg BUDGET Halloc.
  apply (as0_ext_ok scfg BUDGET PMB.EXT eq_refl eq_refl eq_refl eq_refl).
  intros MAPS0 RESV0 NOACC0 BASE rn BS ROK Htp Hkey Htsd Hloff.
  assert (SM : forall k, In k [0; 1; 2; 3; 5] -> astack_malloc_spec art_L (rn_ar rn) scfg (HIR BUDGET MAPS0 RESV0 NOACC0 BASE rn) k)
    by exact (art_inst_smalloc MAPS0 RESV0 NOACC0 BASE BUDGET rn scfg asegs_wx Htp).
  pose proof (art_inst_ok MAPS0 RESV0 NOACC0 BASE BUDGET rn scfg Halloc asegs_wx BS Htp Hkey Htsd Hloff
                (art_inst_free MAPS0 RESV0 NOACC0 BASE BUDGET rn scfg Halloc asegs_wx BS Htp) SM) as OKR.
  exact (@PMBCXA.cxa_atexit_ok (MkScfgP scfg) art_L (rn_ar rn) art_C (HIR BUDGET MAPS0 RESV0 NOACC0 BASE rn) art_pma_layout OKR
           (art_inst_frame_ctr MAPS0 RESV0 NOACC0 BASE BUDGET rn Htp Hkey Htsd Hloff)).
Qed.
