(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU LayoutA RTlsA StdioFilesA SAUSpFrame ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA KeepDefsSAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU GzipPrintfPreservationAU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma after_query {rc:runConstT} F FB off m mx R d s c :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> 0<=off ->
  munch [(FB+off,FB+(off+4));(shadow_of FB+off/8,shadow_of FB+(off/8+1));(ac_s1 F-16,ac_s1 F)] m mx ->
  KeepDefsSAU.astr_okSAU m ->
  MemInvAc LibRepFullA.librepFullA LibRepA.hpA AInstanceFSAU.AI_SA (arm_ctxA F FB) R d s mx c ->
  MemInvAc DriverAstrRepAU.rep LibRepA.hpA AInstanceFSAU.AI_SA (arm_ctxA F FB) R d s mx c.
Proof.
  intros ok stack block offset writes retained state. apply DriverAstrRepAU.cells. split;[exact state|].
  eapply GzipPrintfPreservationAU.after_query_slot;[exact ok|exact stack|exact block|exact offset| |exact writes|exact retained].
  destruct state as (arena & library & errno & opened). unfold A_minvA.MemInvAo in opened. tauto.
Qed.
