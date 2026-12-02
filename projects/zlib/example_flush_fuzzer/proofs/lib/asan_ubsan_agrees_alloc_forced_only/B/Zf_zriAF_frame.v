(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState RefInflateSafeTY ZApiInst ZTaintI ZSyncRel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_kit Zlib_iface. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_irep. From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA Z_iimgA Z_zriAF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma zr_iAF_frame : forall (m m' : mem) S ch x, zr_iAF m S ch x ->
  agree_on (fun a => S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_live ch a) m m' -> zr_iAF m' S ch x.
Proof.
  intros m m' S ch x (L & sa & -> & <- & IQ & IR & TY & PT & BK) AG. exists L, sa.
  split; [reflexivity|]. split; [reflexivity|]. split; [| split; [exact IR| split; [exact TY| split; [exact PT| exact BK]]]].
  pose proof (ist_lay _ _ _ _ _ (proj2 IQ)) as LAY. pose proof (ilayA_ranges haII L sa LAY) as (Rs & RS & Rw).
  apply (IREPq_agree haII bsegs m m' L sa (iz_z x) IQ).
  - apply (iag_blocks_of_pw haII _ m m' L sa LAY AG). intros a Ha. right. exact (in_ichunks L sa a Ha).
  - apply (agree_iv_of_pw _ m m' _ _ AG); [lia| lia|]. intros a Ha. left. unfold ZS_PUB, ZS_SIZEOF. lia.
Qed.
