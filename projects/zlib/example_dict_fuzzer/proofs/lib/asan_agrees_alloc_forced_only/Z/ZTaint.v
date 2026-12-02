(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateInitLib RefDeflSafeI1 RefDeflSafeI5b RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel DeflateTaintCall DeflateTaintCore DeflateTaintInit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateState Inflate HarnessSmall ZApiInst.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition dinit_cs : cstrm := cs_init (zc_none zstrm0).

Definition dinit_of (g : N -> Z -> Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (g 0%N) (g 1%N) (g 2%N) (g 3%N) (g 4%N) dinit_cs 1 15 8 6 0 8.

Definition dinit_zr : ZRet := zret_of_cs (ds_strm (dinit_of (fun _ => g0))) Z_OK.

Lemma hs_dpure_eq : @HarnessSmall.dpure = @DeflateSafe.dpure. Proof. reflexivity. Qed.
Lemma hs_dhooks_eq : HarnessSmall.dhooks = DeflateSafe.dhooks. Proof. reflexivity. Qed.

Definition DREL (s_a : deflate_state) (x : dstream) : Prop :=
  exists CF : dcfg, @dcfg_ok CF /\ @DCALL CF s_a (dz_s x).

Definition HUFF_RLE_REL : Prop :=
  (forall (CF : dcfg) (OK : @dcfg_ok CF) c0, @DEFLATE_HUFF_REL CF c0) /\ (forall (CF : dcfg) (OK : @dcfg_ok CF) c0, @DEFLATE_RLE_REL CF c0).

Lemma dinit_cs_ok : 0 <= cs_avail_in dinit_cs /\ 0 <= cs_avail_out dinit_cs.
Proof. split; vm_compute; discriminate. Qed.

Definition cfg_small : dcfg := dcfg_of 15 15.

Theorem DREL_step : HUFF_RLE_REL -> forall s_a x zc flush, DREL s_a x -> dcall_wf zc -> flush = Z_NO_FLUSH \/ flush = Z_FINISH ->
  snd (deflate_m s_a zc flush) = snd (deflate_m (dz_s x) zc flush)
  /\ DREL (fst (deflate_m s_a zc flush)) (mkDZ (fst (deflate_m (dz_s x) zc flush)) (zr_strm (snd (deflate_m (dz_s x) zc flush)))).
Proof.
  intros [HH HR] s_a x zc flush (CF & OK & R) Hz Hf.
  destruct (@deflate_m_rel CF OK (HH CF OK) (HR CF OK) s_a (dz_s x) zc flush R Hz Hf) as [E R'].
  split; [exact E|]. exists CF. split; [exact OK | exact R'].
Qed.

Theorem DREL_facts : forall s_a x, DREL s_a x ->
  dreach s_a /\ DD s_a /\ (exists CF : dcfg, @dcfg_ok CF /\ @INV CF s_a /\ @INV CF (dz_s x)) /\ clean s_a = clean (dz_s x).
Proof.
  intros s_a x (CF & OK & Q & I1 & I2 & R1 & _). split; [exact R1|]. split; [exact (dreach_DD _ R1)|].
  split; [exists CF; split; [exact OK | split; [exact I1 | exact I2]] | exact (DQ_clean _ _ Q)].
Qed.

Theorem DREL_dreach2 : forall s_a x, DREL s_a x -> dreach (dz_s x).
Proof. intros s_a x (CF & OK & _ & _ & _ & _ & R2). exact R2. Qed.
