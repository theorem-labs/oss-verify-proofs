(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateInitLib RefDeflSafeI1 RefDeflSafeI5b RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel DeflateTaintCall DeflateTaintCore DeflateTaintInit DeflateTaintHuff DeflateTaintRle DeflateTaintDict.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst ZTaint HarnessDict ZApiInstD ZTaintD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition dcfgD (p : Z) : dcfg := dcfg_of (dwbits p) (dmem p + 7).

Lemma dcfgD_ok : forall p, 0 <= p < 256 -> @dcfg_ok (dcfgD p).
Proof. intros p Hp. pose proof (dparams_range p Hp) as (W & M & _). apply dcfg_of_ok; lia. Qed.

Lemma DCALL_initD : forall G G' p, 0 <= p < 256 -> @DCALL (dcfgD p) (dinitD_of G p) (dinitD_of G' p).
Proof.
  intros G G' p Hp. destruct dinit_cs_ok as [Hai Hao]. pose proof (dparams_range p Hp) as (W & M & L & S).
  assert (Hlv : 0 <= dlevel p <= 9) by lia. assert (Hml : 1 <= dmem p <= 9) by lia.
  unfold dinitD_of. split; [|split; [|split; [|split]]].
  - exact (dFg_DQ 0%N 1%N 2%N 3%N 4%N dinit_cs (dlevel p) (dwbits p) (dmem p) (dstrat p)
             (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) (G' 0%N) (G' 1%N) (G' 2%N) (G' 3%N) (G' 4%N)).
  - exact (dFg_INV 0%N 1%N 2%N 3%N 4%N dinit_cs (dlevel p) (dwbits p) (dmem p) (dstrat p) Hlv Hai Hao W Hml S (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N)).
  - exact (dFg_INV 0%N 1%N 2%N 3%N 4%N dinit_cs (dlevel p) (dwbits p) (dmem p) (dstrat p) Hlv Hai Hao W Hml S (G' 0%N) (G' 1%N) (G' 2%N) (G' 3%N) (G' 4%N)).
  - exact (dinitD_dreach G p Hp).
  - exact (dinitD_dreach G' p Hp).
Qed.

Theorem DREL_initD : forall G p, 0 <= p < 256 -> DREL (dinitD_of G p) (zdd_init p).
Proof.
  intros G p Hp. unfold DREL, zdd_init. cbn [dz_s]. rewrite (dsD_of p Hp).
  exists (dcfgD p). split; [exact (dcfgD_ok p Hp) | apply DCALL_initD; exact Hp].
Qed.

Theorem huff_rle_rel : HUFF_RLE_REL.
Proof. split; intros CF OK c0; [exact (@deflate_huff_rel CF OK c0) | exact (@deflate_rle_rel CF OK c0)]. Qed.

Theorem DREL_stepD : forall s_a x zc flush, DREL s_a x -> dcall_wf zc -> flush = Z_NO_FLUSH \/ flush = Z_FINISH ->
  snd (deflate_m s_a zc flush) = snd (deflate_m (dz_s x) zc flush)
  /\ DREL (fst (deflate_m s_a zc flush)) (mkDZ (fst (deflate_m (dz_s x) zc flush)) (zr_strm (snd (deflate_m (dz_s x) zc flush)))).
Proof. exact (DREL_step huff_rle_rel). Qed.

Theorem DREL_zdd : forall s_a inp x aout flush, DREL s_a x -> dcall_wf (mkZCall inp aout (dz_z x)) -> flush = Z_NO_FLUSH \/ flush = Z_FINISH ->
  let r_a := deflate_m s_a (mkZCall inp aout (dz_z x)) flush in
  let '(x', consumed, bs, rc) := zdd_deflate inp x aout flush in
  DREL (fst r_a) x' /\ zr_strm (snd r_a) = dz_z x'
  /\ consumed = zr_consumed (snd r_a) /\ bs = zr_output (snd r_a) /\ rc = zr_rc (snd r_a).
Proof.
  intros s_a inp x aout flush R Hz Hf. cbv zeta.
  destruct (DREL_stepD s_a x (mkZCall inp aout (dz_z x)) flush R Hz Hf) as [E R'].
  unfold zdd_deflate. rewrite E.
  destruct (deflate_m (dz_s x) (mkZCall inp aout (dz_z x)) flush) as [s' zr]. cbn [fst snd] in *.
  split; [exact R'|]. repeat split; reflexivity.
Qed.

Theorem DREL_factsD : forall s_a x, DREL s_a x ->
  dreach s_a /\ DD s_a /\ (exists CF : dcfg, @dcfg_ok CF /\ @INV CF s_a /\ @INV CF (dz_s x)) /\ clean s_a = clean (dz_s x).
Proof. exact DREL_facts. Qed.

Theorem DREL_cleanD : forall s_a x (f : deflate_state -> Z), DREL s_a x -> (forall s, f (clean s) = f s) -> f s_a = f (dz_s x).
Proof. intros s_a x f R Hf. destruct (DREL_facts s_a x R) as (_ & _ & _ & E). exact (clean_eq_field f _ _ E Hf). Qed.

Theorem DREL_setdictD : forall s_a x dict,
  DREL s_a x -> ds_level (dz_s x) <> 0 -> zstrm_okP (dz_z x) -> bytes_okP dict -> zlength dict < 256 ->
  let r_a := deflateSetDictionary_m s_a (zc_none (dz_z x)) dict in
  let '(x', rc) := zdd_setdict x dict in
  DREL (fst r_a) x' /\ zr_strm (snd r_a) = dz_z x' /\ zr_rc (snd r_a) = rc.
Proof.
  intros s_a x dict (CF & OK & D) Hlv Hz Hb Hlen. cbv zeta.
  assert (Hlv' : ds_level s_a <> 0).
  { rewrite (clean_eq_field ds_level _ _ (DCALL_clean _ _ D) ltac:(intros; reflexivity)). exact Hlv. }
  destruct (@setdict_rel CF OK s_a (dz_s x) (zc_none (dz_z x)) dict D Hlv' Hz ltac:(cbn; lia) Hb Hlen) as [E D'].
  unfold zdd_setdict. destruct (deflateSetDictionary_m (dz_s x) (zc_none (dz_z x)) dict) as [s' zr]. cbn [fst snd] in *.
  rewrite E. split; [| split; reflexivity]. exists CF. split; [exact OK | exact D'].
Qed.

