(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateInitLib RefDeflateRel RefDeflSafeI1 RefDeflSafeI5b RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel DeflateTaintCall DeflateTaintCore DeflateTaintInit DeflateTaintFF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState Inflate HarnessSmall ZApiInst ZTaint HarnessCompress ZApiInstC ZTaintC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Theorem DREL_step3 : forall s_a x zc flush, DREL s_a x -> dcall_wf zc ->
  flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_FULL_FLUSH ->
  snd (deflate_m s_a zc flush) = snd (deflate_m (dz_s x) zc flush)
  /\ DREL (fst (deflate_m s_a zc flush)) (mkDZ (fst (deflate_m (dz_s x) zc flush)) (zr_strm (snd (deflate_m (dz_s x) zc flush)))).
Proof. intros s_a x zc flush R Hz Hf. exact (deflate_m_rel3 s_a (dz_s x) zc flush R Hz Hf). Qed.

Theorem DREL_zdc3 : forall s_a inp x aout flush, DREL s_a x -> dcall_wf (mkZCall inp aout (dz_z x)) ->
  flush = Z_NO_FLUSH \/ flush = Z_FINISH \/ flush = Z_FULL_FLUSH ->
  let r_a := deflate_m s_a (mkZCall inp aout (dz_z x)) flush in
  let '(x', consumed, bs, rc) := zdc_deflate inp x aout flush in
  DREL (fst r_a) x' /\ zr_strm (snd r_a) = dz_z x'
  /\ consumed = zr_consumed (snd r_a) /\ bs = zr_output (snd r_a) /\ rc = zr_rc (snd r_a).
Proof.
  intros s_a inp x aout flush R Hz Hf. cbv zeta.
  destruct (DREL_step3 s_a x (mkZCall inp aout (dz_z x)) flush R Hz Hf) as [E R'].
  unfold zdc_deflate. rewrite E.
  destruct (deflate_m (dz_s x) (mkZCall inp aout (dz_z x)) flush) as [s' zr]. cbn [fst snd] in *.
  split; [exact R'|]. repeat split; reflexivity.
Qed.
