(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState Inftrees InflateFast InflateArms Inflate HarnessSmall ZApiInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZApiInstC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition zd_inp (d : list Z) (x : dstream) (ain : Z) : list Z := zfirstn ain (zskipn (zs_total_in (dz_z x)) d).

Lemma zd_deflate_zdc : forall d x ain aout flush,
  zd_deflate d x ain aout flush =
  let '(x', consumed, bs, rc) := ZApiInstC.zdc_deflate (zd_inp d x ain) x aout flush in
  (x', zlength (zd_inp d x ain) - consumed, aout - zlength bs, bs, rc).
Proof.
  intros d x ain aout flush. unfold zd_deflate, ZApiInstC.zdc_deflate, zd_zcall, zd_inp. cbn [zc_input].
  destruct (deflate_m (dz_s x) _ flush) as [s' zr]. reflexivity.
Qed.
