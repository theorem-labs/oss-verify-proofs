(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Cells Frame Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU_proof.
Import ListNotations.
Local Open Scope Z_scope.

Lemma append segs m mode i c (pre:list byte) old tail :
  mem_inv segs m -> u8arr segs m mode (pre++old::tail) ->
  i=Z.of_nat (length pre) -> 0<=c<256 ->
  let a:=mode+i in let bs:=le1 (Z_to_bv 64 c) in let m':=write_to_mem m (wa a) bs in
  store_ok segs m (wa a) 1=true /\ u8arr segs m' mode (pre++Z_to_bv 8 c::tail) /\
  munch [(a,a+1)] m m' /\ wmono segs m m' /\ mem_inv segs m'.
Proof.
  intros inv bytes offset val a data changed. unfold changed,data,a.
  assert (idx:0<=i<Z.of_nat (length (pre++old::tail))) by (rewrite length_app;cbn [length];lia).
  pose proof (u8arr_bound segs m mode _ bytes) as bound.
  pose proof (u8arr_store_ok segs m mode _ i (wa (mode+i)) bytes idx eq_refl) as ok.
  pose proof (u8arr_write segs m mode _ i (Z_to_bv 8 c) bytes idx) as wrote.
  replace (Z.to_nat i) with (length pre) in wrote by (rewrite offset,Nat2Z.id;reflexivity).
  rewrite build_mode_siteSU_proof.upd_mid in wrote.
  pose proof (build_mode_siteSU_proof.le1_byte _ val) as rep. rewrite unsigned_lit8 in rep by lia.
  rewrite rep. split;[exact ok|]. split;[exact wrote|].
  split;[eapply munch_write;[apply munch_refl| | |];cbn;lia|].
  split;[apply wmono_write,wmono_refl|eapply mem_inv_store;[exact inv|exact ok]].
Qed.
