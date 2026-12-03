(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
Import ListNotations.
Local Open Scope Z_scope.

Lemma wr_of_mapped : forall (M : word -> option byte) a n, AddrAS.img_hi <= a -> a + n <= 2 ^ 64 -> 0 <= n ->
  mapped M a n -> wr_at psegsAS M a n.
Proof.
  intros M a n Ha Hn Hn0 Hm. split; [lia|]. split; [lia|]. intros i Hi.
  assert (U : bv_unsigned (wa (a + i)) = a + i) by (change (wa (a + i)) with (zw (a + i)); apply u_zw_small; lia).
  rewrite ref_wview_overlay by (rewrite U; lia). apply Hm. rewrite U. lia.
Qed.

Lemma stk_of_mapped : forall (M : word -> option byte) lo hi, AddrAS.img_hi <= lo -> hi <= 2 ^ 64 -> lo <= hi ->
  mapped M lo (hi - lo) -> stk psegsAS M lo hi.
Proof.
  intros M lo hi Hl Hh Hlh Hm. split; [lia|]. split; [lia|]. intros a Ha.
  assert (U : bv_unsigned (wa a) = a) by (change (wa a) with (zw a); apply u_zw_small; lia).
  assert (D : M (wa a) <> None) by (apply Hm; rewrite U; lia).
  split; [rewrite ref_wview_overlay by (rewrite U; lia); exact D|].
  rewrite ref_mrd_overlay by (rewrite U; lia). destruct (M (wa a)) as [b|] eqn:E; [exists b; reflexivity | contradiction].
Qed.

Lemma outside_decA : forall W x, outside W x \/ ~ outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [H|H]; destruct (Z_le_gt_dec lo x); destruct (Z_lt_ge_dec x hi);
    first [left; split; [lia | exact H] | right; intros (A & B); first [lia | exact (H B)]].
Qed.

Lemma agree_of_munch : forall W F (m m' : word -> option byte), munch W m m' ->
  (forall x, ~ outside W x -> in_franges F x) -> agree_out F m m'.
Proof.
  intros W F m m' Hm HF x Hx. destruct (outside_decA W (bv_unsigned x)) as [Ho|Hn]; [exact (Hm x Ho)|].
  exfalso. exact (Hx (HF _ Hn)).
Qed.
