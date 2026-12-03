(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU.

Local Open Scope Z_scope.

Lemma DI_pbl512 : forall ds, DI ds -> 512 <= ds_lit_bufsize ds * 4.
Proof.
  intros ds [C _]. rewrite (cf_lbs _ C). pose proof (cf_hbits _ C) as H.
  assert (P : 2 ^ 7 <= 2 ^ (ds_hash_bits ds - 1)) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 7) with 128 in P. lia.
Qed.

Lemma hn_lit_bufsize : forall ds, ds_lit_bufsize (hn ds) = ds_lit_bufsize ds.
Proof. intros ds. unfold hn, hs, zb, sg. destruct (hz ds); destruct ds; reflexivity. Qed.

Lemma DIG_pbl512 : forall ds, DIG ds -> 512 <= ds_lit_bufsize ds * 4.
Proof. intros ds [D _]. rewrite <- hn_lit_bufsize. exact (DI_pbl512 _ D). Qed.
