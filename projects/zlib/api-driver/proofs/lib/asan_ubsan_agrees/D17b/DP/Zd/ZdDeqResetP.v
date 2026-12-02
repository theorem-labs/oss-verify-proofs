(*              (Part D, ZD2_P,           ): ZdLiftP's DEQ_RESET / DEQ_RESETKEEP / DEQ_PRIME on P. The cores
   (                      *_core) are model-level; only the twin's shape facts come from P's srep_def0
   (ZdRepP.dsizesP / dsk_inv). ZdRepP's dsizesP and the address-free conjuncts of dsk_inv that shape_twin reads
   (strstart, lookahead, high_water) are ZdRepU's, so shape_twinP is ZdDeqResetU.shape_twin's proof. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateApi2 TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqSend
  DeflateDeqFbo DeflateDeqLz2 DeflateDeqTrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqResetU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
Import ListNotations.
Local Open Scope Z_scope.

Lemma shape_twinP : forall ds1 ds2, DREL ds1 ds2 ->
  ZdRepP.dsizesP ds2 -> tree_lens ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) ->
  arr_len (ds_head ds1) = ds_hash_size ds1 /\ arr_len (ds_prev ds1) = ds_w_size ds1 /\ 0 < ds_w_size ds1
  /\ 0 <= ds_hash_size ds1 /\ 0 <= ds_strstart ds1 <= 65536
  /\ L_CODES <= arr_len (ds_dyn_ltree_fc ds1) /\ D_CODES <= arr_len (ds_dyn_dtree_fc ds1)
  /\ BL_CODES <= arr_len (ds_bl_tree_fc ds1) /\ 0 <= ds_high_water ds1 /\ 40 <= arr_len (ds_pending_buf ds1).
Proof.
  intros ds1 ds2 DR SZ TL (S & p & IV).
  destruct SZ as (Wb & Hb & Ws & _ & Hs & _ & _ & Lbs & Wsz & _ & Pl & Hl & Pbl & _).
  destruct IV as (_ & _ & _ & _ & _ & _ & Ss & La & Sl & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw).
  destruct TL as (T1 & _ & T2 & _ & T3 & _).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  destruct DR as (_ & _ & _ & (Lw & Lp & Lh & Lb & Llf & Lld & Ldf & Ldd & Lbf & Lbd & Lbc & Lhp & Ldp) & _).
  assert (P9 : 2 ^ 9 <= 2 ^ ds_w_bits ds2 <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 <= 2 ^ ds_hash_bits ds2) by (apply Z.pow_le_mono_r; lia).
  assert (P7 : 2 ^ 7 <= 2 ^ (ds_hash_bits ds2 - 1)) by (apply Z.pow_le_mono_r; lia).
  unfold L_CODES, D_CODES, BL_CODES.
  repeat split; try lia.
Qed.

Theorem deq_reset_okP : forall ds1 ds2 zc,
  ZdRepP.dsizesP ds2 -> tree_lens ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflateReset_m ds1 zc) = snd (deflateReset_m ds2 zc)
  /\ DEQs (fst (deflateReset_m ds1 zc)) (fst (deflateReset_m ds2 zc)).
Proof.
  intros ds1 ds2 zc SZ TL IV DQ.
  destruct (shape_twinP ds1 ds2 (proj1 DQ) SZ TL IV) as (Lh & _ & _ & _ & _ & L1 & L2 & L3 & Hw & _).
  exact (ZdDeqResetU.deq_reset_core ds1 ds2 zc DQ Lh L1 L2 L3 Hw).
Qed.

Theorem deq_prime_okP : forall ds1 ds2 bits value, (deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
  ZdRepP.dsizesP ds2 -> tree_lens ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflatePrime_m ds1 bits value) = snd (deflatePrime_m ds2 bits value)
  /\ DEQs (fst (deflatePrime_m ds1 bits value)) (fst (deflatePrime_m ds2 bits value)).
Proof.
  intros ds1 ds2 bits value G SZ TL IV DQ.
  destruct (shape_twinP ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rm).
  exact (ZdDeqResetU.deq_prime_core ds1 ds2 bits value G DQ Rm).
Qed.

Theorem deq_resetkeep_okP : forall ds1 ds2 zc, (ds_level ds1 = 0 -> ds_matches ds1 = 0) ->
  ZdRepP.dsizesP ds2 -> tree_lens ds2 -> (exists S p, ZdRepP.dsk_inv ds2 S p) -> DEQs ds1 ds2 ->
  snd (deflateResetKeep_m ds1 zc) = snd (deflateResetKeep_m ds2 zc)
  /\ DEQs (fst (deflateResetKeep_m ds1 zc)) (fst (deflateResetKeep_m ds2 zc)).
Proof.
  intros ds1 ds2 zc MZ SZ TL IV DQ.
  destruct (shape_twinP ds1 ds2 (proj1 DQ) SZ TL IV) as (_ & _ & _ & _ & _ & L1 & L2 & L3 & _ & _).
  exact (ZdDeqResetU.deq_resetkeep_core ds1 ds2 zc DQ L1 L2 L3 MZ).
Qed.
