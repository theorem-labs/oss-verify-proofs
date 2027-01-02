(*              (Part D, FG P,          ): the P instance's block-function SAFE (ZdSafe0bP's five slots at FB6 under
   Defl6g_M.strat_safe) reads no gzhead: CS6pB (set_gzhead Y g) f <-> CS6pB Y f, given FB6's transfer (FB6gz, shared
   with U:        's ZdGzkFbU when it is complete). P's DWF has only size / length / avail_out fields; strat_safe reads
   level and strategy; each arm is ZdGzk{Stored,Fast,Slow,Huff,Rle}P. This is the CSgz premise of a generic BSE / NH
   (                        ). NEW. *)
From Stdlib Require Import ZArith List Bool Lia Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState FB6 DeflateGzSw0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6g_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflSlow6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSafe0bP ZdGzkStoredP ZdGzkSlowP ZdGzkHuffP ZdGzkRleP ZdGzkFastP.
Local Open Scope Z_scope.

Local Notation CS6pB := (Defl6g_M.strat_safe ZdSafe0bP.STS6pB ZdSafe0bP.FAS6pB ZdSafe0bP.SLS6pB ZdSafe0bP.HUS6pB
                                             ZdSafe0bP.RLS6pB).

Section Gz.
  Variable g : Z.
  Hypothesis FB6gz : forall s b l t, FB6 (set_gzhead s g) b l t <-> FB6 s b l t.

  Lemma gz_DWFp : forall s, DeflSlow6_1p.DWF (set_gzhead s g) <-> DeflSlow6_1p.DWF s.
  Proof. intros s. split; intros []; constructor; assumption. Qed.

  Theorem CS6pB_gz : forall Y f, CS6pB (set_gzhead Y g) f <-> CS6pB Y f.
  Proof.
    intros Y f. unfold Defl6g_M.strat_safe. rewrite gzsw_ds_level, gzsw_ds_strategy.
    unfold ZdSafe0bP.STS6pB, ZdSafe0bP.FAS6pB, ZdSafe0bP.SLS6pB, ZdSafe0bP.HUS6pB, ZdSafe0bP.RLS6pB.
    (* each `if` cased before the setoid rewrites (no Proper instance under a match) *)
    destruct (ds_level Y =? 0); [rewrite gz_DWFp, (ZdGzkStoredP.stored_safe6p_gz g); reflexivity|].
    destruct (ds_strategy Y =? Z_HUFFMAN_ONLY); [rewrite gz_DWFp, (ZdGzkHuffP.huff_safe6p_gz g FB6 FB6gz); reflexivity|].
    destruct (ds_strategy Y =? Z_RLE); [rewrite gz_DWFp, (ZdGzkRleP.rle_safe6p_gz g FB6 FB6gz); reflexivity|].
    destruct (ds_level Y <=? 3);
      [rewrite gz_DWFp, (ZdGzkFastP.fast_safe6p_gz g FB6 FB6gz) | rewrite gz_DWFp, (ZdGzkSlowP.slow_safe6p_gz g FB6 FB6gz)];
      reflexivity.
  Qed.
End Gz.
