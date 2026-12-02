(*              (Part D, FG,           item 3):        's U instance's block-function SAFE (DeflInst6x's five slots
   under Defl6g_M.strat_safe) reads no gzhead: CS6x (set_gzhead Y g) f <-> CS6x Y f, given FB6's transfer (FB6gz:
          's, when complete). The U twin of ZdGzkCsP; each arm is        's ZdGzk{Stored,Fast,Slow,Huff,Rle}U
   (           / r2). NEW. *)
From Stdlib Require Import ZArith List Bool Lia Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState FB6 DeflateGzSw0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdGzkStoredU ZdGzkSlowU ZdGzkHuffU ZdGzkRleU ZdGzkFastU.
Local Open Scope Z_scope.

Local Notation CS6x := (Defl6g_M.strat_safe DeflInst6x.STS6x DeflInst6x.FAS6x DeflInst6x.SLS6x DeflInst6x.HUS6x
                                            DeflInst6x.RLS6x).

Section Gz.
  Variable g : Z.
  Hypothesis FB6gz : forall s b l t, FB6 (set_gzhead s g) b l t <-> FB6 s b l t.

  Lemma gz_DWF : forall s, DeflSlow6_1_free.DWF (set_gzhead s g) <-> DeflSlow6_1_free.DWF s.
  Proof. intros s. split; intros []; constructor; assumption. Qed.

  Theorem CS6x_gz : forall Y f, CS6x (set_gzhead Y g) f <-> CS6x Y f.
  Proof.
    intros Y f. unfold Defl6g_M.strat_safe. rewrite gzsw_ds_level, gzsw_ds_strategy.
    unfold DeflInst6x.STS6x, DeflInst6x.FAS6x, DeflInst6x.SLS6x, DeflInst6x.HUS6x, DeflInst6x.RLS6x.
    (* each `if` cased before the setoid rewrites (no Proper instance under a match) *)
    destruct (ds_level Y =? 0); [rewrite gz_DWF, (ZdGzkStoredU.stored_safe6u_gz g); reflexivity|].
    destruct (ds_strategy Y =? Z_HUFFMAN_ONLY); [rewrite gz_DWF, (ZdGzkHuffU.huff_safe6u_gz g FB6 FB6gz); reflexivity|].
    destruct (ds_strategy Y =? Z_RLE); [rewrite gz_DWF, (ZdGzkRleU.rle_safe6u_gz g FB6 FB6gz); reflexivity|].
    destruct (ds_level Y <=? 3);
      [rewrite gz_DWF, (ZdGzkFastU.fast_safe6u_gz g FB6 FB6gz) | rewrite gz_DWF, (ZdGzkSlowU.slow_safe6u_gz g FB6 FB6gz)];
      reflexivity.
  Qed.
End Gz.
