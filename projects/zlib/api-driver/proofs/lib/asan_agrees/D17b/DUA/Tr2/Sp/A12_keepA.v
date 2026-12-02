(*               (C5 DUA group A09, claim             ,           ): the ONE home (   ) of keep_def12A, the keep predicate
   that deflateCopy's A_copyCS.copy_call_stmtA takes on the ASan side (                  (c);                   the row proof
   A_A12_proof is a leaf and no library home). The definition is the 11-15         D17b/DUA/Sp/A12_topA.v l.80-81,
   word for word (=          's A_A12_proof          l.102-103). Image free; the model imports as in that text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.

Definition keep_def12A (s s' : deflate_state) : Prop :=
  ds_gzhead s' = ds_gzhead s /\ ds_status s' = ds_status s /\ ds_wrap s' = ds_wrap s /\ ds_gzindex s' = ds_gzindex s.
