(*                      (                            ;                           (2)): D17b/DUAU/Tr2/Sp/A12_keepA.v, the AU ONE home
   (   ) of keep_def12A, which AU deflateCopy's A_copyCS.copy_call_stmtA takes (Zd/A_dcInstC.deflateCopy_AI,          's
   dcopy_call_site_r2R_proof re-points its local     copy here).               r14 of the ASan text below (        , placed):
   path rewrites 0, REVIEW lines 0; image free. Below, the ASan text's header, unchanged:
                 (C5 DUA group A09, claim             ,           ): the ONE home (   ) of keep_def12A, the keep predicate
   that deflateCopy's A_copyCS.copy_call_stmtA takes on the ASan side (                  (c);                   the row proof
   A_A12_proof is a leaf and no library home). The definition is the 11-15         D17b/DUA/Sp/A12_topA.v l.80-81,
   word for word (=          's A_A12_proof          l.102-103). Image free; the model imports as in that text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.

Definition keep_def12A (s s' : deflate_state) : Prop :=
  ds_gzhead s' = ds_gzhead s /\ ds_status s' = ds_status s /\ ds_wrap s' = ds_wrap s /\ ds_gzindex s' = ds_gzindex s.
