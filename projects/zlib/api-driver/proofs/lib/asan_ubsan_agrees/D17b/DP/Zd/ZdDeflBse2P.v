(*              (Part D, FG P): ZdDeflSafeG7P.BSEP (the block part's precondition at every block entry FG's invariant
   reaches) for the P instance, from ZdDeflBseU.BSE_gen at CS6pB: the gzhead transfer is ZdGzkCsP.CS6pB_gz and the
   record-free form F0b's ZdSafe0bP.csafe_ofP. FB6's transfer (FB6gz,        's) is the one premise. The P twin of
   ZdDeflBse2U. NEW. *)
From Stdlib Require Import ZArith List Bool Lia Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflInvCore FB6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6g_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflBseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSafe0bP ZdDeflSafeG7P ZdGzkCsP.
Local Open Scope Z_scope.

Theorem BSEP_of : (forall g s b l t, FB6 (set_gzhead s g) b l t <-> FB6 s b l t) ->
  forall s f, 0 <= f <= 5 -> ZdDeflSafeG7P.BSEP s f.
Proof.
  intros FB6gz s f Hf ws hs PBL ILEN OCAP tot0 Y HP EP HI HO _ SY PY POY D0.
  apply (ZdDeflBseU.BSE_gen _ s f ws hs PBL ILEN OCAP tot0 Y); try assumption.
  - intros Y'. exact (ZdGzkCsP.CS6pB_gz 0 (FB6gz 0) Y' f).
  - exact (ZdSafe0bP.csafe_ofP ws hs PBL ILEN OCAP tot0 HP HO f Hf).
Qed.
