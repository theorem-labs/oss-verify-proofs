(*              (Part D, FG,           item 3):        's ZdDeflSafeG7U.BSE (the block part's precondition at every
   block entry FG's invariant reaches) for the U instance, from ZdDeflBseU.BSE_gen at CS6x: the block-function SAFE's
   gzhead transfer is ZdGzkCsU.CS6x_gz and its record-free form F0b's ZdSafe0bU.csafe_of. FB6's transfer (FB6gz,
          's) is the one premise. NEW. *)
From Stdlib Require Import ZArith List Bool Lia Setoid.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflInvCore FB6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafe0bU ZdDeflSafeG7U ZdDeflBseU ZdGzkCsU.
Local Open Scope Z_scope.

Theorem BSE_U : (forall g s b l t, FB6 (set_gzhead s g) b l t <-> FB6 s b l t) ->
  forall s f, 0 <= f <= 5 -> ZdDeflSafeG7U.BSE s f.
Proof.
  intros FB6gz s f Hf ws hs PBL ILEN OCAP tot0 Y HP EP HI HO _ SY PY POY D0.
  apply (ZdDeflBseU.BSE_gen _ s f ws hs PBL ILEN OCAP tot0 Y); try assumption.
  - intros Y'. exact (ZdGzkCsU.CS6x_gz 0 (FB6gz 0) Y' f).
  - exact (ZdSafe0bU.csafe_of ws hs PBL ILEN OCAP tot0 HP HO f Hf).
Qed.
