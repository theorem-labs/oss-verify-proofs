(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia Setoid.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflInvCore FB6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6g_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflBseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdSafe0bP ZdDeflSafeG7P ZdGzkCsP.
Local Open Scope Z_scope.

Theorem BSEP_of : (forall g s b l t, FB6 (set_gzhead s g) b l t <-> FB6 s b l t) ->
  forall s f, 0 <= f <= 5 -> ZdDeflSafeG7P.BSEP s f.
Proof.
  intros FB6gz s f Hf ws hs PBL ILEN OCAP tot0 Y HP EP HI HO _ SY PY POY D0.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflBseU.BSE_gen _ s f ws hs PBL ILEN OCAP tot0 Y); try assumption.
  - intros Y'. exact (ZdGzkCsP.CS6pB_gz 0 (FB6gz 0) Y' f).
  - exact (ZdSafe0bP.csafe_ofP ws hs PBL ILEN OCAP tot0 HP HO f Hf).
Qed.
