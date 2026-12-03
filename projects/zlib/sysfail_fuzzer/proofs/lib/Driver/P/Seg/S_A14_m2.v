(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A14_m.
Open Scope Z_scope.

 
Lemma wb14_iwb : forall bs md, 0 <= bs < 8 -> 0 <= md < 5 -> wb14 bs md = ZArmsGen.iwb_of (8 + bs) (Z.to_N md).
Proof.
  intros bs md B M. assert (C : md = 0 \/ md = 1 \/ md = 2 \/ md = 3 \/ md = 4) by lia.
  destruct C as [->|[->|[->|[->| ->]]]]; cbv [wb14 ZArmsGen.iwb_of Z.eqb N.eqb Pos.eqb Z.to_N]; lia.
Qed.

 
Lemma wb14_range : forall bs md, 0 <= bs < 8 -> 0 <= md < 5 -> -15 <= wb14 bs md <= 47.
Proof.
  intros bs md B M. assert (C : md = 0 \/ md = 1 \/ md = 2 \/ md = 3 \/ md = 4) by lia.
  destruct C as [->|[->|[->|[->| ->]]]]; cbv [wb14 Z.eqb Pos.eqb]; lia.
Qed.
