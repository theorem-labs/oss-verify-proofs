(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
Local Open Scope Z_scope.
Definition limit := 2^31.
Lemma bounded t g : 0<=t<limit -> GzBoundS.gz_runU t g -> GzBoundS.gz_bndU g.
Proof. intros T [L U]. split; [exact L|]. unfold limit, GzBoundS.GZ_STEP, GzBoundS.GZ_BND in *. lia. Qed.
Lemma before s g : 1<=s<=limit -> GzBoundS.gz_runU (s-1) g -> GzBoundS.gz_bndU g.
Proof. intros S R. apply (bounded (s-1)); [lia|exact R]. Qed.
