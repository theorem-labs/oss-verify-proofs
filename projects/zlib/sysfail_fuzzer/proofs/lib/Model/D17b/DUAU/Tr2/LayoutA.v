(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
Local Open Scope Z_scope.

Definition HIGHMEM_LO : Z := 0x10007fff8000.    

 
Definition amem_rng (a n : Z) : Prop :=
  (0 <= a /\ a + n <= SHB) \/ (HIGHMEM_LO <= a /\ a + n <= 2 ^ 47).

Lemma shadow_apart : forall a n b m x,
  amem_rng a n -> amem_rng b m -> a <= x < a + n -> ~ (b <= shadow_of x < b + m).
Proof.
  intros a n b m x Ha Hb Hx Hs. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs. change (2 ^ 47) with 140737488355328 in *.
  destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb]; Z.div_mod_to_equations; lia.
Qed.

 
Lemma shadow_apart_or : forall a n b m x,
  amem_rng a n -> amem_rng b m -> a <= x < a + n -> shadow_of x + 1 <= b \/ b + m <= shadow_of x.
Proof.
  intros a n b m x Ha Hb Hx. pose proof (shadow_apart a n b m x Ha Hb Hx). lia.
Qed.
