(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
Local Open Scope Z_scope.

Lemma separated p dst floor : amem_rng p 248 -> amem_rng dst 1 -> HIGHMEM_LO<=floor ->
  p+248<=2^47 /\ 0<=dst /\ dst+1<=2^47 /\ 0<=shadow_of p /\ shadow_of p+31<=floor /\
  (shadow_of p+31<=p \/ p+248<=shadow_of p) /\ (shadow_of p+31<=dst \/ dst+1<=shadow_of p) /\
  (shadow_of dst+1<=p \/ p+248<=shadow_of dst) /\ shadow_of dst+1<=floor /\
  (shadow_of dst+1<=dst \/ dst+1<=shadow_of dst) /\ 0<=shadow_of dst<2^63.
Proof.
  unfold amem_rng,shadow_of,HIGHMEM_LO,SHB. intros client output stack. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^3) with 8. Z.div_mod_to_equations;lia.
Qed.
