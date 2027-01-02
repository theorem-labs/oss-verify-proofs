(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ABase ALayout AFake_iface AHeapP.
Open Scope Z_scope.

Section AFAKEOK. Context {rc : runConstT}.

 
Lemma afake_mod8AU : forall L, al_fake L mod 8 = 0.
Proof.
  intro L. unfold al_fake.
  replace (4096 * al_V L 406%nat) with (512 * al_V L 406%nat * 8) by lia.
  apply Z.mod_mul. lia.
Qed.



Lemma afake_amemAU : forall L, alayout_ok L -> amem_rng (al_fake L) FAKESZ.
Proof.
  intros L H. pose proof (ao_fake L H) as (M & LO & HI & SC & IC). pose proof atop_range as AR.
  unfold amem_rng, FAKESZ, SHB, HIGHMEM_LO, sclr, KLS in *.
  destruct SC as [SC | SC]; [left | right]; lia.
Qed.

 
Lemma afake_rng_of_arngAU : forall L RNG st, arng L RNG st -> afake_rng L RNG.
Proof.
  intros L RNG st (_ & _ & _ & _ & _ & _ & F1 & F2 & F3 & _). unfold afake_rng, FAKESZ.
  split; [exact F1 | split; [exact F2 | exact F3]].
Qed.

 
Lemma afake_factsAU : forall H L RNG st LB m, AHEAP_P H L RNG st LB m ->
  afake_rng L RNG /\ amem_rng (al_fake L) FAKESZ /\ al_fake L mod 8 = 0.
Proof.
  intros H L RNG st LB m (ALO & AR & _).
  split; [exact (afake_rng_of_arngAU L RNG st AR) | split; [exact (afake_amemAU L ALO) | apply afake_mod8AU]].
Qed.

End AFAKEOK.
