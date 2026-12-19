(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Resource.
Open Scope Z_scope.

Section Monitor.
Variable gran_ok : Z -> byte -> Prop.
Variable rng : (Z -> nat -> Prop) -> Z -> Z -> Prop.

Definition offset : Z := 0x7fff8000.
Definition shad a := offset + Z.shiftr a 3.
Definition granules lo hi : region :=
  fun x => lo < hi /\ shad lo <= bv_unsigned x <= shad (hi - 1).

Definition monitor (R : Z -> nat -> Prop) (p : Z) (bs : list Z) : assertion.
Proof.
  pose (hi := p + Z.of_nat (length bs)).
  refine {| support := granules p hi;
            holds := fun m => (0 <= p /\ hi <= 2^64 /\
                forall g, p < hi -> p <= 8*g+7 -> 8*g < hi ->
                  exists b, m (Z_to_bv 64 (offset+g)) = Some b /\
                    gran_ok (Z.min (8*g+8) hi - 8*g) b) /\
              rng R p (Z.of_nat (length bs)) /\
              (p < hi -> rng R (shad p) (shad (hi - 1) + 1 - shad p)) |}.
  intros m n E (U & A & B). split; [|exact (conj A B)].
  destruct U as (P & H & Read). split; [exact P|]. split; [exact H|].
  intros g N L U. destruct (Read g N L U) as (b & Stored & Ok). exists b.
  split; [|exact Ok]. rewrite E; [exact Stored|]. split; [exact N|].
  unfold shad, offset. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  rewrite Z.mod_small by (change (0 <= 0x7fff8000 + g < 2^64); lia). rewrite !Z.shiftr_div_pow2 by lia.
  Z.div_mod_to_equations. lia.
Defined.

Lemma below_stack R p bs lo :
  0x10007fff8000 <= lo -> p + Z.of_nat (length bs) <= lo \/ p + Z.of_nat (length bs) <= 2^47 ->
  apart (fun x => lo <= bv_unsigned x) (support (monitor R p bs)).
Proof.
  intros Base Bound x W [_ [_ H]]. unfold shad in H. rewrite Z.shiftr_div_pow2 in H by lia.
  unfold offset in H. Z.div_mod_to_equations. lia.
Qed.

End Monitor.
