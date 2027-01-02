(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec Mem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Resource.
Open Scope Z_scope.

Definition granules lo hi : region :=
  fun x => lo < hi /\ shad lo <= bv_unsigned x <= shad (hi - 1).

Definition monitor (R : footprint) (p : Z) (bs : list Z) : assertion.
Proof.
  pose (hi := p + Z.of_nat (length bs)).
  refine {| support := granules p hi;
            holds := fun m => unpoisoned m p hi /\
              rng R p (Z.of_nat (length bs)) /\
              (p < hi -> rng R (shad p) (shad (hi - 1) + 1 - shad p)) |}.
  intros m n E (U & A & B). split; [|exact (conj A B)].
  destruct (Z_lt_dec p hi).
  - eapply unpoisoned_agree; [exact U|]. intros s S. apply E.
    split; [assumption|]. rewrite wa_unsigned; [exact S|].
    destruct U as [P [H _]]. rewrite !shad_div in S. unfold ASHOFF in S.
    Z.div_mod_to_equations. lia.
  - destruct U as [P [H _]]. split; [exact P|]. split; [exact H|].
    intros g G. contradiction.
Defined.

Definition interpret segs R := Resource.Build_interpretation (seg_rom segs) (monitor R).

Lemma below_stack R p bs lo :
  KHIGH <= lo -> p + Z.of_nat (length bs) <= lo \/ p + Z.of_nat (length bs) <= 2^47 ->
  apart (fun x => lo <= bv_unsigned x) (support (monitor R p bs)).
Proof.
  intros Base Bound x W [_ [_ H]]. rewrite shad_div in H.
  unfold ASHOFF in H. unfold KHIGH in Base. Z.div_mod_to_equations. lia.
Qed.

Lemma required segs R p bs m :
  holds (Resource.footprint (Resource.points_to (interpret segs R) p bs)) m ->
  unpoisoned m p (p + Z.of_nat (length bs)).
Proof. intros [_ [U _]]. exact U. Qed.
