(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: direct footprint lemmas for ASan shadow accesses (acc_shad1, acc_shad8,
   acc_shad1w, acc_shad8w) and the tactic acc_hint_shadow2, which tries them before ShadowTac's solve_acc_shadow, over
   the ASan library; its access-goal match lines are ShadowTac's, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ShadowTac.v (lines 69-72:
   acc_hint_shadow), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); tlia likewise; a Local alias for the tactic is_closed_lits,
   renamed in ShadowTac. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* SymShadow.v (shared walk): direct shadow-access lemmas over the A library. *)
(* Direct footprint lemmas for ASan shadow accesses.
   A shadow access of a walk is at ASHOFF + (x >> 3) (1 byte) or at that address aligned down to 8 (8 bytes), and the
   footprint holds the shadow of [RLO, RHI) as rng RNG (shad RLO) (shad RHI - shad RLO). The lemmas below prove
   acc_in for these two forms once, so a walk needs only linear side goals (RLO <= x < RHI and the alignment of RLO
   and RHI), with no Z.div_mod_to_equations over the walk's context.
   acc_hint_shadow2 tries them first and falls back to ShadowTac's solve_acc_shadow. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTuning LiaTier0U.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

(* An 8-byte access at A aligned down to 8, inside a range whose ends are aligned to 8. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac is_closed_lits E := asan_agrees_alloc_forced_only.AsanW.ShadowTac.is_closed_lits_ShadowTac E.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Lemma rng_acc_al8 : forall RNG lo len A,
  rng RNG lo len -> lo mod 8 = 0 -> (lo + len) mod 8 = 0 -> lo <= A < lo + len ->
  acc_in RNG (Z_to_bv 64 (A - A mod 8), 8%nat).
Proof.
  intros RNG lo len A R L0 L1 HA.
  apply (rng_acc_litZ' RNG lo len (A - A mod 8) 8 8 R eq_refl eq_refl).
  clear R. Z.div_mod_to_equations. lia.
Qed.

(* The shadow byte of x. RHI aligned to 8 suffices; walks often state the alignment to 64, so either is taken. *)
Lemma acc_shad1 : forall RNG RLO RHI x,
  rng RNG (shad RLO) (shad RHI - shad RLO) -> RHI mod 8 = 0 \/ RHI mod 64 = 0 -> RLO <= x < RHI ->
  acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr x 3), 1%nat).
Proof.
  intros RNG RLO RHI x R H8 Hx.
  assert (H8' : RHI mod 8 = 0) by (destruct H8 as [H8|H8]; [exact H8|]; Z.div_mod_to_equations; lia). clear H8.
  apply (rng_acc_litZ' RNG (shad RLO) (shad RHI - shad RLO) _ 1 1 R eq_refl eq_refl).
  clear R. rewrite !shad_div, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold ASHOFF.
  Z.div_mod_to_equations. lia.
Qed.

(* The 8 shadow bytes around the shadow byte of x, aligned down to 8. *)
Lemma acc_shad8 : forall RNG RLO RHI x,
  rng RNG (shad RLO) (shad RHI - shad RLO) -> RLO mod 64 = 0 -> RHI mod 64 = 0 -> RLO <= x < RHI ->
  acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr x 3 - (2147450880 + Z.shiftr x 3) mod 8), 8%nat).
Proof.
  intros RNG RLO RHI x R H1 H2 Hx.
  assert (E : 2147450880 + Z.shiftr x 3 = shad x) by (unfold shad, ASHOFF; reflexivity). rewrite E.
  apply (rng_acc_al8 RNG _ _ _ R); rewrite ?shad_div; unfold ASHOFF;
    [ | replace (2147450880 + RLO / 8 + (2147450880 + RHI / 8 - (2147450880 + RLO / 8))) with (2147450880 + RHI / 8) by lia
      | ]; Z.div_mod_to_equations; lia.
Qed.

(* The same two accesses when the walk keeps the shadow address wrapped mod 2^64. *)
Lemma shad_addr_small : forall RNG RLO RHI x,
  rng RNG (shad RLO) (shad RHI - shad RLO) -> RHI mod 8 = 0 \/ RHI mod 64 = 0 -> RLO <= x < RHI ->
  (2147450880 + Z.shiftr x 3) mod 18446744073709551616 = 2147450880 + Z.shiftr x 3.
Proof.
  intros RNG RLO RHI x R H8 Hx. pose proof (rng_bounds RNG _ _ R) as [R0 R1]. clear R.
  assert (H8' : RHI mod 8 = 0) by (destruct H8 as [H8|H8]; [exact H8|]; Z.div_mod_to_equations; lia). clear H8.
  assert (A : shad RLO <= 2147450880 + Z.shiftr x 3 < shad RHI).
  { clear R0 R1. rewrite !shad_div, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold ASHOFF.
    Z.div_mod_to_equations. lia. }
  change (2 ^ 64) with 18446744073709551616 in R1. apply Z.mod_small. lia.
Qed.

Lemma acc_shad1w : forall RNG RLO RHI x,
  rng RNG (shad RLO) (shad RHI - shad RLO) -> RHI mod 8 = 0 \/ RHI mod 64 = 0 -> RLO <= x < RHI ->
  acc_in RNG (Z_to_bv 64 ((2147450880 + Z.shiftr x 3) mod 18446744073709551616), 1%nat).
Proof.
  intros RNG RLO RHI x R H8 Hx. rewrite (shad_addr_small RNG RLO RHI x R H8 Hx). exact (acc_shad1 RNG RLO RHI x R H8 Hx).
Qed.

Lemma acc_shad8w : forall RNG RLO RHI x,
  rng RNG (shad RLO) (shad RHI - shad RLO) -> RLO mod 64 = 0 -> RHI mod 64 = 0 -> RLO <= x < RHI ->
  acc_in RNG (Z_to_bv 64 ((2147450880 + Z.shiftr x 3) mod 18446744073709551616
                          - ((2147450880 + Z.shiftr x 3) mod 18446744073709551616) mod 8), 8%nat).
Proof.
  intros RNG RLO RHI x R H1 H2 Hx. rewrite (shad_addr_small RNG RLO RHI x R (or_intror H2) Hx).
  exact (acc_shad8 RNG RLO RHI x R H1 H2 Hx).
Qed.

(* Side goals of the direct path: the cheap lia tier only, so that a wrong range hypothesis fails fast; a goal it
   cannot prove goes to ShadowTac's solve_acc_shadow. *)
Ltac sas_lia := zify_prune_relevant_nog; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Ltac sas_side := let B := fresh "B" in acc_facts B; sas_lia.

Ltac sas_direct H :=
  lazymatch type of H with
  | rng ?RNG (shad ?RLO) (shad ?RHI - shad ?RLO) =>
      lazymatch goal with
      | |- acc_in RNG (Z_to_bv 64 (?A - ?A mod 8), 8%nat) =>
          lazymatch A with
          | _ + Z.shiftr ?x 3 =>
              let G := fresh "G" in
              assert (G : RLO <= x < RHI) by sas_side;
              refine (acc_shad8 RNG RLO RHI x H _ _ G); sas_side
          | (_ + Z.shiftr ?x 3) mod 18446744073709551616 =>
              let G := fresh "G" in
              assert (G : RLO <= x < RHI) by sas_side;
              refine (acc_shad8w RNG RLO RHI x H _ _ G); sas_side
          end
      | |- acc_in RNG (Z_to_bv 64 (_ + Z.shiftr ?x 3), 1%nat) =>
          let G := fresh "G" in
          assert (G : RLO <= x < RHI) by sas_side;
          refine (acc_shad1 RNG RLO RHI x H _ G); sas_side
      | |- acc_in RNG (Z_to_bv 64 ((_ + Z.shiftr ?x 3) mod 18446744073709551616), 1%nat) =>
          let G := fresh "G" in
          assert (G : RLO <= x < RHI) by sas_side;
          refine (acc_shad1w RNG RLO RHI x H _ G); sas_side
      end
  end.

Ltac acc_hint_shadow2 :=
  lazymatch goal with
  | |- acc_in _ (Z_to_bv 64 ?E, _) =>
      first [ assumption
            | is_closed_lits E; match goal with H : rng _ 65536 _ |- _ => solve_acc_with H end
            | lazymatch E with context [Z.shiftr _ 3] =>
                first [ match goal with H : rng _ (shad _) _ |- _ => sas_direct H end
                      | match goal with H : rng _ (shad _) _ |- _ => solve_acc_shadow H end ]
              end ]
  end.
