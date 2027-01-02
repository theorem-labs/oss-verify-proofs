(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 18 lemmas that no proof uses are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Record art_xfacts (RT : rt_sig) : Prop := mkAXF {
  xf_live_pos : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> 0 < n;
  xf_live_nodup : forall Σ m l1 p n l2, ART RT Σ m -> rt_live RT Σ = l1 ++ (p, n) :: l2 -> ~ In p (map fst (l1 ++ l2));
  xf_live_hi : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p + n <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= p
}.

Definition wclient (W : list ivl) (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) : Prop :=
  forall lo hi x, In (lo, hi) W -> lo <= x < hi -> aclient live frames sp x.

Section RT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma shz_live : forall Σ (m : mem) p n E, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p mod 8 = 0 -> n mod 8 = 0 ->
  p <= E < p + n -> bytes_at asegs m (shad E) [z8].
Proof using AF.
  intros Σ m p n E HA Hin Hp Hn HE.
  pose proof (proj2 (af_acc_live RT AF Σ m p n HA Hin)) as ACC.
  assert (G : E / 8 * 8 + 8 <= p + n) by (Z.div_mod_to_equations; lia).
  assert (G0 : p <= E / 8 * 8) by (Z.div_mod_to_equations; lia).
  pose proof (acc_sub asegs m p n (E / 8 * 8) 8 ACC G0 G) as A8.
  replace (shad E) with (shad (E / 8 * 8)) by (unfold shad; Z.div_mod_to_equations; lia).
  destruct (A8 7 ltac:(lia)) as (b & HB & OK).
  replace (shad (E / 8 * 8 + 7)) with (shad (E / 8 * 8)) in HB by (unfold shad; Z.div_mod_to_equations; lia).
  assert (Eb : b = z8).
  { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H1 & H2)]; [exact H0|].
    replace ((E / 8 * 8 + 7) mod 8) with 7 in H2 by (Z.div_mod_to_equations; lia). lia. }
  subst b. exact HB.
Qed.

Lemma shz_rd : forall Σ (m : mem) p n E (a : word), ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p mod 8 = 0 -> n mod 8 = 0 ->
  p <= E < p + n -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 0].
Proof using AF.
  intros Σ m p n E a HA Hin Hp Hn HE ->. change (Z_to_bv 8 0) with z8.
  pose proof (af_live_range RT AF Σ m p n HA Hin) as (P0 & _).
  apply (u8ro_read asegs m (shad E) [z8] 0 z8); [exact (shz_live Σ m p n E HA Hin Hp Hn HE)| reflexivity| lia|].
  unfold wa, shad. rewrite Z.shiftr_div_pow2 by lia. f_equal. change (2 ^ 3) with 8. lia.
Qed.
End RT.

Definition zsh (segs : list Segment) (m : mem) (S : Z) (k : nat) : Prop := bytes_at segs m (shad S) (repeat z8 k).

Lemma shz_rdS : forall segs (m : mem) S k E (a : word), zsh segs m S k -> S mod 8 = 0 -> 0 <= S ->
  S <= E < S + 8 * Z.of_nat k -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes segs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros segs m S k E a ZS HS S0 HE ->. change (Z_to_bv 8 0) with z8. unfold zsh, shad in ZS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  apply (u8ro_read segs m (S / 8 + SHB) (repeat z8 k) (E / 8 - S / 8) z8); [exact ZS| | Z.div_mod_to_equations; lia| unfold wa; f_equal; lia].
  apply nth_error_repeat. Z.div_mod_to_equations; lia.
Qed.

Lemma shad_range : forall S, 0 <= S < 2^47 -> SHB <= shad S < K_HIGH_SHADOW_hi.
Proof. intros S HS. unfold shad, SHB, K_HIGH_SHADOW_hi. Z.div_mod_to_equations. lia. Qed.

Lemma zsh_frame_n : forall segs (m : mem) S k (a : Z) bs (n : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsh segs m S k -> shad S + Z.of_nat k <= a \/ a + n <= shad S ->
  zsh segs (write_to_mem m (wa a) bs) S k.
Proof.
  intros segs m S k a bs n <- Ha Hl ZS D. unfold zsh in *. apply bytes_at_write_other; [exact ZS| exact Ha| exact Hl|].
  rewrite repeat_length. exact D.
Qed.
Lemma zsh_munch : forall segs W (m m' : mem) S k, zsh segs m S k -> munch W m m' -> disjoint_from W (shad S) (Z.of_nat k) -> zsh segs m' S k.
Proof. intros segs W m m' S k ZS MU D. unfold zsh in *. eapply bytes_at_transport; [exact ZS| exact MU|]. rewrite repeat_length. exact D. Qed.

Ltac zsh_transport_store m a bs n Hn Ha Hl :=
  repeat match goal with
  | ZS : zsh ?segs m ?S ?k |- _ =>
      first [ apply (zsh_frame_n segs m S k a bs n Hn Ha Hl) in ZS; [| tslia ]
            | idtac "note: dropping zsh hypothesis (not provably disjoint from store):" ZS; clear ZS ]
  end.
Ltac zsh_transport_call segs W m m' MU WM :=
  repeat match goal with
  | ZS : zsh segs m ?S ?k |- _ =>
      first [ apply (zsh_munch segs W m m' S k) in ZS; [| exact MU| disjoint_goal ]
            | idtac "note: dropping zsh hypothesis (not provably disjoint from callee footprint):" ZS; clear ZS ]
  end.

Ltac shz_sc := first [ reflexivity | lia ].
Ltac solve_load_shz :=
  match goal with
  | |- context [ov_read_bytes asegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      first
      [ match goal with
        | ZS : zsh asegs m ?S ?k |- _ =>
            rewrite (shz_rdS asegs m S k E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) ZS) by shz_sc
        end
      | match goal with
        | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono asegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono asegs ?m0 m,
          IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) IN) by shz_sc
        | AF : art_facts ?RT, HA : ART ?RT ?Σ m, IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA IN) by shz_sc
        end ]
  end; fold_lit_load; load_post.

Ltac solve_load_shlit :=
  match goal with
  | |- context [ov_read_bytes asegs ?m (Z_to_bv 64 (?c + SHB)) 1] =>
      match goal with
      | ZS : zsh asegs m ?S ?k |- _ =>
          rewrite (shz_rdS asegs m S k (c * 8) (Z_to_bv 64 (c + SHB)) ZS) by (first [ reflexivity | lia ])
      end
  end; fold_lit_load; load_post.
