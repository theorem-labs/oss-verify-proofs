(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: derive a 512MiB request witness from
   ProofKit.Allocator.PlacementCapacity's checked grid/pigeonhole proof, using
   a finer grid in the same native placement window. No Linux model change. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Allocator Require Import PlacementCapacity.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Definition grid : Z := 2 ^ 20.
Definition low_index : Z := JB * 256.
Definition grid_count : Z := JLO * 256.
Definition blocked512 (n : Z) (p : word * word) : list Z :=
  zrange ((bv_unsigned (fst p) - n) / grid + 1)
    (Z.to_nat (bv_unsigned (snd p) / grid + 514)).
Fixpoint blocked512_all (n : Z) (ivs : list (word * word)) : list Z :=
  match ivs with [] => [] | p :: rest => blocked512 n p ++ blocked512_all n rest end.
Lemma grid_positive : 0 < grid.
Proof. unfold grid. lia. Qed.
Lemma blocked512_length n ivs :
  Z.of_nat (length (blocked512_all n ivs)) <= 514 * Z.of_nat (length ivs) + ivs_bytes ivs / grid.
Proof.
induction ivs as [|[b s] rest IH].
- cbn [blocked512_all ivs_bytes length Z.of_nat]. rewrite Zdiv_0_l. lia.
- cbn [blocked512_all ivs_bytes length fst snd].
  rewrite length_app, Nat2Z.inj_add, Nat2Z.inj_succ. unfold blocked512. cbn [fst snd]. rewrite zrange_length.
  pose proof (u64_bounds s) as HS. pose proof (ivs_bytes_nonneg rest) as HR.
  assert (H1 : 0 <= bv_unsigned s / grid) by (apply Z.div_pos; unfold grid; lia).
  rewrite Z2Nat.id by lia.
  pose proof (div_superadd (bv_unsigned s) (ivs_bytes rest) grid grid_positive) as H2.
  set (qs := bv_unsigned s / grid) in *.
  set (qr := ivs_bytes rest / grid) in *.
  set (qt := (bv_unsigned s + ivs_bytes rest) / grid) in *.
  clearbody qs qr qt. lia.
Qed.
Lemma overlap_blocked512 b s j n :
  0 < n <= 2 ^ 29 -> 0 <= j * grid < 2 ^ 64 ->
  iv_overlap (Z_to_bv 64 (j * grid)) (Z_to_bv 64 n) b s = true ->
  In j (blocked512 n (b, s)).
Proof.
intros HN HJ HO. unfold iv_overlap in HO. apply andb_true_iff in HO as [H1 H2].
apply Z.ltb_lt in H1, H2.
rewrite (Z_to_bv64_small (j * grid)) in H1, H2 by lia.
rewrite (Z_to_bv64_small n) in H2 by lia.
unfold blocked512. cbn [fst snd]. apply zrange_in.
pose proof (u64_bounds b) as HB. pose proof (u64_bounds s) as HS.
pose proof grid_positive as HG.
assert (HS0 : 0 <= bv_unsigned s / grid) by (apply Z.div_pos; lia).
rewrite Z2Nat.id by lia.
assert (Q1 : (bv_unsigned b - n) / grid < j) by (apply Z.div_lt_upper_bound; lia).
assert (Q2 : j <= (bv_unsigned b + bv_unsigned s - 1) / grid) by (apply Z.div_le_lower_bound; lia).
pose proof (div_subadd (bv_unsigned b - n) (bv_unsigned s + n - 1) grid HG) as D.
replace (bv_unsigned b - n + (bv_unsigned s + n - 1)) with (bv_unsigned b + bv_unsigned s - 1) in D by lia.
assert (Q3 : (bv_unsigned s + n - 1) / grid < bv_unsigned s / grid + 514).
{ apply Z.div_lt_upper_bound; [exact HG|].
  pose proof (Z_div_mod_eq_full (bv_unsigned s) grid) as E.
  pose proof (Z.mod_pos_bound (bv_unsigned s) grid HG) as M.
  set (q := bv_unsigned s / grid) in *. set (m := bv_unsigned s mod grid) in *.
  clearbody q m. unfold grid in *. nia. }
set (qa := (bv_unsigned b - n) / grid) in *.
set (qb := (bv_unsigned b + bv_unsigned s - 1) / grid) in *.
set (qc := (bv_unsigned s + n - 1) / grid) in *.
set (qd := bv_unsigned s / grid) in *.
clearbody qa qb qc qd. lia.
Qed.

Theorem region_free_exists_low512 ivs n :
  0 < n <= 2 ^ 29 ->
  514 * Z.of_nat (length ivs) + ivs_bytes ivs / grid + 512 < grid_count ->
  exists a : word,
    bv_unsigned a mod page_size = 0 /\ 0x2aaaaab000 <= bv_unsigned a /\
    bv_unsigned a + n <= (JB + JLO) * slot28 /\
    region_free ivs a (Z_to_bv 64 n) = true.
Proof.
intros HN HC.
pose proof (blocked512_length n ivs) as HL.
(* Leave the large natural range symbolic; convert its length with Z2Nat.id. *)
destruct (pigeonhole_Z (blocked512_all n ivs) low_index (Z.to_nat (grid_count - 512))) as (j & HJ & HNOT).
{ apply Nat2Z.inj_lt. rewrite Z2Nat.id by (unfold grid_count, JLO; lia).
  (* The safety margin is taken from the existing count slack. *)
  unfold grid_count, JLO in *. lia. }
rewrite Z2Nat.id in HJ by (unfold grid_count, JLO; lia).
assert (HJS : 0 <= j * grid < 2 ^ 64) by (unfold low_index, grid_count, JB, JLO, grid in *; lia).
exists (Z_to_bv 64 (j * grid)). rewrite Z_to_bv64_small by exact HJS.
split; [|split; [|split]].
- unfold page_size, grid. change ((j * 1048576) mod 4096 = 0).
  replace (j * 1048576) with ((j * 256) * 4096) by lia. apply Z_mod_mult.
- unfold low_index, JB, grid in *. lia.
- unfold low_index, grid_count, JB, JLO, grid, slot28 in *. nia.
- induction ivs as [|[b s] rest IH]; [reflexivity|].
  cbn [region_free]. apply andb_true_iff. split.
  + apply Bool.negb_true_iff.
    destruct (iv_overlap (Z_to_bv 64 (j * grid)) (Z_to_bv 64 n) b s) eqn:HO; [|reflexivity].
    exfalso. apply HNOT. cbn [blocked512_all]. apply in_app_iff. left.
    exact (overlap_blocked512 b s j n HN HJS HO).
  + apply IH.
    * cbn [length ivs_bytes fst snd] in HC. pose proof (u64_bounds s).
      pose proof (div_superadd (bv_unsigned s) (ivs_bytes rest) grid grid_positive).
      assert (0 <= bv_unsigned s / grid) by (apply Z.div_pos; [pose proof (u64_bounds s); lia|exact grid_positive]).
      set (qs := bv_unsigned s / grid) in *.
      set (qr := ivs_bytes rest / grid) in *.
      set (qt := (bv_unsigned s + ivs_bytes rest) / grid) in *.
      clearbody qs qr qt. lia.
    * cbn [blocked512_all length] in HL |- *. rewrite length_app, Nat2Z.inj_add in HL.
      pose proof (blocked512_length n rest). exact H.
    * intro HIN. apply HNOT. cbn [blocked512_all]. apply in_app_iff. right. exact HIN.
Qed.

Corollary region_free_exists_low_std512 ivs n :
  0 < n <= 2 ^ 29 -> Z.of_nat (length ivs) <= 2 ^ 15 + 64 -> ivs_bytes ivs <= 2 ^ 36 ->
  exists a : word,
    bv_unsigned a mod page_size = 0 /\ 0x2aaaaab000 <= bv_unsigned a /\
    bv_unsigned a + n <= (JB + JLO) * slot28 /\ region_free ivs a (Z_to_bv 64 n) = true.
Proof.
intros HN HC HB. apply region_free_exists_low512; [exact HN|].
assert (ivs_bytes ivs / grid <= 2 ^ 16).
{ apply Z.div_le_upper_bound; [exact grid_positive|]. unfold grid. lia. }
unfold grid_count, JLO. lia.
Qed.
