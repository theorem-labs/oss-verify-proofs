(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 38 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanCtrlProps.v, SHA-256
   0f07532149c1a3b4ccc8c69c2bcedcb74eaeea357456a7364f4012e088ad0cb1; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanCtrlProps.v, SHA-256
   be55bef5933ebec6d10e324fb3c87ebb00d4e9a3e240ea2ebd4411fde5c93e41; with the module paths of this target. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl_data.
Import AsanCtrl_data.AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
Unset Lia Cache.
Unset Nia Cache.
Import ListNotations.
Local Open Scope Z_scope.


From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Fixpoint zseq (lo : Z) (n : nat) : list Z :=
  match n with O => [] | S m => lo :: zseq (lo + 1) m end.

Lemma zseq_spec : forall n lo x, In x (zseq lo n) <-> lo <= x < lo + Z.of_nat n.
Proof.
  induction n; intros; simpl.
  - split; [intros []|lia].
  - rewrite Nat2Z.inj_succ. rewrite IHn. lia.
Qed.

Lemma forallb_zseq : forall (p : Z -> bool) lo n,
  forallb p (zseq lo n) = true -> forall x, lo <= x < lo + Z.of_nat n -> p x = true.
Proof.
  intros p lo n H x Hx. rewrite forallb_forall in H. apply H. apply zseq_spec. exact Hx.
Qed.

Definition prim_ok (n : Z) : bool :=
  let c := class_id (needed_size n) in
  (0 <=? rz_log n) && (rz_log n <=? 7) && (rz_size n =? 16 * 2 ^ rz_log n)
  && Bool.eqb (is_primary n) (n <=? 64512)
  && (if is_primary n then (1 <=? c) && (c <=? 30) && (needed_size n <=? size_of_class c) && (32 <=? size_of_class c)
                          && (size_of_class c <=? 65536) && (2 <=? max_cached c) && (max_cached c <=? 16)
                          && (max_cached c / 2 * size_of_class c <=? K_USER_MAP) && (Z.even (max_cached c))
      else (needed_size n =? rup (Z.max n 8) 8 + 2 * 2048)).

Definition prim_ok_fast (n : Z) : bool :=
  let ns := needed_size n in
  let c := class_id ns in
  let rl := rz_log n in
  let ip := is_primary n in
  let sc := size_of_class c in
  let mc := max_cached c in
  (0 <=? rl) && (rl <=? 7) && (rz_size n =? 16 * 2 ^ rl)
  && Bool.eqb ip (n <=? 64512)
  && (if ip then (1 <=? c) && (c <=? 30) && (ns <=? sc) && (32 <=? sc)
                 && (sc <=? 65536) && (2 <=? mc) && (mc <=? 16)
                 && (mc / 2 * sc <=? K_USER_MAP) && (Z.even mc)
      else (ns =? rup (Z.max n 8) 8 + 2 * 2048)).
Lemma prim_ok_fast_eq : forall n, prim_ok_fast n = prim_ok n.
Proof. intro n. reflexivity. Qed.
Lemma prim_ok_fast_range : forallb prim_ok_fast (zseq 0 (Z.to_nat 70000)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma prim_ok_range : forallb prim_ok (zseq 0 (Z.to_nat 70000)) = true.
Proof. apply forallb_forall. intros x Hx. rewrite <- prim_ok_fast_eq. exact (proj1 (forallb_forall _ _) prim_ok_fast_range x Hx). Qed.

Lemma prim_facts : forall n, 0 <= n < 70000 -> prim_ok n = true.
Proof. intros. apply (forallb_zseq prim_ok 0 (Z.to_nat 70000) prim_ok_range). rewrite Z2Nat.id; lia. Qed.

Lemma is_primary_iff : forall n, 0 <= n < 70000 -> is_primary n = (n <=? 64512).
Proof.
  intros n H. pose proof (prim_facts n H) as P. unfold prim_ok in P. cbn zeta in P.
  repeat rewrite Bool.andb_true_iff in P.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with Hb : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in Hb; exact Hb end.
Qed.

Lemma rz_log_range : forall n, 0 <= rz_log n <= 7.
Proof. intros. unfold rz_log. repeat (destruct (_ <=? _)); lia. Qed.

Lemma rup8_ge : forall m, 0 <= m -> m <= rup m 8.
Proof.
  intros m Hm. unfold rup.
  pose proof (Z.div_mod (m + 8 - 1) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (m + 8 - 1) 8 ltac:(lia)). lia.
Qed.

Lemma large_not_primary : forall n, 64512 < n -> is_primary n = false.
Proof.
  intros n H. unfold is_primary, needed0, K_MAX_SIZE. apply Z.leb_gt.
  assert (Hr : rz_log n = 7).
  { unfold rz_log.
    rewrite (proj2 (Z.leb_gt n 48)) by lia. rewrite (proj2 (Z.leb_gt n 96)) by lia.
    rewrite (proj2 (Z.leb_gt n 448)) by lia. rewrite (proj2 (Z.leb_gt n 3968)) by lia.
    rewrite (proj2 (Z.leb_gt n 16128)) by lia. rewrite (proj2 (Z.leb_gt n 32256)) by lia.
    rewrite (proj2 (Z.leb_gt n 64512)) by lia. reflexivity. }
  unfold rz_size. rewrite Hr. change (Z.shiftl 16 7) with 2048.
  unfold rounded_size. pose proof (rup8_ge (Z.max n 8) ltac:(lia)). lia.
Qed.

Lemma primary_class_facts : forall n, 0 <= n -> is_primary n = true ->
  let c := class_id (needed_size n) in
  1 <= c <= 30 /\ needed_size n <= size_of_class c /\ 32 <= size_of_class c <= 65536
  /\ 2 <= max_cached c <= 16 /\ max_cached c / 2 * size_of_class c <= K_USER_MAP /\ Z.even (max_cached c) = true.
Proof.
  intros n Hn Hp.
  assert (n < 70000) by (destruct (Z_lt_dec n 70000); auto; rewrite large_not_primary in Hp; [discriminate|lia]).
  pose proof (prim_facts n ltac:(lia)) as P. unfold prim_ok in P. cbn zeta in P. rewrite Hp in P.
  repeat rewrite Bool.andb_true_iff in P.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with Hb : (_ <=? _) = true |- _ => apply Z.leb_le in Hb end.
  cbn zeta. repeat split; auto; lia.
Qed.

Definition cls_ok2 (n : Z) : bool :=
  let ns := needed_size n in
  let sc := size_of_class (class_id ns) in
  is_primary n && (sc <=? 2 * n + 128) && (ns <=? sc).
Lemma cls_ok2_range : forallb cls_ok2 (zseq 0 (Z.to_nat 64513)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma class_size_bound : forall n, 0 <= n <= 64512 ->
  is_primary n = true /\ size_of_class (class_id (needed_size n)) <= 2 * n + 128 /\ needed_size n <= size_of_class (class_id (needed_size n)).
Proof.
  intros n Hn. pose proof (forallb_zseq cls_ok2 0 (Z.to_nat 64513) cls_ok2_range n ltac:(rewrite Z2Nat.id; lia)) as H.
  unfold cls_ok2 in H. cbv zeta in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  split; [exact H1|]. split; [apply Z.leb_le; exact H2 | apply Z.leb_le; exact H3].
Qed.

Lemma poison0_small : forall R (a s : Z) (k : AM R), a mod 8 = 0 -> 0 <= s < 524288 -> poison0 a s k = k.
Proof. intros. reflexivity. Qed.

Lemma rup_small : forall x a, 0 < a -> 0 < x <= a -> rup x a = a.
Proof.
  intros x a Ha Hx. unfold rup.
  assert (E : (x + a - 1) / a = 1) by (symmetry; apply Z.div_unique with (r := x - 1); lia).
  rewrite E. lia.
Qed.


Section Totality.
Variable AV : list (Z * Z).
Variable ATOP : Z.
Hypothesis HATOP : ALLOC_TOP_MIN <= ATOP <= 2^47.

Lemma fixed_answer_ok_self : forall a, fixed_answer_ok a a = true.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold fixed_answer_ok. rewrite Z.eqb_refl. apply orb_true_r. Qed.

Lemma carve_enough_nomap : forall mapped alloc size req,
  0 < size -> 0 <= alloc -> 0 <= req -> alloc + req * size <= mapped -> (mapped - alloc) / size >= req.
Proof using . ltac2:(PinC.pin_clear []). intros. apply Z.le_ge. apply Z.div_le_lower_bound; [lia|nia]. Qed.


Lemma get_put_eq : forall st c r, get_cls (put_cls c r st) c = r.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold get_cls, put_cls, set_cls; simpl. rewrite lookup_insert_eq.
  reflexivity. Qed.
Lemma get_put_ne : forall st c c' r, c <> c' -> get_cls (put_cls c r st) c' = get_cls st c'.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold get_cls, put_cls, set_cls; simpl. rewrite lookup_insert_ne;
  auto. Qed.
Lemma max_count_put : forall st c r c', max_count (put_cls c r st) c' = max_count st c'.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma get_cls_init_cache : forall st c, get_cls (init_cache st) c = get_cls st c.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.
Lemma max_count_init_cache : forall st c, max_count (init_cache st) c = max_cached c.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold init_cache, max_count. destruct (a_cinit st) eqn:E; [rewrite
  E|]; reflexivity. Qed.

Lemma rup_ge : forall x a, 0 < a -> x <= rup x a.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold rup. pose proof (Z.div_mod (x + a - 1) a ltac:(lia)). pose proof
  (Z.mod_pos_bound (x + a - 1) a ltac:(lia)). lia. Qed.
Lemma rup_le : forall x a, 0 < a -> rup x a <= x + a - 1.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold rup. pose proof (Z.div_mod (x + a - 1) a ltac:(lia)). pose proof
  (Z.mod_pos_bound (x + a - 1) a ltac:(lia)). lia. Qed.

Lemma rup_freearr_bounds : forall x, 0 <= x -> 0 <= rup x K_FREEARR_MAP <= x + K_FREEARR_MAP.
Proof using . ltac2:(PinC.pin_clear []).
  intros. unfold rup, K_FREEARR_MAP.
  pose proof (Z.div_mod (x + 262144 - 1) 262144 ltac:(lia)). pose proof (Z.mod_pos_bound (x + 262144 - 1) 262144 ltac:(lia)).
  pose proof (Z.div_pos (x + 262144 - 1) 262144 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma carve_facts : forall x size, 0 < size -> 0 <= x ->
  0 <= x / size /\ 0 <= x / size * size <= x /\ x - x / size * size < size.
Proof using . ltac2:(PinC.pin_clear []).
  intros x size Hs Hx. pose proof (Z.div_pos x size Hx Hs).
  rewrite (Z.mul_comm (x / size) size). pose proof (Z.div_mod x size ltac:(lia)). pose proof (Z.mod_pos_bound x size ltac:(lia)). lia.
Qed.

Lemma sec_map_size_bounds : forall n, 64512 < n <= 2^40 -> n + 4096 <= sec_map_size n <= n + 4096 + 4096 + 4096 + 8.
Proof using . ltac2:(PinC.pin_clear []).
  intros n Hn. unfold sec_map_size, needed_size. rewrite large_not_primary by lia. unfold needed0, rounded_size.
  assert (Hr : rz_size n = 2048).
  { unfold rz_size, rz_log. repeat (rewrite (proj2 (Z.leb_gt _ _)) by lia). reflexivity. }
  rewrite Hr. pose proof (rup_ge (Z.max n 8) 8 ltac:(lia)). pose proof (rup_le (Z.max n 8) 8 ltac:(lia)).
  pose proof (rup_ge (rup (Z.max n 8) 8 + 2048 + 2048) PG ltac:(unfold PG; lia)). pose proof (rup_le (rup (Z.max n 8) 8 + 2048 + 2048) PG ltac:(unfold PG; lia)).
  unfold PG in *. lia.
Qed.

End Totality.


