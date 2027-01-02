(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (NEW): from                   md5           *)
(** * W5B.A.RT_depcnt (              ,           ; ASan 1.4 depot, r2: over RT_state's own dep_cnt / DEP_K0).
    The spike (r1         , GREEN       , its own copy of the two definitions) moved onto RT_state, where             
    placed dep_cnt as the 13th rt_wf conjunct.  The lemmas, unchanged:
    - [dep_cnt_init]: at RT_init's start state (credit = CREDIT0, live = [], one depot entry);
    - [dep_cnt_bounds_K], [dep_cnt_bounds31]: with 0 <= credit and d_tot <= K d_n (K <= 42; dep_inv gives K = 31), the
      two rt_wf range conjuncts d_n + 2 < 2^16 and d_tot + 255 < 2^20 follow (d_n <= 24,577);
    - [dep_cnt_malloc], [dep_cnt_alloc]: a live entry added, credit down by mcost n or by any k >= 2^26, d_n up by <= 1;
    - [dep_cnt_free]: live' = live_remove p live with p live, credit unchanged, d_n up by <= 1;
    - [dep_cnt_keep]: every other step (credit does not grow, live does not grow, d_n does not grow);
    - [dep_cnt_put], [dep_tot_put]: one depot put grows d_n by <= 1 and keeps d_tot <= K d_n for a trace of < K words. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
Import ListNotations.
Open Scope Z_scope.

Lemma mcost_ge26 : forall n, 2 ^ 26 <= mcost n.
Proof. intros n. unfold mcost. destruct (n <=? 64512) eqn:E; [lia|]. apply Z.leb_gt in E. lia. Qed.

Lemma dep_cnt_init : forall S, credit S = CREDIT0 -> live S = [] -> d_n (dep S) = 1 -> dep_cnt S.
Proof. intros S EC EL EN. unfold dep_cnt, DEP_K0. rewrite EC, EL, EN. cbn [length Z.of_nat]. lia. Qed.

(* Any trace cap up to 41 words (K <= 42) gives the two rt_wf range conjuncts from dep_cnt. *)
Lemma dep_cnt_bounds_K : forall (K : Z) S, dep_cnt S -> 0 <= credit S -> 0 <= K <= 42 ->
  d_tot (dep S) <= K * d_n (dep S) -> d_n (dep S) + 2 < 2 ^ 16 /\ d_tot (dep S) + 255 < 2 ^ 20.
Proof.
  intros K S H C KR T. unfold dep_cnt, DEP_K0, CREDIT0 in *.
  assert (L : 0 <= Z.of_nat (length (live S))) by lia.
  assert (N : d_n (dep S) <= 24577) by nia.
  assert (M : K * d_n (dep S) <= 42 * 24577) by nia.
  lia.
Qed.

Lemma dep_cnt_bounds31 : forall S, dep_cnt S -> 0 <= credit S -> dep_inv (dep S) ->
  d_n (dep S) + 2 < 2 ^ 16 /\ d_tot (dep S) + 255 < 2 ^ 20.
Proof. intros S H C (_ & _ & _ & T). exact (dep_cnt_bounds_K 31 S H C ltac:(lia) T). Qed.

(* live_remove is the stdpp filter (RT_iface l.259), so its length fact is stdpp length_filter_lt. *)
Lemma live_remove_lt : forall (p : Z) (l : list (Z * Z)), In p (map fst l) ->
  (length (live_remove p l) < length l)%nat.
Proof.
  intros p l Hin. apply in_map_iff in Hin as ([a b] & E & I). cbn [fst] in E. subst a.
  unfold live_remove. apply (stdpp.list_basics.list.length_filter_lt _ l (p, b)).
  - apply stdpp.base.list_elem_of_In. exact I.
  - intros H. cbv beta in H. cbn [fst] in H. rewrite Z.eqb_refl in H. simpl in H. exact H.
Qed.

Lemma dep_cnt_alloc : forall S S' (e : Z * Z) (k : Z), dep_cnt S -> 2 ^ 26 <= k ->
  credit S' = credit S - k -> live S' = e :: live S -> d_n (dep S') <= d_n (dep S) + 1 -> dep_cnt S'.
Proof.
  intros S S' e k H Hk EC EL EN. unfold dep_cnt in *. rewrite EC, EL. cbn [length]. rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma dep_cnt_malloc : forall S S' (p n : Z), dep_cnt S ->
  credit S' = credit S - mcost n -> live S' = (p, n) :: live S -> d_n (dep S') <= d_n (dep S) + 1 -> dep_cnt S'.
Proof. intros S S' p n H EC EL EN. exact (dep_cnt_alloc S S' (p, n) (mcost n) H (mcost_ge26 n) EC EL EN). Qed.

Lemma dep_cnt_free : forall S S' (p : Z), dep_cnt S ->
  credit S' = credit S -> live S' = live_remove p (live S) -> In p (map fst (live S)) ->
  d_n (dep S') <= d_n (dep S) + 1 -> dep_cnt S'.
Proof.
  intros S S' p H EC EL IP EN. unfold dep_cnt in *. rewrite EC, EL.
  pose proof (live_remove_lt p (live S) IP) as LT. lia.
Qed.

Lemma dep_cnt_keep : forall S S', dep_cnt S ->
  credit S' <= credit S -> (length (live S') <= length (live S))%nat -> d_n (dep S') <= d_n (dep S) -> dep_cnt S'.
Proof. intros S S' H EC EL EN. unfold dep_cnt in *. lia. Qed.

Lemma dep_cnt_put : forall (D : depot) (tr : list Z), d_n (fst (depot_put D tr)) <= d_n D + 1.
Proof. exact depot_put_n. Qed.

(* The d_tot half: d_tot <= K d_n survives an insert of a trace of at most K - 1 words (a miss adds length tr + 1 to
   d_tot and 1 to d_n; a hit changes nothing).  dep_inv takes K = 31 (wild traces have at most 30 words). *)
Lemma dep_tot_put : forall (K : Z) (D : depot) (tr : list Z), d_tot D <= K * d_n D -> Z.of_nat (length tr) + 1 <= K ->
  d_tot (fst (depot_put D tr)) <= K * d_n (fst (depot_put D tr)).
Proof.
  intros K D tr H L. unfold depot_put. cbv zeta.
  destruct (find_of (d_hs D) (depot_hash tr) =? 0); cbn [fst]; [|exact H].
  unfold d_n in *. cbn [d_hs d_tot]. rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add. nia.
Qed.
