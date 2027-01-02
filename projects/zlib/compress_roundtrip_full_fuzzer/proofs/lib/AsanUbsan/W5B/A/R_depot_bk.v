(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (NEW): from                    md5           *)
(** * W5B.A.R_depot_bk (              ,           ; ASan 1.4 depot, the bucket half).  DEV.
    With wild traces (RT_state wild_trace) a depot put may hash to any bucket, so depot_rep must pin the table cell of
    every bucket, not only the buckets of T_MAIN.  BK_ALL lists all 2^20 buckets.  It is a list only because
    R_depot_defs.depot_rep takes one: no proof computes it (it is Opaque after the two lemmas below), and every user
    gets membership from in_BK_ALL / in_BK_ALL_bkt.  RT_state then sets DEP_BK h1 := BK_ALL. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
Import ListNotations.
Open Scope Z_scope.

Definition BK_ALL : list Z := map Z.of_nat (seq 0 (Z.to_nat (2 ^ 20))).

(* The proofs below never let the kernel compare Z.to_nat (2 ^ 20) with another form of it: that would unfold it to
   a unary nat of 2^20 successors (a first draft that used cbn [Nat.add] here died with a kernel stack overflow). *)
Lemma in_BK_ALL : forall b, 0 <= b < 2 ^ 20 -> In b BK_ALL.
Proof.
  intros b Hb. unfold BK_ALL. apply in_map_iff. exists (Z.to_nat b). split; [apply Z2Nat.id; lia|].
  apply in_seq. split; [apply Nat.le_0_l|]. rewrite Nat.add_0_l. apply (proj1 (Z2Nat.inj_lt b (2 ^ 20) (proj1 Hb) ltac:(lia))).
  exact (proj2 Hb).
Qed.

Lemma in_BK_ALL_iff : forall b, In b BK_ALL <-> 0 <= b < 2 ^ 20.
Proof.
  intros b. split; [|apply in_BK_ALL]. unfold BK_ALL. intros H. apply in_map_iff in H as (k & E & I).
  apply in_seq in I. subst b. destruct I as [_ I]. rewrite Nat.add_0_l in I.
  apply Nat2Z.inj_lt in I. rewrite Z2Nat.id in I by lia. split; [apply Nat2Z.is_nonneg | exact I].
Qed.

Lemma in_BK_ALL_bkt : forall h, In (bkt h) BK_ALL.
Proof. intros h. apply in_BK_ALL. unfold bkt. apply Z.mod_pos_bound. lia. Qed.

#[global] Opaque BK_ALL.
