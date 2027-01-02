(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2027-01: the licence lines above are added from the deleted file
   projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Str_cpy.v,
   SHA-256 095e836b8ea83ea43a8aeb31506c4967ec20d63762d0b5fdf89c8c93cd5af403, with the same code but for load lines. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr Bytes.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import StrFun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma wr_at_app : forall segs m a n1 n2, (0 <= n1)%Z -> (0 <= n2)%Z ->
  wr_at segs m a (n1 + n2) <-> wr_at segs m a n1 /\ wr_at segs m (a + n1) n2.
Proof.
  intros segs m a n1 n2 H1 H2. unfold wr_at. split.
  - intros (Ha & Hb & H). repeat split; try lia.
    + intros i Hi. apply H. lia.
    + intros i Hi. replace (a + n1 + i)%Z with (a + (n1 + i))%Z by lia. apply H. lia.
  - intros ((Ha & Hb & HA) & (Ha' & Hb' & HB)). repeat split; try lia.
    intros i Hi. destruct (Z.lt_ge_cases i n1).
    + apply HA. lia.
    + replace (a + i)%Z with (a + n1 + (i - n1))%Z by lia. apply HB. lia.
Qed.

Lemma rw_cells_app : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <-> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  rewrite wr_at_app by lia. rewrite bytes_at_app.
  split.
  - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)).
    rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)).
    rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
Qed.

(* [comment removed for export] *)
Lemma rw_cells_CB_split_at : forall segs m A n bs k, (k <= n)%nat ->
  rw_cells segs m A [CB n bs] ->
  rw_cells segs m A [CB k (firstn k bs)] /\ rw_cells segs m (A + Z.of_nat k) [CB (n - k)%nat (skipn k bs)].
Proof.
  intros segs m A n bs k Hk H.
  pose proof (rw_cells_CB_length segs m A n bs H) as L.
  pose proof (rw_cells_split_CB segs m A [] n bs [] [k; (n - k)%nat] H ltac:(cbn; lia)) as H2.
  cbn [mk_CB_cells app] in H2.
  apply (proj1 (rw_cells_app segs m A [_] _)) in H2. destruct H2 as [Ha Hb].
  cbn [cells_size csize Nat.add] in Hb. rewrite Nat.add_0_r in Hb.
  split; [exact Ha|].
  replace (skipn k bs) with (firstn (n - k) (skipn k bs)); [exact Hb|].
  apply firstn_all2. rewrite skipn_length. lia.
Qed.

Lemma rw_cells_CB_join : forall segs m A k1 bs1 k2 bs2,
  rw_cells segs m A [CB k1 bs1] -> rw_cells segs m (A + Z.of_nat k1) [CB k2 bs2] ->
  rw_cells segs m A [CB (k1 + k2)%nat (bs1 ++ bs2)].
Proof.
  intros segs m A k1 bs1 k2 bs2 H1 H2.
  pose proof (rw_cells_CB_length segs m A k1 bs1 H1) as L1.
  pose proof (rw_cells_CB_length segs m _ k2 bs2 H2) as L2.
  assert (H : rw_cells segs m A ([CB k1 bs1] ++ [CB k2 bs2])).
  { apply (proj2 (rw_cells_app segs m A [_] [_])). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  pose proof (rw_cells_merge segs m A [] ([CB k1 bs1] ++ [CB k2 bs2]) []) as M.
  rewrite app_nil_r in M. cbn [app cells_size cells_bytes csize cbytes] in M.
  rewrite app_nil_r, Nat.add_0_r in M. apply M. exact H.
Qed.

(* [comment removed for export] *)

