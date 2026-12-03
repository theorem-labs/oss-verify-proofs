(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dview.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 80 of its 168 lines of code are new or changed and 222 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/ZG_dview.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section S.
Variable segs : list Segment.

Lemma av8_write : forall (m : mem) A a n i (b : byte) v,
  u8arr segs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> b = Z_to_bv 8 v ->
  u8arr segs (write_to_mem m (wa (A + i)) [b]) A (av8 (arr_set a i v) n).
Proof.
  intros m A a n i b v ARR Hi Hn ->. rewrite <- av8_upd by assumption.
  apply u8arr_write; [exact ARR|]. rewrite av8_length. lia.
Qed.

Lemma av16_write : forall (m : mem) A a n i (w : word) v,
  u16arr segs m A (av16 a n) -> 0 <= i < n -> n <= arr_len a -> le2 w = le2 (wz v) ->
  u16arr segs (write_to_mem m (wa (A + 2 * i)) (le2 w)) A (av16 (arr_set a i v) n).
Proof.
  intros m A a n i w v ARR Hi Hn E. rewrite <- av16_upd by assumption.
  unfold u16arr. rewrite <- (u16s_upd_le2 _ _ w (wz v) E).
  apply (u16arr_write segs); [exact ARR|]. rewrite av16_length. lia.
Qed.

Lemma av32_write : forall (m : mem) A a n i (w : word) v,
  u32arr segs m A (av32 a n) -> 0 <= i < n -> n <= arr_len a -> le4 w = le4 (wz v) ->
  u32arr segs (write_to_mem m (wa (A + 4 * i)) (le4 w)) A (av32 (arr_set a i v) n).
Proof.
  intros m A a n i w v ARR Hi Hn E. rewrite <- av32_upd by assumption.
  pose proof (u32arr_write segs m A (av32 a n) i w ARR ltac:(rewrite av32_length; lia)) as W.
  unfold u32arr in *. rewrite <- (u32s_upd_le4 _ _ w (wz v) E). rewrite upd_length in *. exact W.
Qed.

Lemma avct_write_fc : forall (m : mem) A fc dl n i (w : word) v,
  u16arr segs m A (avct fc dl n) -> 0 <= i < n -> n <= arr_len fc -> le2 w = le2 (wz v) ->
  u16arr segs (write_to_mem m (wa (A + 2 * (2 * i))) (le2 w)) A (avct (arr_set fc i v) dl n).
Proof.
  intros m A fc dl n i w v ARR Hi Hn E. rewrite <- avct_upd_fc by assumption.
  unfold u16arr. rewrite <- (u16s_upd_le2 _ _ w (wz v) E).
  apply (u16arr_write segs); [exact ARR|]. rewrite avct_length. lia.
Qed.

Lemma avct_write_dl : forall (m : mem) A fc dl n i (w : word) v,
  u16arr segs m A (avct fc dl n) -> 0 <= i < n -> n <= arr_len dl -> le2 w = le2 (wz v) ->
  u16arr segs (write_to_mem m (wa (A + 2 * (2 * i + 1))) (le2 w)) A (avct fc (arr_set dl i v) n).
Proof.
  intros m A fc dl n i w v ARR Hi Hn E. rewrite <- avct_upd_dl by assumption.
  unfold u16arr. rewrite <- (u16s_upd_le2 _ _ w (wz v) E).
  apply (u16arr_write segs); [exact ARR|]. rewrite avct_length. lia.
Qed.

Definition agree_iv (lo hi : Z) (m m' : mem) : Prop := forall a, lo <= a < hi -> m' (wa a) = m (wa a).

Lemma agree_iv_sub : forall lo hi lo' hi' m m', agree_iv lo hi m m' -> lo <= lo' -> hi' <= hi -> agree_iv lo' hi' m m'.
Proof. intros lo hi lo' hi' m m' H H1 H2 a Ha. apply H. lia. Qed.

Lemma agree_iv_trans : forall lo hi m1 m2 m3, agree_iv lo hi m1 m2 -> agree_iv lo hi m2 m3 -> agree_iv lo hi m1 m3.
Proof. intros lo hi m1 m2 m3 H1 H2 a Ha. rewrite (H2 a Ha). exact (H1 a Ha). Qed.

Lemma agree_iv_of_pw : forall (P : Z -> Prop) (m m' : mem) lo hi,
  (forall a : word, P (bv_unsigned a) -> m' a = m a) -> 0 <= lo -> hi <= 2^64 -> (forall x, lo <= x < hi -> P x) -> agree_iv lo hi m m'.
Proof.
  intros P m m' lo hi H Hlo Hhi HP a Ha. apply H. unfold wa. rewrite unsigned_lit by lia. apply HP. exact Ha.
Qed.

Lemma wview_agree1 : forall (m m' : mem) (a : word), m' a = m a -> wview segs m' a = wview segs m a.
Proof. intros m m' a H. unfold wview. rewrite H. reflexivity. Qed.

Lemma bytes_at_agree : forall (m m' : mem) A bs, bytes_at segs m A bs -> agree_iv A (A + Z.of_nat (length bs)) m m' -> bytes_at segs m' A bs.
Proof.
  intros m m' A bs (H1 & H2 & H) AG. split; [exact H1|]. split; [exact H2|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd. rewrite (AG (A + Z.of_nat i) ltac:(lia)). reflexivity.
Qed.

Lemma wr_at_agree : forall (m m' : mem) A n, wr_at segs m A n -> agree_iv A (A + n) m m' -> wr_at segs m' A n.
Proof.
  intros m m' A n (H1 & H2 & H) AG. split; [exact H1|]. split; [exact H2|].
  intros i Hi. rewrite (wview_agree1 m m' _ (AG (A + i) ltac:(lia))). exact (H i Hi).
Qed.

Lemma cells_at_agree : forall (m m' : mem) A cs, cells_at segs m A cs -> agree_iv A (A + Z.of_nat (cells_size cs)) m m' -> cells_at segs m' A cs.
Proof.
  intros m m' A cs [Hwf Hb] AG. split; [exact Hwf|]. apply (bytes_at_agree m); [exact Hb|]. rewrite cells_bytes_length by exact Hwf. exact AG.
Qed.

Lemma rw_cells_agree : forall (m m' : mem) A cs, rw_cells segs m A cs -> agree_iv A (A + Z.of_nat (cells_size cs)) m m' -> rw_cells segs m' A cs.
Proof.
  intros m m' A cs [Hc Hw] AG. split; [exact (cells_at_agree m m' A cs Hc AG)|]. apply (wr_at_agree m); assumption.
Qed.

Lemma u8arr_agree : forall (m m' : mem) A bs, u8arr segs m A bs -> agree_iv A (A + Z.of_nat (length bs)) m m' -> u8arr segs m' A bs.
Proof. intros m m' A bs [Hb Hw] AG. split; [apply (bytes_at_agree m)| apply (wr_at_agree m)]; assumption. Qed.

Lemma u16arr_agree : forall (m m' : mem) A ws, u16arr segs m A ws -> agree_iv A (A + 2 * Z.of_nat (length ws)) m m' -> u16arr segs m' A ws.
Proof.
  intros m m' A ws H AG. unfold u16arr in *. apply (u8arr_agree m); [exact H|].
  rewrite u16s_length. replace (Z.of_nat (2 * length ws)) with (2 * Z.of_nat (length ws)) by lia. exact AG.
Qed.

Lemma u32arr_agree : forall (m m' : mem) A ws, u32arr segs m A ws -> agree_iv A (A + 4 * Z.of_nat (length ws)) m m' -> u32arr segs m' A ws.
Proof.
  intros m m' A ws [Hb Hw] AG. split.
  - apply (bytes_at_agree m); [exact Hb|]. rewrite u32s_length. replace (Z.of_nat (4 * length ws)) with (4 * Z.of_nat (length ws)) by lia. exact AG.
  - apply (wr_at_agree m); assumption.
Qed.

Lemma agree_iv_munch : forall W (m m' : mem) lo hi, munch W m m' -> 0 <= lo -> hi <= 2^64 ->
  disjoint_from W lo (hi - lo) -> agree_iv lo hi m m'.
Proof.
  intros W m m' lo hi MU Hlo Hhi D a Ha.
  apply MU. rewrite wa_unsigned by lia. eapply disjoint_outside; [exact D| lia].
Qed.

Lemma agree_iv_of_munch : forall W (m m' : mem) A n, munch W m m' -> 0 <= A -> A + n <= 2^64 ->
  disjoint_from W A n -> agree_iv A (A + n) m m'.
Proof.
  intros W m m' A n MU HA Hn D. eapply agree_iv_munch; [exact MU| exact HA| exact Hn|].
  replace (A + n - A) with n by lia. exact D.
Qed.

Lemma u16arr_bound : forall (m : mem) A ws, u16arr segs m A ws -> 0 <= A /\ A + 2 * Z.of_nat (length ws) <= 2^64.
Proof. intros m A ws H. pose proof (u8arr_bound segs m A _ H) as B. rewrite u16s_length in B. lia. Qed.

Lemma u16arr_transport : forall W (m m' : mem) A ws,
  u16arr segs m A ws -> munch W m m' -> wmono segs m m' ->
  disjoint_from W A (2 * Z.of_nat (length ws)) -> u16arr segs m' A ws.
Proof.
  intros W m m' A ws H MU WM D. unfold u16arr in *. eapply u8arr_transport; eauto.
  rewrite u16s_length. replace (Z.of_nat (2 * length ws)) with (2 * Z.of_nat (length ws)) by lia. exact D.
Qed.

Lemma wr_at_app : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at segs m a (n1 + n2) <-> wr_at segs m a n1 /\ wr_at segs m (a + n1) n2.
Proof.
  intros m a n1 n2 H1 H2. unfold wr_at. split.
  - intros (Ha & Hb & H). repeat split; try lia.
    + intros i Hi. apply H. lia.
    + intros i Hi. replace (a + n1 + i) with (a + (n1 + i)) by lia. apply H. lia.
  - intros ((Ha & Hb & HA) & (Ha' & Hb' & HB)). repeat split; try lia.
    intros i Hi. destruct (Z.lt_ge_cases i n1).
    + apply HA. lia.
    + replace (a + i) with (a + n1 + (i - n1)) by lia. apply HB. lia.
Qed.

Lemma u8arr_app : forall (m : mem) A b1 b2,
  u8arr segs m A (b1 ++ b2) <-> u8arr segs m A b1 /\ u8arr segs m (A + Z.of_nat (length b1)) b2.
Proof.
  intros m A b1 b2. unfold u8arr. rewrite bytes_at_app, length_app, Nat2Z.inj_add, wr_at_app by lia. tauto.
Qed.

Lemma u8arr_sub_bytes : forall (m : mem) A bs (k n : nat), u8arr segs m A bs -> (k + n <= length bs)%nat ->
  bytes_at segs m (A + Z.of_nat k) (firstn n (skipn k bs)).
Proof.
  intros m A bs k n [Hb _] Hk.
  rewrite <- (firstn_skipn k bs) in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb].
  rewrite length_firstn, Nat.min_l in Hb by lia.
  rewrite <- (firstn_skipn n (skipn k bs)) in Hb. apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

Lemma u8arr_split3 : forall (m : mem) A bs (k n : nat), u8arr segs m A bs -> (k + n <= length bs)%nat ->
  u8arr segs m A (firstn k bs)
  /\ rw_cells segs m (A + Z.of_nat k) [CB n (firstn n (skipn k bs))]
  /\ u8arr segs m (A + Z.of_nat k + Z.of_nat n) (skipn (k + n) bs).
Proof.
  intros m A bs k n H Hk.
  rewrite <- (firstn_skipn k bs) in H. apply u8arr_app in H. destruct H as [H1 H2].
  rewrite length_firstn, Nat.min_l in H2 by lia.
  rewrite <- (firstn_skipn n (skipn k bs)) in H2. apply u8arr_app in H2. destruct H2 as [H2 H3].
  rewrite length_firstn, Nat.min_l in H3 by (rewrite length_skipn; lia). rewrite skipn_skipn in H3.
  replace (n + k)%nat with (k + n)%nat in H3 by lia.
  split; [exact H1|]. split; [|exact H3].
  apply rw_cells_of_u8arr in H2. rewrite length_firstn, Nat.min_l in H2 by (rewrite length_skipn; lia). exact H2.
Qed.

Lemma u8arr_join3 : forall (m : mem) A (b1 b2 b3 : list byte) (n : nat),
  u8arr segs m A b1 -> rw_cells segs m (A + Z.of_nat (length b1)) [CB n b2] ->
  u8arr segs m (A + Z.of_nat (length b1) + Z.of_nat n) b3 -> u8arr segs m A (b1 ++ b2 ++ b3).
Proof.
  intros m A b1 b2 b3 n H1 H2 H3. apply u8arr_app. split; [exact H1|].
  assert (E : length b2 = n) by (destruct H2 as [[[E _] _] _]; exact E).
  apply u8arr_app. split; [apply (u8arr_of_rw_cells segs _ _ n); exact H2|]. rewrite E. exact H3.
Qed.

Lemma u8arr_join3k : forall (m : mem) A (b1 b2 b3 : list byte) (k n : nat), length b1 = k ->
  u8arr segs m A b1 -> rw_cells segs m (A + Z.of_nat k) [CB n b2] ->
  u8arr segs m (A + Z.of_nat k + Z.of_nat n) b3 -> u8arr segs m A (b1 ++ b2 ++ b3).
Proof. intros m A b1 b2 b3 k n <-. apply u8arr_join3. Qed.

End S.
