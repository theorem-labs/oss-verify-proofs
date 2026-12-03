(*         (zlib 1.4,           , HAND-OFF ZdCopy-P): the P twin of             's 1.4                  (        ) by
   the image's module renames only (                 DPImg, ZiCopyWalkPLem, ZdCopyRawP). The U text's comment follows. *)
(* (U) zlib 1.4 (                       ): dc_beq's cases on D35's 35-cell record.
   unit-d (Part D, deflateCopy U,           ): deflateCopy LAYER D, part 1: the copy's bytes. deflateCopy's struct is a
   memcpy of the source's with ten fields rewritten (strm, pending_buf, pending_out, window, prev, head, the three
   descriptors' dyn_tree, sym_buf), and its arrays are memcpys of the source's. Here: memory facts carry across such a
   shifted copy ([bytes_at_shift], [cell_shift], [cells_shift]), and the copy's struct reads as the source's outside
   the ten fields ([dc_beq], from Layer A's two cell lists). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdCopyRawP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** facts across a shifted copy: the bytes at [a' + i] in m' read as those at [a + i] in m *)

Lemma bytes_at_shift : forall (m m' : mem) a a' bs, bytes_at psegs m a bs ->
  (forall i, 0 <= i < Z.of_nat (length bs) -> mrd psegs m' (wa (a' + i)) = mrd psegs m (wa (a + i))) ->
  0 <= a' -> a' + Z.of_nat (length bs) <= 2^64 -> bytes_at psegs m' a' bs.
Proof.
  intros m m' a a' bs (H0 & H1 & H) EQ A0 A1. split; [exact A0|]. split; [exact A1|].
  intros i Hi. rewrite EQ by lia. apply H. exact Hi.
Qed.

Lemma cell_shift : forall (m m' : mem) a a' w v, MemRel.cell psegs m a w v ->
  (forall i, 0 <= i < Z.of_nat w -> mrd psegs m' (wa (a' + i)) = mrd psegs m (wa (a + i))) ->
  0 <= a -> a + Z.of_nat w <= 2^64 -> 0 <= a' -> a' + Z.of_nat w <= 2^64 -> MemRel.cell psegs m' a' w v.
Proof.
  intros m m' a a' w v C EQ A0 A1 B0 B1.
  apply CellBridge.cell_ov in C. apply CellBridge.cell_ov.
  change (Z_to_bv 64 a) with (wa a) in *. change (Z_to_bv 64 a') with (wa a').
  assert (LEN : length (Z_to_le_bytes w v) = w) by apply length_Z_to_le_bytes.
  pose proof (CellBridge.ov_bytes_at psegs m (Z_to_le_bytes w v) a A0 ltac:(rewrite LEN; lia) ltac:(rewrite LEN; exact C)) as B.
  assert (B' : bytes_at psegs m' a' (Z_to_le_bytes w v))
    by (eapply bytes_at_shift; [exact B | rewrite LEN; exact EQ | exact B0 | rewrite LEN; exact B1]).
  pose proof (bytes_at_ov_read psegs m' a' (Z_to_le_bytes w v) 0 w B' ltac:(rewrite LEN; lia)) as R.
  rewrite Z.add_0_r in R. cbn [skipn] in R. rewrite firstn_all2 in R; [exact R|]. rewrite ?skipn_O, LEN. lia.
Qed.

(** a region [lo, lo + len) of m read at [lo + d, lo + len + d) of m' *)
Definition shifted (m m' : mem) (lo len d : Z) : Prop :=
  forall x, lo <= x < lo + len -> mrd psegs m' (wa (x + d)) = mrd psegs m (wa x).

Lemma cell_shifted : forall (m m' : mem) lo len d a w v, MemRel.cell psegs m a w v -> shifted m m' lo len d ->
  lo <= a -> a + Z.of_nat w <= lo + len -> 0 <= a -> a + Z.of_nat w <= 2^64 -> 0 <= a + d -> a + d + Z.of_nat w <= 2^64 ->
  MemRel.cell psegs m' (a + d) w v.
Proof.
  intros m m' lo len d a w v C SH L1 L2 A0 A1 B0 B1. eapply cell_shift; [exact C| | lia | lia | lia | lia].
  intros i Hi. replace (a + d + i) with ((a + i) + d) by lia. apply SH. lia.
Qed.

Lemma cells_shifted : forall (m m' : mem) lo len d P stride w n f, MemRel.cells psegs m P stride w n f ->
  shifted m m' lo len d -> 0 <= lo -> lo + len <= 2^64 -> 0 <= lo + d -> lo + len + d <= 2^64 -> 0 <= stride -> lo <= P ->
  (n <= 0 \/ P + stride * (n - 1) + Z.of_nat w <= lo + len) ->
  MemRel.cells psegs m' (P + d) stride w n f.
Proof.
  intros m m' lo len d P stride w n f C SH L0 L1 D0 D1 St LP LE i Hi.
  assert (Pi : lo <= P + stride * i) by nia.
  assert (Pe : P + stride * i + Z.of_nat w <= lo + len) by (destruct LE as [LE|LE]; [lia| nia]).
  replace (P + d + stride * i) with ((P + stride * i) + d) by lia.
  eapply cell_shifted; [exact (C i Hi) | exact SH | lia | lia | lia | lia | lia | lia].
Qed.

(* ===================================================================== *)
(** ** the copy's struct against the source's: equal outside the ten rewritten fields *)

(** the offsets deflateCopy rewrites in the copy: strm, pending_buf, pending_out, window, prev / head, the three
    dyn_tree pointers, sym_buf *)
Definition dc_chg (i : Z) : Prop :=
  (0 <= i < 8) \/ (16 <= i < 24) \/ (32 <= i < 40) \/ (96 <= i < 104) \/ (112 <= i < 128)
  \/ (2904 <= i < 2912) \/ (2928 <= i < 2936) \/ (2952 <= i < 2960) \/ (5888 <= i < 5896).

Lemma dc_cells_sizeZ : forall c, Z.of_nat (cells_size (dc_cells c)) = 5968.
Proof. intros c. rewrite dc_cells_size. reflexivity. Qed.

(** one piece of a cell list, read byte by byte *)
Lemma read_piece : forall (m : mem) A cs k c j, rw_cells psegs m A cs -> cell_at cs k = Some c -> (j < csize c)%nat ->
  0 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  mrd psegs m (wa (A + Z.of_nat k + Z.of_nat j)) = nth_error (cbytes c) j.
Proof.
  intros m A cs k c j H C J A0 A1.
  pose proof (rw_cells_read psegs m A cs k c H C) as R.
  pose proof (cell_at_bound cs k c C) as B.
  assert (LEN : length (cbytes c) = csize c).
  { pose proof (rw_cells_wf _ _ _ H) as W. destruct (cell_at_split cs k c c C) as (pre & post & E & _ & _).
    rewrite E, cells_wf_app in W. destruct W as [_ [Wc _]]. apply cbytes_length. exact Wc. }
  pose proof (CellBridge.ov_bytes_at psegs m (cbytes c) (A + Z.of_nat k) ltac:(lia) ltac:(rewrite LEN; lia)
                ltac:(rewrite LEN; exact R)) as BA.
  destruct BA as (_ & _ & BA). apply BA. rewrite LEN. exact J.
Qed.

(** the copy's struct reads as the source's at every offset outside the ten rewritten fields *)
Lemma dc_beq : forall (m m' : mem) S NS c strm pb po win prv hd ld dd bd sb i,
  rw_cells psegs m S (dc_cells c) -> rw_cells psegs m' NS (dc_cells (dc_set c strm pb po win prv hd ld dd bd sb)) ->
  0 <= S -> S + 5968 <= 2^64 -> 0 <= NS -> NS + 5968 <= 2^64 -> 0 <= i < 5968 -> ~ dc_chg i ->
  mrd psegs m' (wa (NS + i)) = mrd psegs m (wa (S + i)).
Proof.
  intros m m' S NS c strm pb po win prv hd ld dd bd sb i H H' S0 SH N0 NH Hi NC. unfold dc_chg in NC.
  assert (P : forall o c0, cell_at (dc_cells c) (Z.to_nat o) = Some c0 ->
                cell_at (dc_cells (dc_set c strm pb po win prv hd ld dd bd sb)) (Z.to_nat o) = Some c0 ->
                0 <= o -> o <= i < o + Z.of_nat (csize c0) -> mrd psegs m' (wa (NS + i)) = mrd psegs m (wa (S + i))).
  { intros o c0 C1 C2 O0 Oi.
    replace i with (Z.of_nat (Z.to_nat o) + Z.of_nat (Z.to_nat (i - o))) by lia. rewrite !Z.add_assoc.
    rewrite (read_piece m' NS _ _ c0 _ H' C2) by (first [lia | rewrite dc_cells_sizeZ; lia]).
    rewrite (read_piece m S _ _ c0 _ H C1) by (first [lia | rewrite dc_cells_sizeZ; lia]).
    reflexivity. }
  assert (CASES : (8 <= i < 12) \/ (12 <= i < 16) \/ (24 <= i < 32) \/ (40 <= i < 48) \/ (48 <= i < 80) \/ (80 <= i < 84) \/ (84 <= i < 96) \/ (104 <= i < 112) \/ (128 <= i < 132) \/ (132 <= i < 136) \/ (136 <= i < 172) \/ (172 <= i < 176) \/ (176 <= i < 2904) \/ (2912 <= i < 2928) \/ (2936 <= i < 2952) \/ (2960 <= i < 3008) \/ (3008 <= i < 5888) \/ (5896 <= i < 5900) \/ (5900 <= i < 5904) \/ (5904 <= i < 5932) \/ (5932 <= i < 5936) \/ (5936 <= i < 5952) \/ (5952 <= i < 5960) \/ (5960 <= i < 5964) \/ (5964 <= i < 5968)) by lia.
  destruct CASES as [X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|[X|X]]]]]]]]]]]]]]]]]]]]]]]].
  - eapply (P 8 (C4 (Z_to_bv 64 (c_st c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 12 (CB 4 (c_b1 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 24 (CB 8 (c_b2 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 40 (C8 (Z_to_bv 64 (c_pn c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 48 (CB 32 (c_b3 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 80 (C4 (Z_to_bv 64 (c_ws c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 84 (CB 12 (c_b4 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 104 (CB 8 (c_b5 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 128 (CB 4 (c_b6 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 132 (C4 (Z_to_bv 64 (c_hs c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 136 (CB 36 (c_b6a c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 172 (C4 (Z_to_bv 64 (c_ss c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 176 (CB 2728 (c_b7 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 2912 (CB 16 (c_b8 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 2936 (CB 16 (c_b9 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 2960 (CB 48 (c_b10 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 3008 (CB 2880 (c_b11 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5896 (C4 (Z_to_bv 64 (c_lb c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5900 (C4 (Z_to_bv 64 (c_sn c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5904 (CB 28 (c_b12 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5932 (C4 (Z_to_bv 64 (c_ins c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5936 (CB 16 (c_b13 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5952 (C8 (Z_to_bv 64 (c_hw c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5960 (C4 (Z_to_bv 64 (c_sl c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5964 (CB 4 (c_b14 c))); [reflexivity | reflexivity | lia | cbn; lia].
Qed.

(** the struct as [shifted] outside the rewritten fields *)
Lemma dc_shifted_out : forall (m m' : mem) S NS c strm pb po win prv hd ld dd bd sb x,
  rw_cells psegs m S (dc_cells c) -> rw_cells psegs m' NS (dc_cells (dc_set c strm pb po win prv hd ld dd bd sb)) ->
  0 <= S -> S + 5968 <= 2^64 -> 0 <= NS -> NS + 5968 <= 2^64 -> S <= x < S + 5968 -> ~ dc_chg (x - S) ->
  mrd psegs m' (wa (x + (NS - S))) = mrd psegs m (wa x).
Proof.
  intros m m' S NS c strm pb po win prv hd ld dd bd sb x H H' S0 SH N0 NH Hx NC.
  replace (x + (NS - S)) with (NS + (x - S)) by lia. replace x with (S + (x - S)) at 2 by lia.
  eapply dc_beq; [exact H | exact H' | lia | lia | lia | lia | lia | exact NC].
Qed.
