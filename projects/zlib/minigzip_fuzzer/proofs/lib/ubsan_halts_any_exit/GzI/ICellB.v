(* GzI.ICellB (       , gzio H1d D1p, 2026-11-02): the line's Lib/CellBridge (aa8a8fa7) on gzio's tree, the only change
   being that gzio's Lib/PropExec re-exports Common/PropExec, so the converse's rdn / ov_rdn are named from there (two
   names). It does not replace a line file: the line's Lib/CellBridge stays as it is. The line's text follows.
                (Part D, M4): the bridge between the example_flush tree's E1 memory facts
   (E1.MemRel.cell segs m a w v : the w little-endian bytes at a, read through the overlay) and the kit DU
   framework's cell lists (Lib.Step.rw_cells / ro_cells segs m A [C8 ..; C4 ..; C2 ..; C1 ..]).
   Both read the same overlay: ov_read_bytes = rdn (PropExec.ov_rdn, proved in both PropExec copies), and wa = zw =
   Z_to_bv 64, so the bridge is plumbing. Walks that consume B3-converted representation facts (DS6u, IRep6, ...)
   state their contracts with rw_cells and finish with these lemmas. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState Mem Cells Step.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require SymEx2Expr MemRel.
Import ListNotations.
Open Scope Z_scope.

Section Bridge.
Variable segs : list Segment.

(** E1's cell is exactly an overlay read of the little-endian encoding. *)
Lemma cell_ov : forall m a w v,
  MemRel.cell segs m a w v <-> ov_read_bytes segs m (Z_to_bv 64 a) w = Some (Z_to_le_bytes w v).
Proof.
  intros m a w v. unfold MemRel.cell, SymEx2Expr.zw.
  rewrite <- OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.ov_rdn. reflexivity.
Qed.

(** From the DU framework's cell lists to E1 cells (one cell at the list head). *)
Lemma rw_cells_C8_cell : forall m a x, rw_cells segs m a [C8 x] -> MemRel.cell segs m a 8 (bv_unsigned x).
Proof.
  intros m a x H. apply cell_ov.
  pose proof (rw_cells_read segs m a [C8 x] 0 (C8 x) H eq_refl) as R.
  rewrite Z.add_0_r in R. exact R.
Qed.

Lemma rw_cells_C4_cell : forall m a x, rw_cells segs m a [C4 x] -> MemRel.cell segs m a 4 (bv_unsigned x).
Proof.
  intros m a x H. apply cell_ov.
  pose proof (rw_cells_read segs m a [C4 x] 0 (C4 x) H eq_refl) as R.
  rewrite Z.add_0_r in R. exact R.
Qed.

Lemma ro_cells_C8_cell : forall m a x, ro_cells segs m a [C8 x] -> MemRel.cell segs m a 8 (bv_unsigned x).
Proof.
  intros m a x H. apply cell_ov.
  pose proof (ro_cells_read segs m a [C8 x] 0 (C8 x) H eq_refl) as R.
  rewrite Z.add_0_r in R. exact R.
Qed.

Lemma ro_cells_C4_cell : forall m a x, ro_cells segs m a [C4 x] -> MemRel.cell segs m a 4 (bv_unsigned x).
Proof.
  intros m a x H. apply cell_ov.
  pose proof (ro_cells_read segs m a [C4 x] 0 (C4 x) H eq_refl) as R.
  rewrite Z.add_0_r in R. exact R.
Qed.

(** The converse direction (2026-10-26, for             's ZdPendU): an in-range overlay read is a [bytes_at], so an
    E1 cell is a one-cell [ro_cells] list. (The walker carries ro_cells / rw_cells across stores; it drops raw reads.) *)
Lemma ov_bytes_at : forall m bs a, 0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  ov_read_bytes segs m (wa a) (length bs) = Some bs -> bytes_at segs m a bs.
Proof.
  intros m bs. induction bs as [|b bs IH]; intros a Ha Hlen H.
  - split; [exact Ha|]. split; [exact Hlen|]. intros i Hi. cbn in Hi. lia.
  - cbn [length] in H, Hlen. rewrite OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Common.PropExec.ov_rdn, rdn_unfold in H.
    destruct (mrd segs m (wa a)) as [x|] eqn:Ex; [|discriminate].
    destruct (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Common.PropExec.rdn segs m (wa a + 1) (length bs)) as [r|] eqn:Er;
      [|discriminate].
    injection H as -> ->.
    rewrite wa_succ, <- OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Common.PropExec.ov_rdn in Er.
    destruct (IH (a + 1) ltac:(lia) ltac:(lia) Er) as (_ & _ & IHi).
    split; [exact Ha|]. split; [cbn [length]; exact Hlen|].
    intros [|i] Hi.
    + cbn [nth_error]. rewrite Z.add_0_r. exact Ex.
    + cbn [nth_error]. cbn [length] in Hi. rewrite <- (IHi i) by lia.
      f_equal. f_equal. lia.
Qed.

Lemma le8_Z_to_bv : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 8 v 64). lia.
Qed.

Lemma le4_Z_to_bv : forall v, le4 (Z_to_bv 64 v) = Z_to_le_bytes 4 v.
Proof.
  intros v. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 4 v 64). lia.
Qed.

Lemma le2_Z_to_bv : forall v, le2 (Z_to_bv 64 v) = Z_to_le_bytes 2 v.
Proof.
  intros v. unfold le2. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Z_to_le_bytes_mod 2 v 64). lia.
Qed.

Lemma cell_ro_cells_C8 : forall m a v, MemRel.cell segs m a 8 v -> 0 <= a -> a + 8 <= 2^64 ->
  ro_cells segs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v H Ha Hb. apply cell_ov in H. change (Z_to_bv 64 a) with (wa a) in H.
  unfold ro_cells, cells_at. split; [cbn; tauto|].
  cbn [cells_bytes cbytes]. rewrite app_nil_r, le8_Z_to_bv.
  apply ov_bytes_at; rewrite ?length_Z_to_le_bytes; [exact Ha| cbn; lia| exact H].
Qed.

Lemma cell_ro_cells_C4 : forall m a v, MemRel.cell segs m a 4 v -> 0 <= a -> a + 4 <= 2^64 ->
  ro_cells segs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v H Ha Hb. apply cell_ov in H. change (Z_to_bv 64 a) with (wa a) in H.
  unfold ro_cells, cells_at. split; [cbn; tauto|].
  cbn [cells_bytes cbytes]. rewrite app_nil_r, le4_Z_to_bv.
  apply ov_bytes_at; rewrite ?length_Z_to_le_bytes; [exact Ha| cbn; lia| exact H].
Qed.

Lemma cell_ro_cells_C2 : forall m a v, MemRel.cell segs m a 2 v -> 0 <= a -> a + 2 <= 2^64 ->
  ro_cells segs m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v H Ha Hb. apply cell_ov in H. change (Z_to_bv 64 a) with (wa a) in H.
  unfold ro_cells, cells_at. split; [cbn; tauto|].
  cbn [cells_bytes cbytes]. rewrite app_nil_r, le2_Z_to_bv.
  apply ov_bytes_at; rewrite ?length_Z_to_le_bytes; [exact Ha| cbn; lia| exact H].
Qed.

(**        's additions for the H1d bridges: a one-cell list at any value [c] is an E1 cell at [c] (the bytes are
    [c]'s low ones), an E1 cell inside a writable range is a one-cell [rw_cells] list, and a cell may be restated
    at any value with the same bytes. *)
Lemma cell_C8w : forall m a c, rw_cells segs m a [C8 (Z_to_bv 64 c)] -> MemRel.cell segs m a 8 c.
Proof.
  intros m a c H. apply cell_ov.
  pose proof (rw_cells_read segs m a [C8 (Z_to_bv 64 c)] 0 (C8 (Z_to_bv 64 c)) H eq_refl) as R.
  rewrite Z.add_0_r in R. cbn [csize cbytes] in R. rewrite le8_Z_to_bv in R. exact R.
Qed.

Lemma cell_C4w : forall m a c, rw_cells segs m a [C4 (Z_to_bv 64 c)] -> MemRel.cell segs m a 4 c.
Proof.
  intros m a c H. apply cell_ov.
  pose proof (rw_cells_read segs m a [C4 (Z_to_bv 64 c)] 0 (C4 (Z_to_bv 64 c)) H eq_refl) as R.
  rewrite Z.add_0_r in R. cbn [csize cbytes] in R. rewrite le4_Z_to_bv in R. exact R.
Qed.

Lemma rw_C8_of_cell : forall m a v, MemRel.cell segs m a 8 v -> wr_at segs m a 8 -> rw_cells segs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v H W. pose proof W as (W0 & W1 & _).
  split; [exact (cell_ro_cells_C8 m a v H W0 W1)| exact W].
Qed.

Lemma rw_C4_of_cell : forall m a v, MemRel.cell segs m a 4 v -> wr_at segs m a 4 -> rw_cells segs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v H W. pose proof W as (W0 & W1 & _).
  split; [exact (cell_ro_cells_C4 m a v H W0 W1)| exact W].
Qed.

Lemma cell_bytes_eq : forall m a w v v', MemRel.cell segs m a w v -> Z_to_le_bytes w v = Z_to_le_bytes w v' ->
  MemRel.cell segs m a w v'.
Proof. intros m a w v v' H E. unfold MemRel.cell in *. rewrite <- E. exact H. Qed.

End Bridge.
