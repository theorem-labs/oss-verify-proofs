(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/F_fwritex.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 166 of its 220 lines of code are new or changed and 421 lines of the source are left out. *)
(** * GzI.IRepSBr — gzio's byte facts as E1/MemRel cells

    gzio's walks state memory as [rw_cells] / [bytes_at] over gzio's Lib (Common/PropExec's [rdn], Lib/Mem's [mrd]);
    E1/MemRel states it as [cell] over the top-level Common library's [rdn]. Both read a byte from the
    memory map, else from the image segments, so they agree:
    - [rdn_eq]: the two [rdn]s are equal;
    - [cell_of_bytes_at]: [bytes_at] of a value's little-endian bytes is MemRel's [cell];
    - [cell_of_cells_at] / [fields_of_cells_at]: a gzio cell list's cells are MemRel cells (and [fields] over the
      list's own layout [clayout]), each at its value [cval];
    - [cells_of_bytes_at]: a byte run (a [CB] cell) read as a MemRel array;
    - [cell_wz] / [cell_val_congr] / [fields_congr]: a cell's value only matters modulo its width;
    - [fields_app]: [fields] over a concatenated layout splits. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Step.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.E1 Require MemRel.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma rdn_eq : forall segs (m : mem) a n,
  OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Common.PropExec.rdn segs m a n = OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.PropExec.rdn segs m a n.
Proof.
  intros segs m a n. revert a. induction n as [|n IH]; intros a; [reflexivity|].
  cbn [OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Common.PropExec.rdn OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.PropExec.rdn].
  rewrite IH. reflexivity.
Qed.

Lemma cell_of_bytes_at : forall segs (m : mem) A (w : nat) v,
  bytes_at segs m A (Z_to_le_bytes w v) -> MemRel.cell segs m A w v.
Proof.
  intros segs m A w v H. unfold MemRel.cell.
  pose proof (bytes_at_rdn segs m A _ 0 (length (Z_to_le_bytes w v)) H ltac:(lia)) as R.
  cbn [Z.of_nat skipn] in R. rewrite Z.add_0_r, firstn_all in R.
  rewrite rdn_eq in R. rewrite length_Z_to_le_bytes in R. exact R.
Qed.

(** ** Byte lists as numbers and back ([ia_bytes_le_to_Z_range] / [ia_Z_to_le_bytes_to_Z], here so
       the bridge needs no walk file) *)

Lemma br_bytes_le_to_Z_range : forall bs : list byte, (0 <= bytes_le_to_Z bs < 2^(8 * Z.of_nat (length bs)))%Z.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z length]; [cbn; lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  assert (Hs : (0 <= Z.shiftl (bytes_le_to_Z bs) 8)%Z) by (apply Z.shiftl_nonneg; lia).
  split. { apply Z.lor_nonneg. lia. }
  pose proof (Z.add_lor_land (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as E.
  pose proof (Z.land_nonneg (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as L.
  rewrite Z.shiftl_mul_pow2 in * by lia.
  replace (2 ^ (8 * Z.of_nat (S (length bs))))%Z with (2^8 * 2 ^ (8 * Z.of_nat (length bs)))%Z.
  2:{ rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  nia.
Qed.

Lemma br_Z_to_le_bytes_of_bytes : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  pose proof (br_bytes_le_to_Z_range bs) as HR.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?z) with (z mod 2^8)%Z.
    rewrite <- Z.land_ones by lia. rewrite Z.land_lor_distr_l.
    replace (Z.land (Z.shiftl (bytes_le_to_Z bs) 8) (Z.ones 8)) with 0%Z.
    2:{ symmetry. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
        destruct (Z.ltb_spec0 i 8).
        - rewrite Z.shiftl_spec_low by lia. reflexivity.
        - rewrite Z.ones_spec_high by lia. apply andb_false_r. }
    rewrite Z.lor_0_r, Z.land_ones by lia. apply Z.mod_small. lia.
  - rewrite Z.shiftr_lor, Z.shiftr_shiftl_l, Z.sub_diag, Z.shiftl_0_r by lia.
    rewrite (Z.shiftr_div_pow2 _ 8), Z.div_small by lia.
    rewrite Z.lor_0_l. exact IH.
Qed.

Lemma br_Z_to_le_bytes_of_bytes_len : forall (w : nat) (bs : list byte),
  length bs = w -> Z_to_le_bytes w (bytes_le_to_Z bs) = bs.
Proof. intros w bs <-. apply br_Z_to_le_bytes_of_bytes. Qed.

(** ** A gzio cell's value *)

Definition cval (c : cell) : Z :=
  match c with
  | C8 v | C4 v | C2 v => bv_unsigned v
  | C1 b => bytes_le_to_Z [b]
  | CB _ bs => bytes_le_to_Z bs
  end.

Lemma cbytes_cval : forall c, cell_wf c -> Z_to_le_bytes (csize c) (cval c) = cbytes c.
Proof.
  intros [v|v|v|b|n bs] H; cbn [csize cval cbytes cell_wf] in *.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (br_Z_to_le_bytes_of_bytes [b]).
  - apply br_Z_to_le_bytes_of_bytes_len. exact H.
Qed.

Lemma cell_of_cells_at : forall segs (m : mem) A cs k c,
  cells_at segs m A cs -> cell_at cs k = Some c ->
  MemRel.cell segs m (A + Z.of_nat k) (csize c) (cval c).
Proof.
  intros segs m A cs k c [Hwf Hb] Hc.
  destruct (cell_at_split _ _ _ c Hc) as (pre & post & Ecs & Hsz & _).
  rewrite Ecs in Hwf, Hb. apply cells_wf_app in Hwf. destruct Hwf as [Hwpre [Hwc Hwpost]].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes] in Hb.
  apply bytes_at_app in Hb. destruct Hb as [_ Hb].
  rewrite cells_bytes_length in Hb by assumption. rewrite Hsz in Hb.
  apply bytes_at_app in Hb. destruct Hb as [Hb _].
  apply cell_of_bytes_at. rewrite cbytes_cval by assumption. exact Hb.
Qed.

(** a cell list's own layout: each cell at its running offset, at its size *)
Fixpoint clayout (o : Z) (cs : list cell) : list (Z * nat) :=
  match cs with
  | [] => []
  | c :: cs' => (o, csize c) :: clayout (o + Z.of_nat (csize c)) cs'
  end.

Lemma fields_of_cells_at : forall segs (m : mem) S o cs,
  cells_at segs m (S + o) cs -> MemRel.fields segs m S (clayout o cs) (map cval cs).
Proof.
  intros segs m S o cs. revert o. induction cs as [|c cs IH]; intros o H; [exact I|].
  cbn [clayout map MemRel.fields]. split.
  - pose proof (cell_of_cells_at segs m (S + o) (c :: cs) 0 c H eq_refl) as R.
    change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r in R. exact R.
  - apply IH. destruct H as [Hwf Hb]. cbn [cells_bytes cells_wf] in Hb, Hwf. destruct Hwf as [Hc Hw].
    apply bytes_at_app in Hb. destruct Hb as [_ Hb]. rewrite cbytes_length in Hb by assumption.
    split; [exact Hw|]. rewrite <- Z.add_assoc in Hb. exact Hb.
Qed.

Lemma fields_app : forall segs (m : mem) S L1 L2 vs1 vs2, length L1 = length vs1 ->
  MemRel.fields segs m S (L1 ++ L2) (vs1 ++ vs2)
  <-> MemRel.fields segs m S L1 vs1 /\ MemRel.fields segs m S L2 vs2.
Proof.
  intros segs m S L1. induction L1 as [|[o w] L1 IH]; intros L2 vs1 vs2 Hl;
    destruct vs1 as [|v vs1]; cbn [length] in Hl; try discriminate.
  - cbn [app MemRel.fields]. tauto.
  - cbn [app MemRel.fields]. specialize (IH L2 vs1 vs2 ltac:(lia)). tauto.
Qed.

(** ** Values modulo the width *)

Lemma cell_val_congr : forall segs (m : mem) a w v v',
  v mod 2 ^ (8 * Z.of_nat w) = v' mod 2 ^ (8 * Z.of_nat w) ->
  MemRel.cell segs m a w v -> MemRel.cell segs m a w v'.
Proof.
  intros segs m a w v v' E H. unfold MemRel.cell in *.
  rewrite <- (Z_to_le_bytes_mod w v' (8 * Z.of_nat w)) by lia. rewrite <- E.
  rewrite Z_to_le_bytes_mod by lia. exact H.
Qed.

Lemma cell_wz : forall segs (m : mem) a w z, (w <= 8)%nat ->
  MemRel.cell segs m a w (bv_unsigned (Z_to_bv 64 z)) -> MemRel.cell segs m a w z.
Proof.
  intros segs m a w z Hw H. unfold MemRel.cell in *. rewrite Z_to_bv_unsigned in H.
  change (bv_wrap 64 z) with (z mod 2^64) in H.
  rewrite (Z_to_le_bytes_mod w z 64) in H by lia. exact H.
Qed.

(** two value lists that agree on every field modulo its width *)
Fixpoint vals_congr (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (_, w) :: L', v :: us, v' :: us' => v mod 2 ^ (8 * Z.of_nat w) = v' mod 2 ^ (8 * Z.of_nat w) /\ vals_congr L' us us'
  | _, _, _ => False
  end.

Lemma fields_congr : forall segs (m : mem) S L vs vs',
  vals_congr L vs vs' -> MemRel.fields segs m S L vs -> MemRel.fields segs m S L vs'.
Proof.
  intros segs m S L. induction L as [|[o w] L IH]; intros vs vs' Hc H;
    destruct vs as [|v vs]; destruct vs' as [|v' vs']; cbn [vals_congr MemRel.fields] in *; try contradiction.
  - exact I.
  - destruct Hc as [E Hc]. destruct H as [H1 H2]. split.
    + exact (cell_val_congr segs m (S + o) w v v' E H1).
    + exact (IH vs vs' Hc H2).
Qed.

(** ** A byte run as a MemRel array: element [i] is the [w] bytes at offset [o + st * i] *)

Lemma cells_of_bytes_at : forall segs (m : mem) P bs o st (w : nat) n,
  bytes_at segs m P bs ->
  (forall i, 0 <= i < n -> 0 <= o + st * i /\ o + st * i + Z.of_nat w <= Z.of_nat (length bs)) ->
  MemRel.cells segs m (P + o) st w n (fun i => bytes_le_to_Z (firstn w (skipn (Z.to_nat (o + st * i)) bs))).
Proof.
  intros segs m P bs o st w n Hb Hr i Hi. destruct (Hr i Hi) as [H0 H1]. unfold MemRel.cell. cbv beta.
  pose proof (bytes_at_rdn segs m P bs (Z.to_nat (o + st * i)) w Hb ltac:(lia)) as R.
  rewrite Z2Nat.id in R by lia. rewrite rdn_eq in R. rewrite Z.add_assoc in R.
  rewrite br_Z_to_le_bytes_of_bytes_len.
  - exact R.
  - rewrite length_firstn, length_skipn. lia.
Qed.

(** ** The other way: MemRel cells as gzio's byte facts *)

Local Notation crdn := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Common.PropExec.rdn.

Lemma bytes_at_of_rdn : forall segs (m : mem) a bs,
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  crdn segs m (wa a) (length bs) = Some bs -> bytes_at segs m a bs.
Proof.
  intros segs m a bs. revert a. induction bs as [|b bs IH]; intros a Ha Hl H.
  - apply bytes_at_nil. cbn [length Z.of_nat] in Hl. lia.
  - rewrite rdn_unfold in H. cbn [length] in H, Hl.
    destruct (mrd segs m (wa a)) as [b'|] eqn:E; [|discriminate].
    lazymatch type of H with (match ?t with Some _ => _ | None => _ end = _) => destruct t as [r|] eqn:R end;
      [|discriminate].
    injection H as Hb Hr. subst b' r.
    rewrite wa_succ in R.
    change (b :: bs) with ([b] ++ bs). apply bytes_at_app. split.
    + split; [lia|]. split; [cbn [length]; lia|]. intros i Hi. destruct i as [|i]; [|cbn [length] in Hi; lia].
      cbn [Z.of_nat nth_error]. rewrite Z.add_0_r. exact E.
    + cbn [length]. apply IH; [lia|lia|exact R].
Qed.

Lemma bytes_at_of_cell : forall segs (m : mem) a w v,
  0 <= a -> a + Z.of_nat w <= 2^64 ->
  MemRel.cell segs m a w v -> bytes_at segs m a (Z_to_le_bytes w v).
Proof.
  intros segs m a w v Ha Hl H. unfold MemRel.cell in H. rewrite <- rdn_eq in H.
  apply bytes_at_of_rdn; rewrite ?length_Z_to_le_bytes; [lia|lia|exact H].
Qed.

Lemma cells_at_of_fields : forall segs (m : mem) S o cs,
  cells_wf cs -> 0 <= S + o -> S + o + Z.of_nat (cells_size cs) <= 2^64 ->
  MemRel.fields segs m S (clayout o cs) (map cval cs) -> cells_at segs m (S + o) cs.
Proof.
  intros segs m S o cs. revert o. induction cs as [|c cs IH]; intros o Hwf Ha Hl H.
  - split; [exact I|]. apply bytes_at_nil. cbn [cells_size Z.of_nat] in Hl. lia.
  - cbn [clayout map MemRel.fields] in H. cbn [cells_wf] in Hwf. cbn [cells_size] in Hl.
    destruct H as [H1 H2]. destruct Hwf as [Wc Wcs].
    pose proof (cbytes_length c Wc) as Lc.
    destruct (IH (o + Z.of_nat (csize c)) Wcs ltac:(lia) ltac:(lia) H2) as [_ Hb2].
    split; [split; assumption|]. cbn [cells_bytes]. apply bytes_at_app. split.
    + rewrite <- (cbytes_cval c Wc). apply bytes_at_of_cell; [lia|lia|exact H1].
    + rewrite Lc, <- Z.add_assoc. exact Hb2.
Qed.

Lemma br_wr_at_sub : forall segs (m : mem) a n o k,
  wr_at segs m a n -> 0 <= o -> 0 <= k -> o + k <= n -> wr_at segs m (a + o) k.
Proof.
  intros segs m a n o k (Ha & Hl & H) Ho Hk Hok. split; [lia|]. split; [lia|].
  intros i Hi. rewrite <- Z.add_assoc. apply H. lia.
Qed.

Lemma rw_cells_of_fields : forall segs (m : mem) S o n cs,
  cells_wf cs -> wr_at segs m S n -> 0 <= o -> o + Z.of_nat (cells_size cs) <= n ->
  MemRel.fields segs m S (clayout o cs) (map cval cs) -> Step.rw_cells segs m (S + o) cs.
Proof.
  intros segs m S o n cs Hwf Hw Ho Hn H. pose proof Hw as (HS & HSn & _).
  split.
  - apply cells_at_of_fields; [exact Hwf| lia| lia| exact H].
  - apply (br_wr_at_sub segs m S n); [exact Hw| exact Ho| lia| exact Hn].
Qed.

(** ** MemRel arrays under memory that agrees on their range *)

Lemma cells_agree_range : forall segs (m m' : mem) P st w n f,
  (forall x : word, P <= bv_unsigned x < P + st * n -> m' x = m x) -> Z.of_nat w <= st ->
  0 <= P -> 0 <= st * n -> P + st * n <= 2^64 ->
  MemRel.cells segs m P st w n f -> MemRel.cells segs m' P st w n f.
Proof.
  intros segs m m' P st w n f Hag Hw HP Hsn HPn Hc.
  apply (MemRel.cells_agree_out segs [(0, P); (P + st * n, 2^64)] m m' P st w n f); try assumption.
  - intros x Hx. apply Hag. pose proof (bv_unsigned_in_range 64 x) as R.
    change (bv_modulus 64) with (2^64) in R. cbn [MemRel.in_franges] in Hx. lia.
  - intros x Hx Hin. cbn [MemRel.in_franges] in Hin. lia.
Qed.
