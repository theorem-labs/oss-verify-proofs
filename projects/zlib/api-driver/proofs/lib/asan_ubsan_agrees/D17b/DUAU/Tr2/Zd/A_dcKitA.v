(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan arm 12's DCOPY, layer D, r0           ;          ,        's        split): the cell and shift
   lemmas layer D reads, on the dsl ASan image (DAImg's psegs): unit-d's U texts restated with no U image module.
   - DU/Zd/ZdCopySrcU's cb_of_wr / cons2_at (with DUA/Sp/A_kcurA's rw_cb_of_wviewKA proof);
   - DU/Zd/ZdCopyRepU's bytes_at_shift, cell_shift, cells_shifted, dc_chg, read_piece, dc_beq;
   - DU/Zd/ZdFrameU's cell_mod / wr_at_sub, DU/Zd/ZdInitRepU's st_C8 / st_C4 / cell_rw8 / cell_rw4;
   - DU/Zi/ZiCopyWalkULem's rw_cells_cons2 / zs_cells_split / zs_cells_size, at A_dcCells.zs_cellsA;
   - DU/Zd/ZdCopyRep2U's rwc_shift, zs_beq, arr_copy, cb_bounds.
   The proofs are U's, word for word but for the names. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** byte runs and cell lists *)

(** A_kcurA.rw_cb_of_wviewKA: a writable range off the image holds some bytes *)
Lemma rw_cb_of_wviewDC : forall (m : mem) A (n : nat), 0 <= A -> A + Z.of_nat n <= 2^64 ->
  (A + Z.of_nat n <= AddrAU.img_lo \/ AddrAU.img_hi <= A) ->
  (forall a, A <= a < A + Z.of_nat n -> wview psegs m (wa a) <> None) -> exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m A n H0 H1 HR W.
  assert (S : stk psegs m A (A + Z.of_nat n)).
  { split; [lia|]. split; [lia|]. intros a Ha. pose proof (W a Ha) as Wa. split; [exact Wa|].
    rewrite ref_wview_overlay in Wa by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa a)) as [b|]; [exists b; reflexivity| contradiction]. }
  destruct (stk_carve psegs m A (A + Z.of_nat n) n S ltac:(lia)) as [_ (junk & RW)].
  replace (A + Z.of_nat n - Z.of_nat n) with A in RW by lia. exists junk. exact RW.
Qed.

(** a byte run inside a writable range off the image (ZdCopySrcU.cb_of_wr) *)
Lemma cb_of_wrA : forall (m : mem) A n a (k : nat), wr_at psegs m A n -> A <= a -> a + Z.of_nat k <= A + n ->
  (A + n <= AddrAU.img_lo \/ AddrAU.img_hi <= A) -> exists bs, rw_cells psegs m a [CB k bs].
Proof.
  intros m A n a k (W0 & W1 & W) L1 L2 IM.
  apply rw_cb_of_wviewDC; [lia | lia | lia |].
  intros x Hx. replace x with (A + (x - A)) by lia. apply W. lia.
Qed.

(** one cell in front of a cell list (ZdCopySrcU.cons2_at) *)
Lemma cons2_atA : forall (m : mem) A c cs A', rw_cells psegs m A [c] -> rw_cells psegs m A' cs ->
  A' = A + Z.of_nat (csize c) -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A c cs A' H1 H2 E. change (c :: cs) with ([c] ++ cs). apply Startup_kit.rw_cells_app. split; [exact H1|].
  cbn [cells_size]. rewrite Nat.add_0_r. rewrite <- E. exact H2.
Qed.

Lemma rw_cells_cons2A : forall (m : mem) A c1 c2 cs,
  rw_cells psegs m A (c1 :: c2 :: cs) <-> rw_cells psegs m A [c1] /\ rw_cells psegs m (A + Z.of_nat (csize c1)) (c2 :: cs).
Proof.
  intros. change (c1 :: c2 :: cs) with ([c1] ++ (c2 :: cs)). rewrite Startup_kit.rw_cells_app. cbn [cells_size].
  rewrite Nat.add_0_r. reflexivity.
Qed.

Lemma rw_cells_wfA : forall (m : mem) A cs, rw_cells psegs m A cs -> cells_wf cs.
Proof. intros m A cs [[W _] _]. exact W. Qed.

Lemma zs_cellsA_split : forall (m : mem) A z0 state za zf opq z1,
  rw_cells psegs m A (zs_cellsA z0 state za zf opq z1) <->
  rw_cells psegs m A [CB 56 z0] /\ rw_cells psegs m (A + 56) [C8 (Z_to_bv 64 state)]
  /\ rw_cells psegs m (A + 64) [C8 (Z_to_bv 64 za)] /\ rw_cells psegs m (A + 72) [C8 (Z_to_bv 64 zf)]
  /\ rw_cells psegs m (A + 80) [C8 (Z_to_bv 64 opq)] /\ rw_cells psegs m (A + 88) [CB 24 z1].
Proof.
  intros. unfold zs_cellsA. rewrite !rw_cells_cons2A. cbn [csize]. change (Z.of_nat 56) with 56.
  change (Z.of_nat 8) with 8.
  replace (A + 56 + 8) with (A + 64) by lia. replace (A + 64 + 8) with (A + 72) by lia.
  replace (A + 72 + 8) with (A + 80) by lia. replace (A + 80 + 8) with (A + 88) by lia.
  reflexivity.
Qed.

Lemma zs_cellsA_size : forall z0 state za zf opq z1, Z.of_nat (cells_size (zs_cellsA z0 state za zf opq z1)) = 112.
Proof. reflexivity. Qed.

Lemma dc_cells_sizeZA : forall c, Z.of_nat (cells_size (dc_cells c)) = 5968.
Proof. intros c. rewrite dc_cells_sizeA. reflexivity. Qed.

(** ZdFrameU.wr_at_sub *)
Lemma wr_at_subA : forall (m : mem) A n a k, wr_at psegs m A n -> A <= a -> a + k <= A + n -> 0 <= k -> wr_at psegs m a k.
Proof.
  intros m A n a k (H0 & H1 & H) Ha Hk K0. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a + i) with (A + (a - A + i)) by lia. apply H. lia.
Qed.

(* ===================================================================== *)
(** ** cells of a cell list (ZdFrameU.cell_mod, ZdInitRepU.st_C8 / st_C4 / cell_rw8 / cell_rw4) *)

Lemma cell_modA : forall (m : mem) a w v v',
  MemRel.cell psegs m a w v -> v mod 2^(8 * Z.of_nat w) = v' mod 2^(8 * Z.of_nat w) -> MemRel.cell psegs m a w v'.
Proof.
  intros m a w v v' C E. unfold MemRel.cell in *.
  rewrite <- (Z_to_le_bytes_mod w v' (8 * Z.of_nat w)) by lia. rewrite <- E.
  rewrite (Z_to_le_bytes_mod w v (8 * Z.of_nat w)) by lia. exact C.
Qed.

Lemma st_C8A : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C8 (Z_to_bv 64 x)) ->
  0 <= o -> x mod 2^64 = v mod 2^64 -> MemRel.cell psegs m (S + o) 8 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_modA m (S + o) 8 x); [|change (8 * Z.of_nat 8) with 64; exact E].
  apply CellBridge.cell_ov. rewrite <- CellBridge.le8_Z_to_bv. exact R.
Qed.

Lemma st_C4A : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C4 (Z_to_bv 64 x)) ->
  0 <= o -> x mod 2^32 = v mod 2^32 -> MemRel.cell psegs m (S + o) 4 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_modA m (S + o) 4 x); [|change (8 * Z.of_nat 4) with 32; exact E].
  apply CellBridge.cell_ov. rewrite <- CellBridge.le4_Z_to_bv. exact R.
Qed.

Lemma cell_rw8A : forall (m : mem) a v, MemRel.cell psegs m a 8 v -> wr_at psegs m a 8 -> rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v C W. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs m a v C); lia | exact W].
Qed.

Lemma cell_rw4A : forall (m : mem) a v, MemRel.cell psegs m a 4 v -> wr_at psegs m a 4 -> rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v C W. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m a v C); lia | exact W].
Qed.

(* ===================================================================== *)
(** ** facts across a shifted copy (ZdCopyRepU) *)

Lemma bytes_at_shiftA : forall (m m' : mem) a a' bs, bytes_at psegs m a bs ->
  (forall i, 0 <= i < Z.of_nat (length bs) -> mrd psegs m' (wa (a' + i)) = mrd psegs m (wa (a + i))) ->
  0 <= a' -> a' + Z.of_nat (length bs) <= 2^64 -> bytes_at psegs m' a' bs.
Proof.
  intros m m' a a' bs (H0 & H1 & H) EQ A0 A1. split; [exact A0|]. split; [exact A1|].
  intros i Hi. rewrite EQ by lia. apply H. exact Hi.
Qed.

Lemma cell_shiftA : forall (m m' : mem) a a' w v, MemRel.cell psegs m a w v ->
  (forall i, 0 <= i < Z.of_nat w -> mrd psegs m' (wa (a' + i)) = mrd psegs m (wa (a + i))) ->
  0 <= a -> a + Z.of_nat w <= 2^64 -> 0 <= a' -> a' + Z.of_nat w <= 2^64 -> MemRel.cell psegs m' a' w v.
Proof.
  intros m m' a a' w v C EQ A0 A1 B0 B1.
  apply CellBridge.cell_ov in C. apply CellBridge.cell_ov.
  change (Z_to_bv 64 a) with (wa a) in *. change (Z_to_bv 64 a') with (wa a').
  assert (LEN : length (Z_to_le_bytes w v) = w) by apply length_Z_to_le_bytes.
  pose proof (CellBridge.ov_bytes_at psegs m (Z_to_le_bytes w v) a A0 ltac:(rewrite LEN; lia) ltac:(rewrite LEN; exact C)) as B.
  assert (B' : bytes_at psegs m' a' (Z_to_le_bytes w v))
    by (eapply bytes_at_shiftA; [exact B | rewrite LEN; exact EQ | exact B0 | rewrite LEN; exact B1]).
  pose proof (bytes_at_ov_read psegs m' a' (Z_to_le_bytes w v) 0 w B' ltac:(rewrite LEN; lia)) as R.
  rewrite Z.add_0_r in R. cbn [skipn] in R. rewrite firstn_all2 in R; [exact R|]. rewrite ?skipn_O, LEN. lia.
Qed.

(** a region [lo, lo + len) of m read at [lo + d, lo + len + d) of m' *)
Definition shiftedA (m m' : mem) (lo len d : Z) : Prop :=
  forall x, lo <= x < lo + len -> mrd psegs m' (wa (x + d)) = mrd psegs m (wa x).

Lemma cell_shiftedA : forall (m m' : mem) lo len d a w v, MemRel.cell psegs m a w v -> shiftedA m m' lo len d ->
  lo <= a -> a + Z.of_nat w <= lo + len -> 0 <= a -> a + Z.of_nat w <= 2^64 -> 0 <= a + d -> a + d + Z.of_nat w <= 2^64 ->
  MemRel.cell psegs m' (a + d) w v.
Proof.
  intros m m' lo len d a w v C SH L1 L2 A0 A1 B0 B1. eapply cell_shiftA; [exact C| | lia | lia | lia | lia].
  intros i Hi. replace (a + d + i) with ((a + i) + d) by lia. apply SH. lia.
Qed.

Lemma cells_shiftedA : forall (m m' : mem) lo len d P stride w n f, MemRel.cells psegs m P stride w n f ->
  shiftedA m m' lo len d -> 0 <= lo -> lo + len <= 2^64 -> 0 <= lo + d -> lo + len + d <= 2^64 -> 0 <= stride -> lo <= P ->
  (n <= 0 \/ P + stride * (n - 1) + Z.of_nat w <= lo + len) ->
  MemRel.cells psegs m' (P + d) stride w n f.
Proof.
  intros m m' lo len d P stride w n f C SH L0 L1 D0 D1 St LP LE i Hi.
  assert (Pi : lo <= P + stride * i) by nia.
  assert (Pe : P + stride * i + Z.of_nat w <= lo + len) by (destruct LE as [LE|LE]; [lia| nia]).
  replace (P + d + stride * i) with ((P + stride * i) + d) by lia.
  eapply cell_shiftedA; [exact (C i Hi) | exact SH | lia | lia | lia | lia | lia | lia].
Qed.

(** the offsets deflateCopy rewrites in the copy (ZdCopyRepU.dc_chg) *)
Definition dc_chgA (i : Z) : Prop :=
  (0 <= i < 8) \/ (16 <= i < 24) \/ (32 <= i < 40) \/ (96 <= i < 104) \/ (112 <= i < 128)
  \/ (2904 <= i < 2912) \/ (2928 <= i < 2936) \/ (2952 <= i < 2960) \/ (5888 <= i < 5896).

(** one piece of a cell list, read byte by byte *)
Lemma read_pieceA : forall (m : mem) A cs k c j, rw_cells psegs m A cs -> cell_at cs k = Some c -> (j < csize c)%nat ->
  0 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  mrd psegs m (wa (A + Z.of_nat k + Z.of_nat j)) = nth_error (cbytes c) j.
Proof.
  intros m A cs k c j H C J A0 A1.
  pose proof (rw_cells_read psegs m A cs k c H C) as R.
  pose proof (cell_at_bound cs k c C) as B.
  assert (LEN : length (cbytes c) = csize c).
  { pose proof (rw_cells_wfA _ _ _ H) as W. destruct (cell_at_split cs k c c C) as (pre & post & E & _ & _).
    rewrite E, cells_wf_app in W. destruct W as [_ [Wc _]]. apply cbytes_length. exact Wc. }
  pose proof (CellBridge.ov_bytes_at psegs m (cbytes c) (A + Z.of_nat k) ltac:(lia) ltac:(rewrite LEN; lia)
                ltac:(rewrite LEN; exact R)) as BA.
  destruct BA as (_ & _ & BA). apply BA. rewrite LEN. exact J.
Qed.

(** the copy's struct reads as the source's at every offset outside the rewritten fields (ZdCopyRepU.dc_beq) *)
Lemma dc_beqA : forall (m m' : mem) S NS c strm pb po win prv hd ld dd bd sb i,
  rw_cells psegs m S (dc_cells c) -> rw_cells psegs m' NS (dc_cells (dc_set c strm pb po win prv hd ld dd bd sb)) ->
  0 <= S -> S + 5968 <= 2^64 -> 0 <= NS -> NS + 5968 <= 2^64 -> 0 <= i < 5968 -> ~ dc_chgA i ->
  mrd psegs m' (wa (NS + i)) = mrd psegs m (wa (S + i)).
Proof.
  intros m m' S NS c strm pb po win prv hd ld dd bd sb i H H' S0 SH N0 NH Hi NC. unfold dc_chgA in NC.
  assert (P : forall o c0, cell_at (dc_cells c) (Z.to_nat o) = Some c0 ->
                cell_at (dc_cells (dc_set c strm pb po win prv hd ld dd bd sb)) (Z.to_nat o) = Some c0 ->
                0 <= o -> o <= i < o + Z.of_nat (csize c0) -> mrd psegs m' (wa (NS + i)) = mrd psegs m (wa (S + i))).
  { intros o c0 C1 C2 O0 Oi.
    replace i with (Z.of_nat (Z.to_nat o) + Z.of_nat (Z.to_nat (i - o))) by lia. rewrite !Z.add_assoc.
    rewrite (read_pieceA m' NS _ _ c0 _ H' C2) by (first [lia | rewrite dc_cells_sizeZA; lia]).
    rewrite (read_pieceA m S _ _ c0 _ H C1) by (first [lia | rewrite dc_cells_sizeZA; lia]).
    reflexivity. }
  (*                    the 1.4 cell list of A_dcCells.dc_cells (pending at 40, strstart at 172, sym_next at 5900,
     insert at 5932, high_water at 5952, slid at 5960; the byte runs c_b1 .. c_b15) *)
  assert (CASES : (8 <= i < 12) \/ (12 <= i < 16) \/ (24 <= i < 32) \/ (40 <= i < 48) \/ (48 <= i < 80)
                  \/ (80 <= i < 84) \/ (84 <= i < 96) \/ (104 <= i < 112) \/ (128 <= i < 132) \/ (132 <= i < 136)
                  \/ (136 <= i < 172) \/ (172 <= i < 176) \/ (176 <= i < 2904)
                  \/ (2912 <= i < 2928) \/ (2936 <= i < 2952) \/ (2960 <= i < 3008) \/ (3008 <= i < 5888)
                  \/ (5896 <= i < 5900) \/ (5900 <= i < 5904) \/ (5904 <= i < 5932) \/ (5932 <= i < 5936)
                  \/ (5936 <= i < 5952) \/ (5952 <= i < 5960) \/ (5960 <= i < 5964) \/ (5964 <= i < 5968)) by lia.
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
  - eapply (P 136 (CB 36 (c_b7 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 172 (C4 (Z_to_bv 64 (c_ss c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 176 (CB 2728 (c_b8 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 2912 (CB 16 (c_b9 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 2936 (CB 16 (c_b10 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 2960 (CB 48 (c_b11 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 3008 (CB 2880 (c_b12 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5896 (C4 (Z_to_bv 64 (c_lb c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5900 (C4 (Z_to_bv 64 (c_sn c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5904 (CB 28 (c_b13 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5932 (C4 (Z_to_bv 64 (c_ins c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5936 (CB 16 (c_b14 c))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5952 (C8 (Z_to_bv 64 (c_hw c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5960 (C4 (Z_to_bv 64 (c_sld c)))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 5964 (CB 4 (c_b15 c))); [reflexivity | reflexivity | lia | cbn; lia].
Qed.

(* ===================================================================== *)
(** ** ZdCopyRep2U's cell-list lemmas *)

Lemma rwc_shiftA : forall (m m' : mem) A A' cs, rw_cells psegs m A cs ->
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> mrd psegs m' (wa (A' + i)) = mrd psegs m (wa (A + i))) ->
  wr_at psegs m' A' (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A' cs.
Proof.
  intros m m' A A' cs [[Hwf Hb] Hw] EQ W'. pose proof W' as (W0 & W1 & _).
  split; [split; [exact Hwf|]| exact W'].
  eapply bytes_at_shiftA; [exact Hb | rewrite cells_bytes_length by exact Hwf; exact EQ | exact W0
                         | rewrite cells_bytes_length by exact Hwf; exact W1].
Qed.

(** dest's z_stream: the source's bytes but the state field (ZdCopyRep2U.zs_beq) *)
Lemma zs_beqA : forall (m m' : mem) pv pd S NS z0 za zf opq z1 i,
  rw_cells psegs m pv (zs_cellsA z0 S za zf opq z1) -> rw_cells psegs m' pd (zs_cellsA z0 NS za zf opq z1) ->
  0 <= pv -> pv + 112 <= 2^64 -> 0 <= pd -> pd + 112 <= 2^64 -> 0 <= i < 112 -> ~ (56 <= i < 64) ->
  mrd psegs m' (wa (pd + i)) = mrd psegs m (wa (pv + i)).
Proof.
  intros m m' pv pd S NS z0 za zf opq z1 i H H' V0 VH D0 DH Hi NC.
  assert (P : forall o c0, cell_at (zs_cellsA z0 S za zf opq z1) (Z.to_nat o) = Some c0 ->
                cell_at (zs_cellsA z0 NS za zf opq z1) (Z.to_nat o) = Some c0 ->
                0 <= o -> o <= i < o + Z.of_nat (csize c0) -> mrd psegs m' (wa (pd + i)) = mrd psegs m (wa (pv + i))).
  { intros o c0 C1 C2 O0 Oi.
    replace i with (Z.of_nat (Z.to_nat o) + Z.of_nat (Z.to_nat (i - o))) by lia. rewrite !Z.add_assoc.
    rewrite (read_pieceA m' pd _ _ c0 _ H' C2) by (first [lia | rewrite zs_cellsA_size; lia]).
    rewrite (read_pieceA m pv _ _ c0 _ H C1) by (first [lia | rewrite zs_cellsA_size; lia]).
    reflexivity. }
  assert (CASES : (0 <= i < 56) \/ (64 <= i < 72) \/ (72 <= i < 80) \/ (80 <= i < 88) \/ (88 <= i < 112)) by lia.
  destruct CASES as [X|[X|[X|[X|X]]]].
  - eapply (P 0 (CB 56 z0)); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 64 (C8 (Z_to_bv 64 za))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 72 (C8 (Z_to_bv 64 zf))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 80 (C8 (Z_to_bv 64 opq))); [reflexivity | reflexivity | lia | cbn; lia].
  - eapply (P 88 (CB 24 z1)); [reflexivity | reflexivity | lia | cbn; lia].
Qed.

(** an array whose bytes were memcpy'd: its cells at the copy (ZdCopyRep2U.arr_copy) *)
Lemma arr_copyA : forall (m : mem) A A' (k : nat) bs stride w n f,
  MemRel.cells psegs m A stride w n f -> rw_cells psegs m A [CB k bs] -> rw_cells psegs m A' [CB k bs] ->
  0 <= A -> A + Z.of_nat k <= 2^64 -> 0 <= A' -> A' + Z.of_nat k <= 2^64 -> 0 <= stride ->
  (n <= 0 \/ stride * (n - 1) + Z.of_nat w <= Z.of_nat k) -> MemRel.cells psegs m A' stride w n f.
Proof.
  intros m A A' k bs stride w n f C H H' A0 AH B0 BH St LE.
  replace A' with (A + (A' - A)) by lia.
  eapply cells_shiftedA; [exact C | | exact A0 | exact AH | lia | lia | exact St | lia | destruct LE as [LE|LE]; [left; exact LE | right; lia]].
  intros x Hx. replace (x + (A' - A)) with (A' + Z.of_nat 0 + Z.of_nat (Z.to_nat (x - A))) by lia.
  replace x with (A + Z.of_nat 0 + Z.of_nat (Z.to_nat (x - A))) at 2 by lia.
  rewrite (read_pieceA m A' _ 0%nat (CB k bs) _ H' eq_refl) by (cbn; lia).
  rewrite (read_pieceA m A _ 0%nat (CB k bs) _ H eq_refl) by (cbn; lia).
  reflexivity.
Qed.

Lemma cb_boundsA : forall (m : mem) A n bs, rw_cells psegs m A [CB (Z.to_nat n) bs] -> 0 <= n -> 0 <= A /\ A + n <= 2^64.
Proof.
  intros m A n bs H N. destruct H as (_ & W0 & W1 & _). cbn [cells_size csize] in W1. rewrite Nat.add_0_r, Z2Nat.id in W1 by lia.
  split; lia.
Qed.
