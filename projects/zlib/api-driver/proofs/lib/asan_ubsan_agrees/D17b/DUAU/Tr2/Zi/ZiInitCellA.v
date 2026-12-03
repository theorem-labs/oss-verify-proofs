(*                      (                   ;                  ;     ): r2 edition D17b/DUA/Tr2/Zi/ZiInitCellA of the
   11-15         D17b/DUA/Zi/ZiInitCellA.v (replay-free), the text UNCHANGED but for this header: image-free but for
   DAImg's psegs (              , which       places for the r2 ASan pin); every import is placed in       under its
   11-15 path. The 11-15 headers follow. *)
(* pc-inflate            (          step (5), inflateInit2_'s whole call on ASan): the ASan twin of                  ,
   its text with DUImg -> DAImg and nothing else (the header below is ZiInitCellU's). NEW. *)
(* mmap-port            (ZI_INIT__P): the PLAIN twin of             's                   (       ,           , unlaid),
   its text with DUImg -> DPImg and nothing else: the fields of a fresh grant that no store of inflateInit_ /
   inflateReset2 touches keep the grant's bytes, and the model reads them through its allocation oracle
   (init_u8 / u16 / u32 / u64, InflateState.is_of_oracle and its iarr_*_of arrays). With the twin's oracle chosen as the
   grant's own bytes ([bor body]), each such field is an E1 cell of memory. Image free but for psegs, so the deflate
   P twin can use it too. NEW.
               's header follows. *)
(*              (Part D,           ): deflateInit2_ LAYER D, part 1. The fields of a fresh grant that no store of
   deflateInit2_ / deflateReset touches keep the grant's bytes, and the model reads them through its allocation oracle
   ([init_u8 / u16 / u32 / u64 g off 0], DeflateState.ds_of_oracle and the [arr_*_of] arrays). With the twin's oracle
   chosen as the grant's own bytes ([bor body]), each such field is an E1 cell of memory. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the byte oracle of a byte list: its bytes in place, 0 elsewhere *)
Definition bor (bs : list byte) (a : Z) : Z :=
  if (0 <=? a) && (a <? Z.of_nat (length bs)) then bv_unsigned (nth (Z.to_nat a) bs (Z_to_bv 8 0)) else 0.

Lemma bor_at : forall bs (i : nat), (i < length bs)%nat -> bor bs (Z.of_nat i) = bv_unsigned (nth i bs (Z_to_bv 8 0)).
Proof.
  intros bs i H. unfold bor. rewrite Nat2Z.id.
  replace ((0 <=? Z.of_nat i) && (Z.of_nat i <? Z.of_nat (length bs))) with true; [reflexivity|].
  symmetry. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma byte_range : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. exact R. Qed.

Lemma wrap8_byte : forall b : byte, wrap8 (bv_unsigned b) = bv_unsigned b.
Proof.
  intros b. unfold wrap8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  apply Z.mod_small. pose proof (byte_range b). lia.
Qed.

Lemma bytes_le_to_Z_nonneg : forall bs, 0 <= bytes_le_to_Z bs.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z]; [lia|].
  apply Z.lor_nonneg. split; [pose proof (byte_range b); lia | apply Z.shiftl_nonneg; exact IH].
Qed.

Lemma bytes_le_to_Z_cons : forall b bs, bytes_le_to_Z (b :: bs) = bv_unsigned b + 256 * bytes_le_to_Z bs.
Proof.
  intros b bs. cbn [bytes_le_to_Z]. apply Bytes.lor_shiftl8_add; [apply byte_range | apply bytes_le_to_Z_nonneg].
Qed.

(** [Z_to_le_bytes] inverts [bytes_le_to_Z] *)
Lemma le_roundtrip : forall bs, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes]. rewrite bytes_le_to_Z_cons.
  pose proof (byte_range b) as Rb. pose proof (bytes_le_to_Z_nonneg bs) as Rr.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    rewrite Z.mul_comm, Z.mod_add by lia. apply Z.mod_small. exact Rb.
  - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace ((bv_unsigned b + 256 * bytes_le_to_Z bs) / 256) with (bytes_le_to_Z bs); [exact IH|].
    rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
Qed.

(** a slice: [n] bytes of [b] from [o] *)
Definition sl (b : list byte) (o n : nat) : list byte := firstn n (skipn o b).

Lemma sl_len : forall b o n, (o + n <= length b)%nat -> length (sl b o n) = n.
Proof. intros b o n H. unfold sl. rewrite length_firstn, length_skipn. lia. Qed.

Lemma sl_nth : forall b o n i, (i < n)%nat -> nth i (sl b o n) (Z_to_bv 8 0) = nth (o + i) b (Z_to_bv 8 0).
Proof.
  intros b o n i H. unfold sl. rewrite nth_firstn.
  replace (i <? n)%nat with true by (symmetry; apply Nat.ltb_lt; exact H).
  rewrite nth_skipn. reflexivity.
Qed.

Lemma sl_sl : forall b o n k w, (k + w <= n)%nat -> firstn w (skipn k (sl b o n)) = sl b (o + k) w.
Proof.
  intros b o n k w H. unfold sl. rewrite skipn_firstn_comm, firstn_firstn, skipn_skipn.
  replace (Nat.min w (n - k)) with w by lia. f_equal. f_equal. lia.
Qed.

(** a slice's bytes through the oracle *)
Lemma bor_sl : forall b o n (i : nat), (o + n <= length b)%nat -> (i < n)%nat ->
  bor b (Z.of_nat o + Z.of_nat i) = bv_unsigned (nth i (sl b o n) (Z_to_bv 8 0)).
Proof.
  intros b o n i H Hi. rewrite sl_nth by exact Hi. rewrite <- Nat2Z.inj_add. apply bor_at. lia.
Qed.

Ltac bor_el b f n i := rewrite (bor_sl b f n i) by lia.

(** the oracle's little-endian reads are the slices' bytes *)
Lemma le_sl_u8 : forall b f, (f + 1 <= length b)%nat -> Z_to_le_bytes 1 (init_u8 (bor b) (Z.of_nat f) 0) = sl b f 1.
Proof.
  intros b f H. rewrite <- (le_roundtrip (sl b f 1)). rewrite sl_len by exact H. f_equal.
  unfold init_u8. replace (Z.of_nat f + 0) with (Z.of_nat f + Z.of_nat 0) by lia.
  rewrite (bor_sl b f 1 0) by lia. rewrite wrap8_byte.
  destruct (sl b f 1) as [|x0 [|x1 r]] eqn:E; pose proof (sl_len b f 1 H) as L; rewrite E in L; cbn in L; try lia.
  cbn [nth]. rewrite bytes_le_to_Z_cons. cbn [bytes_le_to_Z]. lia.
Qed.

Lemma le_sl_u16 : forall b f, (f + 2 <= length b)%nat -> Z_to_le_bytes 2 (init_u16 (bor b) (Z.of_nat f) 0) = sl b f 2.
Proof.
  intros b f H. rewrite <- (le_roundtrip (sl b f 2)). rewrite sl_len by exact H. f_equal.
  unfold init_u16.
  replace (Z.of_nat f + 2 * 0 + 1) with (Z.of_nat f + Z.of_nat 1) by lia.
  replace (Z.of_nat f + 2 * 0) with (Z.of_nat f + Z.of_nat 0) by lia.
  rewrite (bor_sl b f 2 0), (bor_sl b f 2 1) by lia. rewrite !wrap8_byte.
  destruct (sl b f 2) as [|x0 [|x1 [|x2 r]]] eqn:E; pose proof (sl_len b f 2 H) as L; rewrite E in L; cbn in L; try lia.
  cbn [nth]. rewrite !bytes_le_to_Z_cons. cbn [bytes_le_to_Z]. lia.
Qed.

Lemma le_sl_u32 : forall b f, (f + 4 <= length b)%nat -> Z_to_le_bytes 4 (init_u32 (bor b) (Z.of_nat f) 0) = sl b f 4.
Proof.
  intros b f H. rewrite <- (le_roundtrip (sl b f 4)). rewrite sl_len by exact H. f_equal.
  unfold init_u32, init_u16.
  replace (Z.of_nat f + 2 * (2 * 0) + 1) with (Z.of_nat f + Z.of_nat 1) by lia.
  replace (Z.of_nat f + 2 * (2 * 0 + 1) + 1) with (Z.of_nat f + Z.of_nat 3) by lia.
  replace (Z.of_nat f + 2 * (2 * 0)) with (Z.of_nat f + Z.of_nat 0) by lia.
  replace (Z.of_nat f + 2 * (2 * 0 + 1)) with (Z.of_nat f + Z.of_nat 2) by lia.
  rewrite (bor_sl b f 4 0), (bor_sl b f 4 1), (bor_sl b f 4 2), (bor_sl b f 4 3) by lia. rewrite !wrap8_byte.
  destruct (sl b f 4) as [|x0 [|x1 [|x2 [|x3 [|x4 r]]]]] eqn:E; pose proof (sl_len b f 4 H) as L; rewrite E in L;
    cbn in L; try lia.
  cbn [nth]. rewrite !bytes_le_to_Z_cons. cbn [bytes_le_to_Z]. lia.
Qed.

Lemma le_sl_u64 : forall b f, (f + 8 <= length b)%nat -> Z_to_le_bytes 8 (init_u64 (bor b) (Z.of_nat f) 0) = sl b f 8.
Proof.
  intros b f H. rewrite <- (le_roundtrip (sl b f 8)). rewrite sl_len by exact H. f_equal.
  unfold init_u64, init_u32, init_u16.
  replace (Z.of_nat f + 2 * (2 * (2 * 0)) + 1) with (Z.of_nat f + Z.of_nat 1) by lia.
  replace (Z.of_nat f + 2 * (2 * (2 * 0) + 1) + 1) with (Z.of_nat f + Z.of_nat 3) by lia.
  replace (Z.of_nat f + 2 * (2 * (2 * 0 + 1)) + 1) with (Z.of_nat f + Z.of_nat 5) by lia.
  replace (Z.of_nat f + 2 * (2 * (2 * 0 + 1) + 1) + 1) with (Z.of_nat f + Z.of_nat 7) by lia.
  replace (Z.of_nat f + 2 * (2 * (2 * 0))) with (Z.of_nat f + Z.of_nat 0) by lia.
  replace (Z.of_nat f + 2 * (2 * (2 * 0) + 1)) with (Z.of_nat f + Z.of_nat 2) by lia.
  replace (Z.of_nat f + 2 * (2 * (2 * 0 + 1))) with (Z.of_nat f + Z.of_nat 4) by lia.
  replace (Z.of_nat f + 2 * (2 * (2 * 0 + 1) + 1)) with (Z.of_nat f + Z.of_nat 6) by lia.
  rewrite (bor_sl b f 8 0), (bor_sl b f 8 1), (bor_sl b f 8 2), (bor_sl b f 8 3), (bor_sl b f 8 4), (bor_sl b f 8 5),
    (bor_sl b f 8 6), (bor_sl b f 8 7) by lia.
  rewrite !wrap8_byte.
  destruct (sl b f 8) as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 r]]]]]]]]] eqn:E; pose proof (sl_len b f 8 H) as L;
    rewrite E in L; cbn in L; try lia.
  cbn [nth]. rewrite !bytes_le_to_Z_cons. cbn [bytes_le_to_Z]. lia.
Qed.

(** a piece [CB n (sl b o n)] of a cell list at [S + o], read inside at [f] (w bytes) *)
Lemma piece_read : forall (m : mem) S cs (o n : nat) b (f w : nat),
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  (o <= f)%nat -> (f + w <= o + n)%nat -> 0 <= S -> S + Z.of_nat (o + n) <= 2^64 ->
  ov_read_bytes psegs m (Z_to_bv 64 (S + Z.of_nat f)) w = Some (sl b f w).
Proof.
  intros m S cs o n b f w H C Lb Hf Hw S0 SH.
  pose proof (rw_cells_read psegs m S cs o _ H C) as R. cbn [csize cbytes] in R.
  rewrite PropExec.ov_rdn in R |- *.
  pose proof (SymEx2.rdn_sub psegs (f - o) n (wa (S + Z.of_nat o)) m (sl b o n) w R ltac:(lia)) as R'.
  rewrite sl_sl in R' by lia. replace (o + (f - o))%nat with f in R' by lia.
  replace (wa (S + Z.of_nat o) + nat_to_word (f - o))%bv with (Z_to_bv 64 (S + Z.of_nat f)) in R'; [exact R'|].
  pose proof (SymEx2.zw_add_nat (S + Z.of_nat o) (f - o)) as ZA. unfold SymEx2Expr.zw in ZA. unfold wa.
  rewrite <- ZA. f_equal. lia.
Qed.

(** the four widths as E1 cells *)
Lemma piece_u8 : forall (m : mem) S cs (o n : nat) b (f : nat),
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  (o <= f)%nat -> (f + 1 <= o + n)%nat -> 0 <= S -> S + Z.of_nat (o + n) <= 2^64 ->
  MemRel.cell psegs m (S + Z.of_nat f) 1 (init_u8 (bor b) (Z.of_nat f) 0).
Proof.
  intros m S cs o n b f H C Lb Hf Hw S0 SH. apply CellBridge.cell_ov. rewrite le_sl_u8 by lia.
  exact (piece_read m S cs o n b f 1 H C Lb Hf Hw S0 SH).
Qed.

Lemma piece_u16 : forall (m : mem) S cs (o n : nat) b (f : nat),
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  (o <= f)%nat -> (f + 2 <= o + n)%nat -> 0 <= S -> S + Z.of_nat (o + n) <= 2^64 ->
  MemRel.cell psegs m (S + Z.of_nat f) 2 (init_u16 (bor b) (Z.of_nat f) 0).
Proof.
  intros m S cs o n b f H C Lb Hf Hw S0 SH. apply CellBridge.cell_ov. rewrite le_sl_u16 by lia.
  exact (piece_read m S cs o n b f 2 H C Lb Hf Hw S0 SH).
Qed.

Lemma piece_u32 : forall (m : mem) S cs (o n : nat) b (f : nat),
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  (o <= f)%nat -> (f + 4 <= o + n)%nat -> 0 <= S -> S + Z.of_nat (o + n) <= 2^64 ->
  MemRel.cell psegs m (S + Z.of_nat f) 4 (init_u32 (bor b) (Z.of_nat f) 0).
Proof.
  intros m S cs o n b f H C Lb Hf Hw S0 SH. apply CellBridge.cell_ov. rewrite le_sl_u32 by lia.
  exact (piece_read m S cs o n b f 4 H C Lb Hf Hw S0 SH).
Qed.

Lemma piece_u64 : forall (m : mem) S cs (o n : nat) b (f : nat),
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  (o <= f)%nat -> (f + 8 <= o + n)%nat -> 0 <= S -> S + Z.of_nat (o + n) <= 2^64 ->
  MemRel.cell psegs m (S + Z.of_nat f) 8 (init_u64 (bor b) (Z.of_nat f) 0).
Proof.
  intros m S cs o n b f H C Lb Hf Hw S0 SH. apply CellBridge.cell_ov. rewrite le_sl_u64 by lia.
  exact (piece_read m S cs o n b f 8 H C Lb Hf Hw S0 SH).
Qed.
