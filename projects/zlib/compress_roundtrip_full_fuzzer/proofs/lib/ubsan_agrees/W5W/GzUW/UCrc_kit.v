(* W5W (                  , the UBSan bridge: the U crc32 contract): live GzUW/UCrc_kit.v md5                                  (gzio UBSan) moved to ZL2W/RtImageU by                   (crc32_z code -0x1c8c, tables -0x288, U framework -> its W5V / W5U twins) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(** * GzUW.UCrc_kit — crc32_z on gzio_fuzzer's patched UBSan link: addresses, tables, statements (U-B2,
    learnings-courier,           )

    zlib's crc32_z (W = 4, N = 5, little endian) at        , crc32 (len zero-extended, a tail jump) at        .
    The UBSan build traps (unimp at        ) on a pointer increment that would wrap and on a misaligned word
    pointer; under the premises the traps are never taken ([Z_ukit]'s [ustep] / [gdecide_false]).
    - The model is the plain gzio proof's braided [CkModel.crc32_z_model], which [CkMathCrc.crc32_z_model_spec]
      proves bytewise; [crc32_spec_upd] makes it [DeflateLz.crc32_upd].  This is the ASan walk's model (GzCrcA),
      with the same lemmas: only the machine side is new.
    - [crc32_stmtU] is [Zg_adler32_iface.adler32_stmt]'s shape at crc32's entry (read_buf's crc32 arm calls it the
      way it calls adler32). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks Require CkTables CkXt CkModel CkMathCrc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module CT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkTables.
Module CX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkXt.
Module CM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkModel.
Module CC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.GzW.S1.cks.CkMathCrc.
(* kitfix4 alias stage: Module UR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_rod expanded *)
(* kitfix4 alias stage: Module UV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview expanded *)

Local Notation wz := (Z_to_bv 64).

(** crc32_z's entry, its frame, its trap, crc32's entry, and the two tables *)
Definition Z_CRC32_Z : Z := (symaddr Symbols.Ubsan.s_crc32_z).
Definition CRCU_FRAME : Z := 112.
Definition CRCU_TRAP : Z := (symaddr (Symbols.Ubsan.s_crc32_z + 0x778)%Z).
Definition Z_CRC32 : Z := (symaddr Symbols.Ubsan.s_crc32).
Definition CRCU_CTAB : Z := (symaddr Symbols.Ubsan.s_crc_table).
Definition CRCU_BTAB : Z := (symaddr Symbols.Ubsan.s_crc_braid_table).

(* ------------------------------------------------------------------------- *)
(* The model (GzCrcA.CrcA_kit's lemmas)                                      *)
(* ------------------------------------------------------------------------- *)

Lemma xtn_same : forall n c, CX.xtn n c = ZChecksum.xtn n c.
Proof. induction n as [|n IH]; intros c; [reflexivity|]. cbn [CX.xtn ZChecksum.xtn]. rewrite IH. reflexivity. Qed.

(** (GzCrcA's proof closed this by [f_equal], a conversion through both [xtn 8]: 37 s, and 101 s at Qed) *)
Lemma crc_step_same : forall c b, CX.crc_step c b = ZChecksum.crc_step c b.
Proof. intros c b. unfold CX.crc_step, ZChecksum.crc_step. apply xtn_same. Qed.

Lemma crc_fold_same : forall bs c, CX.crc_fold c bs = ZChecksum.crc_fold c bs.
Proof.
  induction bs as [|b bs IH]; intros c; [reflexivity|].
  change (CX.crc_fold c (b :: bs)) with (CX.crc_fold (CX.crc_step c b) bs).
  change (ZChecksum.crc_fold c (b :: bs)) with (ZChecksum.crc_fold (ZChecksum.crc_step c b) bs).
  rewrite IH, crc_step_same. reflexivity.
Qed.

Lemma crc_pre_same : forall c, CM.crc_pre c = Z.lxor (wrap32 c) MASK32.
Proof.
  intros c. unfold CM.crc_pre, CM.M32, wrap32, MASK32. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lnot_spec, Z.lxor_spec, Z.land_spec by lia.
  destruct (Z.testbit 4294967295 n), (Z.testbit c n); reflexivity.
Qed.

Lemma crc32_spec_upd : forall c bs, CC.crc32_spec c bs = crc32_upd c bs.
Proof.
  intros c bs. unfold CC.crc32_spec, crc32_upd, crc32_model.
  rewrite crc_pre_same, crc_fold_same. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The tables, read from the image                                           *)
(* ------------------------------------------------------------------------- *)

Definition ctab_ws : list word := map wz CT.crc_table.
Definition btab_ws : list word := map wz (concat CT.crc_braid_table).

Ltac crc_rod_tac := intros m MI; apply ro_bytes_at; [exact MI| unfold CRCU_CTAB, CRCU_BTAB; lia
  | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].

Lemma rod_ctab : forall m, mem_inv usegs m -> bytes_at usegs m CRCU_CTAB (u32s ctab_ws).
Proof. crc_rod_tac. Qed.
Lemma rod_btab : forall m, mem_inv usegs m -> bytes_at usegs m CRCU_BTAB (u32s btab_ws).
Proof. crc_rod_tac. Qed.

Lemma ctab_len : length CT.crc_table = 256%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma btab_concat_len : length (concat CT.crc_braid_table) = 1024%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma ctab_nth : forall i, 0 <= i < 256 -> nth_error ctab_ws (Z.to_nat i) = Some (wz (CT.ctab i)).
Proof.
  intros i Hi. unfold ctab_ws, CT.ctab. rewrite nth_error_map.
  rewrite (nth_error_nth' CT.crc_table 0) by (rewrite ctab_len; lia). reflexivity.
Qed.

(** crc_braid_table[k][i] is row-major in the image: entry 256 k + i *)
Definition btab_row_ok (k : Z) : bool :=
  forallb (fun i => Z.eqb (nth (Z.to_nat (256 * k + i)) (concat CT.crc_braid_table) 0) (CT.btab k i)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.zseq 256).
Lemma btab_rows_ok : forallb btab_row_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.zseq 4) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma btab_nth : forall k i, 0 <= k < 4 -> 0 <= i < 256 ->
  nth_error btab_ws (Z.to_nat (256 * k + i)) = Some (wz (CT.btab k i)).
Proof.
  intros k i Hk Hi. unfold btab_ws. rewrite nth_error_map.
  rewrite (nth_error_nth' _ 0) by (rewrite btab_concat_len; lia).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_rod.zforall_lt btab_row_ok 4 btab_rows_ok k Hk) as Hr. unfold btab_row_ok in Hr.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_rod.zforall_lt _ 256 Hr i Hi) as He. cbv beta in He. apply Z.eqb_eq in He. rewrite He. reflexivity.
Qed.

Lemma ctab_range : forall i, 0 <= CT.ctab i < 2^32.
Proof. exact CC.ctab_range. Qed.
Lemma btab_range : forall k i, 0 <= CT.btab k i < 2^32.
Proof. exact CC.btab_range. Qed.

(** crc_table[i] and crc_braid_table[k][i], read at any spelling of their address *)
Lemma ctab_rd : forall m i a, mem_inv usegs m -> 0 <= i < 256 -> a = CRCU_CTAB + 4 * i ->
  ov_read_bytes usegs m (wa a) 4 = Some (le4 (wz (CT.ctab i))).
Proof.
  intros m i a MI Hi Ha.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_rod.u32ro_read m CRCU_CTAB ctab_ws i _ (wa a) (rod_ctab m MI) (ctab_nth i Hi) ltac:(lia)).
  rewrite Ha. reflexivity.
Qed.

Lemma btab_rd : forall m k i a, mem_inv usegs m -> 0 <= k < 4 -> 0 <= i < 256 -> a = CRCU_BTAB + 1024 * k + 4 * i ->
  ov_read_bytes usegs m (wa a) 4 = Some (le4 (wz (CT.btab k i))).
Proof.
  intros m k i a MI Hk Hi Ha.
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_rod.u32ro_read m CRCU_BTAB btab_ws (256 * k + i) _ (wa a) (rod_btab m MI) (btab_nth k i Hk Hi) ltac:(lia)).
  rewrite Ha. f_equal. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Low-32-bit arithmetic (GzCrcA's CrcA_lanes / CrcA_bytes / CrcA_braid)     *)
(* ------------------------------------------------------------------------- *)

Lemma testbit_small_high : forall x k n, 0 <= x < 2 ^ k -> 0 <= k <= n -> Z.testbit x n = false.
Proof.
  intros x k n Hx Hk. rewrite <- (Z.mod_small x (2 ^ k)) by lia. apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma lxor_mod32 : forall a b, Z.lxor a b mod 2^32 = Z.lxor (a mod 2^32) (b mod 2^32).
Proof.
  intros a b. apply Z.bits_inj'. intros n Hn. destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite Z.lxor_spec, !Z.mod_pow2_bits_low, Z.lxor_spec by lia. reflexivity.
  - rewrite Z.lxor_spec, !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma land_shiftr_mod32 : forall X s M, 0 <= s <= 32 -> 0 <= M < 2 ^ (32 - s) ->
  Z.land (Z.shiftr X s) M = Z.land (Z.shiftr (X mod 2^32) s) M.
Proof.
  intros X s M Hs HM. apply Z.bits_inj'. intros n Hn.
  rewrite !Z.land_spec, !Z.shiftr_spec by lia.
  destruct (Z.ltb_spec n (32 - s)) as [H|H].
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (testbit_small_high M (32 - s) n) by lia. rewrite !andb_false_r. reflexivity.
Qed.

Lemma land_mod32 : forall X M, 0 <= M < 2 ^ 32 -> Z.land X M = Z.land (X mod 2^32) M.
Proof.
  intros X M HM. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (testbit_small_high M 32 n) by lia. rewrite !andb_false_r. reflexivity.
Qed.

Lemma idx_shift : forall x s, 0 <= s ->
  Z.land (Z.shiftr x s) 1020 = 4 * Z.land (Z.shiftr x (s + 2)) 255.
Proof.
  intros x s Hs.
  replace (4 * Z.land (Z.shiftr x (s + 2)) 255) with (Z.shiftl (Z.land (Z.shiftr x (s + 2)) 255) 2)
    by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.shiftr_spec by lia.
  destruct (Z.ltb_spec n 2) as [H|H].
  - rewrite Z.shiftl_spec_low by lia.
    assert (E : Z.testbit 1020 n = false)
      by (destruct (Z.eq_dec n 0) as [->|]; [reflexivity| assert (n = 1) by lia; subst; reflexivity]).
    rewrite E. apply andb_false_r.
  - rewrite Z.shiftl_spec by lia. rewrite Z.land_spec, Z.shiftr_spec by lia.
    replace (n - 2 + (s + 2)) with (n + s) by lia. f_equal.
    change 1020 with (Z.shiftl 255 2). rewrite Z.shiftl_spec by lia. reflexivity.
Qed.

Lemma idx6 : forall x, Z.land (Z.shiftr x 6) 1020 = 4 * Z.land (Z.shiftr x 8) 255.
Proof. intros x. apply (idx_shift x 6). lia. Qed.
Lemma idx14 : forall x, Z.land (Z.shiftr x 14) 1020 = 4 * Z.land (Z.shiftr x 16) 255.
Proof. intros x. apply (idx_shift x 14). lia. Qed.


Lemma lxor_range : forall k x y, 0 <= k -> 0 <= x < 2^k -> 0 <= y < 2^k -> 0 <= Z.lxor x y < 2^k.
Proof.
  intros k x y Hk Hx Hy.
  assert (E : Z.lxor x y = (Z.lxor x y) mod 2^k).
  { apply Z.bits_inj'. intros n Hn. destruct (Z.ltb_spec n k) as [H|H].
    - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.lxor_spec.
      rewrite (testbit_small_high x k n), (testbit_small_high y k n) by lia. reflexivity. }
  rewrite E. apply Z.mod_pos_bound. lia.
Qed.

Lemma lxor32_range : forall x y, 0 <= x < 2^32 -> 0 <= y < 2^32 -> 0 <= Z.lxor x y < 2^32.
Proof. intros x y Hx Hy. apply lxor_range; lia. Qed.

Lemma shiftr8_range : forall c, 0 <= c < 2^32 -> 0 <= Z.shiftr c 8 < 2^32.
Proof.
  intros c Hc. rewrite Z.shiftr_div_pow2 by lia.
  split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma crc_byte_range : forall c b, 0 <= c < 2^32 -> 0 <= CM.crc_byte c b < 2^32.
Proof.
  intros c b Hc. unfold CM.crc_byte. apply lxor32_range; [apply shiftr8_range; exact Hc| apply ctab_range].
Qed.

Lemma land255_range : forall x, 0 <= Z.land x 255 < 256.
Proof. intros x. rewrite CC.land_255. apply Z.mod_pos_bound. lia. Qed.

Lemma crc_word1_range : forall y, 0 <= y < 2^32 -> 0 <= CM.crc_word1 y < 2^32.
Proof. intros y Hy. unfold CM.crc_word1. apply lxor32_range; [apply shiftr8_range; exact Hy| apply ctab_range]. Qed.

Lemma crc_bytes_range : forall bs c, 0 <= c < 2^32 -> 0 <= CM.crc_bytes c bs < 2^32.
Proof.
  induction bs as [|b bs IH]; intros c Hc; [exact Hc|].
  rewrite CM.crc_bytes_cons. apply IH. apply crc_byte_range. exact Hc.
Qed.

Lemma land3 : forall x, 0 <= x -> Z.land x 3 = x mod 4.
Proof. intros x Hx. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma shl2 : forall y, Z.shiftl y 2 = 4 * y.
Proof. intros y. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Lemma mod64_mod32 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof.
  intros x. apply Z.bits_inj'. intros n Hn. destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (Z.mod_pow2_bits_high (x mod 2^64)), (Z.mod_pow2_bits_high x 32) by lia. reflexivity.
Qed.

Lemma sx32_mod32 : forall v, bv_unsigned (sx32 v) mod 2^32 = bv_unsigned v mod 2^32.
Proof.
  intros v. unfold sx32. rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?z) with (z mod 2^64).
  rewrite mod64_mod32.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  Z.div_mod_to_equations. lia.
Qed.

Lemma wz_mod32 : forall Y, bv_unsigned (wz Y) mod 2^32 = Y mod 2^32.
Proof. intros Y. rewrite Z_to_bv_unsigned. change (bv_wrap 64 Y) with (Y mod 2^64). apply mod64_mod32. Qed.

Lemma swrap32_mod32 : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  Z.div_mod_to_equations. lia.
Qed.

Lemma srl8_small : forall y, 0 <= y < 2^32 -> bv_swrap 32 (Z.shiftr y 8) mod 18446744073709551616 = Z.shiftr y 8.
Proof.
  intros y Hy. pose proof (shiftr8_range y Hy) as R.
  assert (R' : 0 <= Z.shiftr y 8 < 2^24)
    by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite bv_swrap_small by (change (bv_half_modulus 32) with 2147483648; lia). apply Z.mod_small. lia.
Qed.

Lemma idx24 : forall x, 0 <= x < 2^32 ->
  Z.shiftl (bv_swrap 32 (Z.shiftr x 24) mod 18446744073709551616) 2 = 4 * Z.land (Z.shiftr x 24) 255.
Proof.
  intros x Hx.
  assert (R : 0 <= Z.shiftr x 24 < 256)
    by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite bv_swrap_small by (change (bv_half_modulus 32) with 2147483648; lia).
  rewrite Z.mod_small by lia. rewrite shl2. f_equal.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite Z.mod_small by (change (2^8) with 256; lia). reflexivity.
Qed.

(** four buffer bytes as the word an lw reads *)
Lemma bytes_le_to_Z_nonneg : forall bs, 0 <= bytes_le_to_Z bs.
Proof.
  induction bs as [|b bs IH]; [cbn; lia|]. cbn [bytes_le_to_Z].
  apply Z.lor_nonneg. split; [apply bv_unsigned_in_range| apply Z.shiftl_nonneg; exact IH].
Qed.

Lemma lor_byte_low : forall (bb x : Z), 0 <= bb < 2^8 -> 0 <= x -> Z.lor bb (Z.shiftl x 8) mod 2^8 = bb.
Proof.
  intros bb x Hb Hx. rewrite <- Z.land_ones by lia. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec n 8) as [H|H].
  - rewrite Z.ones_spec_low, (Z.testbit_neg_r x (n - 8)) by lia. rewrite orb_false_r, andb_true_r. reflexivity.
  - rewrite Z.ones_spec_high by lia. rewrite andb_false_r. symmetry. apply (testbit_small_high bb 8 n); lia.
Qed.

Lemma lor_byte_high : forall (bb x : Z), 0 <= bb < 2^8 -> 0 <= x -> Z.shiftr (Z.lor bb (Z.shiftl x 8)) 8 = x.
Proof.
  intros bb x Hb Hx. apply Z.bits_inj'. intros n Hn.
  rewrite Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec by lia.
  replace (n + 8 - 8) with n by lia. rewrite (testbit_small_high bb 8 (n + 8)) by lia. reflexivity.
Qed.

Lemma le_bytes_roundtrip : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R.
  pose proof (bytes_le_to_Z_nonneg bs) as N.
  cbn [length Z_to_le_bytes bytes_le_to_Z]. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)))
      with (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8) mod 2^8).
    apply lor_byte_low; lia.
  - rewrite lor_byte_high by lia. exact IH.
Qed.

Definition w4 (b0 b1 b2 b3 : byte) : word := le_bytes_to_word [b0; b1; b2; b3].

Lemma le4_w4 : forall b0 b1 b2 b3, le4 (w4 b0 b1 b2 b3) = [b0; b1; b2; b3].
Proof.
  intros. unfold le4, w4, le_bytes_to_word. rewrite Z_to_bv_unsigned.
  change (bv_wrap 64 ?z) with (z mod 2^64).
  rewrite (Z_to_le_bytes_mod 4 _ 64) by lia.
  exact (le_bytes_roundtrip [b0; b1; b2; b3]).
Qed.

Lemma lor_byte_add : forall (bb x : Z), 0 <= bb < 2^8 -> 0 <= x -> Z.lor bb (Z.shiftl x 8) = bb + x * 2^8.
Proof.
  intros bb x Hb Hx.
  assert (D : Z.land bb (Z.shiftl x 8) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.shiftl_spec, Z.testbit_0_l by lia.
    destruct (Z.ltb_spec n 8) as [H|H].
    - rewrite (Z.testbit_neg_r x (n - 8)) by lia. apply andb_false_r.
    - rewrite (testbit_small_high bb 8 n) by lia. reflexivity. }
  rewrite <- Z.lxor_lor by exact D. rewrite <- Z.add_nocarry_lxor by exact D.
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma w4_mod32 : forall b0 b1 b2 b3,
  bv_unsigned (w4 b0 b1 b2 b3) mod 2^32 = CM.wle (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3).
Proof.
  intros. pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
  pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
  unfold bv_modulus in R0, R1, R2, R3. cbn in R0, R1, R2, R3.
  unfold w4, le_bytes_to_word. rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?z) with (z mod 2^64).
  cbn [bytes_le_to_Z]. rewrite Z.shiftl_0_l, Z.lor_0_r.
  rewrite (lor_byte_add (bv_unsigned b2)) by lia. rewrite (lor_byte_add (bv_unsigned b1)) by lia.
  rewrite (lor_byte_add (bv_unsigned b0)) by lia.
  unfold CM.wle. rewrite !Z.mod_small by lia. lia.
Qed.

(** the walk's multiply-high by 0xcccccccccccccccd and srli 4 is len / 20 *)
Lemma magic20 : forall x, 0 <= x < 2^64 ->
  Z.shiftr (Z.shiftr (x * 14757395258967641293) 64 mod 18446744073709551616) 4 = x / 20.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia.
  assert (Hd : 0 <= x * 14757395258967641293 / 2 ^ 64 < 2 ^ 64)
    by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  change 18446744073709551616 with (2 ^ 64). rewrite (Z.mod_small _ (2 ^ 64)) by exact Hd.
  rewrite Z.div_div by lia. change (2 ^ 64 * 2 ^ 4) with 295147905179352825856.
  pose proof (Z.div_mod x 20 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 20 ltac:(lia)) as Hr.
  set (q := x / 20) in *. set (r := x mod 20) in *.
  assert (Hq : 0 <= q) by (unfold q; apply Z.div_pos; lia).
  rewrite E.
  replace ((20 * q + r) * 14757395258967641293) with (q * 295147905179352825856 + (4 * q + r * 14757395258967641293)) by lia.
  rewrite Z.div_add_l by lia. rewrite (Z.div_small (4 * q + r * 14757395258967641293)) by lia. lia.
Qed.

(** the walk's ~crc (not, slli 32, srli 32) is the model's [crc_pre] *)
Lemma crc_pre_mach : forall c, 0 <= c < 2^64 -> Z.lxor c 18446744073709551615 mod 4294967296 = CM.crc_pre c.
Proof.
  intros c Hc. unfold CM.crc_pre, CM.M32. apply Z.bits_inj'. intros n Hn.
  change 4294967296 with (2^32). change 4294967295 with (Z.ones 32). change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_spec, Z.lnot_spec by lia. rewrite Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.lxor_spec, Z.testbit_ones_nonneg by lia.
    replace (n <? 64) with true by (symmetry; apply Z.ltb_lt; lia). rewrite xorb_true_r, andb_true_r. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite andb_false_r. reflexivity.
Qed.

Lemma bytes_map : forall d : list byte, CC.bytes (map (fun b : byte => bv_unsigned b) d).
Proof.
  intros d. unfold CC.bytes. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma bytes_at_skipn : forall m P (e : list byte) k, (k <= length e)%nat -> bytes_at usegs m P e ->
  bytes_at usegs m (P + Z.of_nat k) (skipn k e).
Proof.
  intros m P e k Hk BY. rewrite <- (firstn_skipn k e) in BY.
  apply (proj1 (bytes_at_app usegs m P (firstn k e) (skipn k e))) in BY. destruct BY as (_ & BY).
  rewrite length_firstn, Nat.min_l in BY by lia. exact BY.
Qed.

Lemma bytes_at_firstn : forall m P (e : list byte) k, bytes_at usegs m P e -> bytes_at usegs m P (firstn k e).
Proof.
  intros m P e k BY. rewrite <- (firstn_skipn k e) in BY.
  apply (proj1 (bytes_at_app usegs m P (firstn k e) (skipn k e))) in BY. destruct BY as (BY & _). exact BY.
Qed.

(** a lane register: its low 32 bits are the lane *)
Definition lane (x : word) (c : Z) : Prop := bv_unsigned x mod 2^32 = c.

Definition hideP (P : Prop) : Prop := P.

(* ------------------------------------------------------------------------- *)
(* The statements                                                            *)
(* ------------------------------------------------------------------------- *)

(** crc32_z(crc, buf, len) at        , in [adler32_stmt]'s shape *)
Definition crc32_z_stmtU : Prop :=
  forall (crc B lo : Z) (d : list byte)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at usegs m B d -> mem_inv usegs m ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
    (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
    evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                 (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32_Z) fc None m (seg_rom usegs)).

(** crc32(crc, buf, len) at         (read_buf's crc32 arm) *)
Definition crc32_stmtU : Prop :=
  forall (crc B lo : Z) (d : list byte)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at usegs m B d -> mem_inv usegs m ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
    (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
    evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                 (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32) fc None m (seg_rom usegs)).

(** crc32(crc, Z_NULL, len) returns 0 (deflateResetKeep's [strm->adler = crc32(0L, Z_NULL, 0)] at wrap 2) *)
Definition crc32_null_stmtU : Prop :=
  forall (crc len lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= crc < 2^64 -> 0 <= len < 2^32 -> mem_inv usegs m ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CRCU_FRAME -> bv_unsigned sp < 2^63 ->
    evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz 0) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32) fc None m (seg_rom usegs)).
