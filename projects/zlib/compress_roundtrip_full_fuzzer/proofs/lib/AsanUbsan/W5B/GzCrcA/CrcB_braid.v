(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/GzCrcA/CrcB_braid.v from live:BOBGzCrcB/CrcB_braid.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4gzb 0c9f3289de3c3b7d1ebc1435747aae88 *)
(** * GzCrcB.CrcB_braid: crc32_z's braided loop on gzio_fuzzer's ASan image (gzio P2a)

    The loop at         runs blks - 1 times over five words per turn (crc0..crc4 in t6, a3, s0, t5, a4), each
    word's lane through the four braid tables.  Words are lw (sign extended), so the walk keeps each lane only
    modulo 2^32 ([lane]).  The words' loads are checked against [acc] (both outcomes join); the 20 table entries'
    against crc_braid_table's zero shadow.  One spill (sd a3, 32(sp)) per turn; the slot is a [CB 8] junk cell
    again at the end of the turn ([rw_cells_merge]). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBGzCrcB.CrcB_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcB_bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzCrcA.CrcA_lanes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Local Ltac sl := zstep; if_false.

Lemma al4_add : forall p g, p mod 4 = 0 -> g mod 4 = 0 -> (p + g) mod 4 = 0.
Proof. intros p g Hp Hg. rewrite Z.add_mod, Hp, Hg by lia. reflexivity. Qed.
Lemma mod8_al4 : forall x, x mod 4 = 0 -> (x + 3) mod 8 = x mod 8 + 3.
Proof. intros x H. Z.div_mod_to_equations. lia. Qed.
Lemma shr3_al4 : forall x, 0 <= x -> x mod 4 = 0 -> Z.shiftr x 3 = (x + 3) / 8.
Proof. intros x Hx H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

(** the shadow byte of the buffer word at [a + g] (a four-byte load, a + g aligned to 4), from [acc] at its last
    byte; OK says the check (and 7; addi 3; blt) passes *)
Local Ltac az_sh4 ACC a g RS OK BB :=
  let b := fresh "b" in let SB := fresh "SB" in let OK0 := fresh "OK0" in let A4 := fresh "A4" in
  assert (A4 : (a + g) mod 4 = 0) by (apply al4_add; [assumption| reflexivity]);
  destruct (ACC (g + 3) ltac:(lia)) as (b & SB & OK0);
  replace (a + (g + 3)) with ((a + g) + 3) in SB, OK0 by lia;
  assert (BB : 0 <= bv_unsigned b < 8) by (pose proof (bv_unsigned_in_range 8 b); destruct OK0 as [?H|?H]; lia);
  assert (OK : bv_unsigned b = 0 \/ (0 < bv_unsigned b < 8 /\ (a + g) mod 8 + 3 < bv_unsigned b))
    by (destruct OK0 as [?H|?H]; [left; lia| right; split; [lia| rewrite <- (mod8_al4 (a + g) A4); lia]]);
  pose proof (u8ro_read bosegs _ _ [b] 0 b (Z_to_bv 64 (Z.shiftr (a + g) 3 + SHB)) SB eq_refl ltac:(lia)
                ltac:(unfold wa, shad; f_equal; rewrite (shr3_al4 (a + g) ltac:(lia) A4); lia)) as RS;
  clear SB OK0 A4.

(** a word's check (addi, srli, add, lb), the previous word's lw, then the join *)
Local Ltac wck ACC p g n PC :=
  zstep; zstep; zstep;
  let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
  az_sh4 ACC p g RS OK BB;
  zstep; rewrite (sxb_small _) by lia;
  zstep;
  join n PC; [zstep; sh_cases4 OK| clear OK BB RS].

(** four buffer bytes as the word an lw reads (le4 of it is the bytes, so the step machinery sees [sx32]) *)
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
  bv_unsigned (w4 b0 b1 b2 b3) mod 2^32 = ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b0) (bv_unsigned b1)
    (bv_unsigned b2) (bv_unsigned b3).
Proof.
  intros. pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
  pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
  unfold bv_modulus in R0, R1, R2, R3. cbn in R0, R1, R2, R3.
  unfold w4, le_bytes_to_word. rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?z) with (z mod 2^64).
  cbn [bytes_le_to_Z]. rewrite Z.shiftl_0_l, Z.lor_0_r.
  rewrite (lor_byte_add (bv_unsigned b2)) by lia. rewrite (lor_byte_add (bv_unsigned b1)) by lia.
  rewrite (lor_byte_add (bv_unsigned b0)) by lia.
  unfold ubsan_halts.GzW.S1.cks.CkModel.wle. rewrite !Z.mod_small by lia. lia.
Qed.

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

Lemma btab_rd : forall m k i a, mem_inv bosegs m -> 0 <= k < 4 -> 0 <= i < 256 -> a = 137472 + 1024 * k + 4 * i ->
  ov_read_bytes bosegs m (wa a) 4 = Some (le4 (wz (ubsan_halts.GzW.S1.cks.CkTables.btab k i))).
Proof.
  intros m k i a MI Hk Hi Ha.
  apply (ZA_trrod.u32ro_read m CRCB_BTAB btab_ws (256 * k + i) _ (wa a) (rod_btab m MI) (btab_nth k i Hk Hi) ltac:(lia)).
  unfold CRCB_BTAB. f_equal. lia.
Qed.

Lemma shl2 : forall y, Z.shiftl y 2 = 4 * y.
Proof. intros y. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

(** lane j's x register (word ^ crc) as an atom X: its range, and its low half is the model's x *)
Local Ltac xrem W L c w X RX MX HL :=
  let EX := fresh "EX" in
  remember (Z.lxor (bv_unsigned (sx32 W)) (bv_unsigned L)) as X eqn:EX;
  assert (RX : 0 <= X < 2^64) by (subst X; apply lxor_range; [lia| apply bv_unsigned_in_range| apply bv_unsigned_in_range]);
  assert (MX : X mod 2^32 = Z.lxor c w) by (subst X; rewrite lxor_mod32, sx32_mod32, w4_mod32, HL; apply Z.lxor_comm);
  clear EX.

(** byte 0's entry: the index is the model's, the address        + 4 i, and the read for its lw *)
Local Ltac ix0 X MX c w RD :=
  rewrite (land_mod32 X 255) by lia; rewrite MX, shl2;
  pose proof (land255_range (Z.lxor c w));
  lazymatch goal with MI : mem_inv bosegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (btab_rd mm 0 (Z.land (Z.lxor c w) 255) (137472 + 4 * Z.land (Z.lxor c w) 255) MI
                  ltac:(lia) (land255_range _) ltac:(lia)) as RD end.

Lemma add2047_1 : forall x, x + 2047 + 1 = x + 2048. Proof. intros. lia. Qed.
Lemma add2047_1025 : forall x, x + 2047 + 1025 = x + 3072. Proof. intros. lia. Qed.

Lemma idx6 : forall x, Z.land (Z.shiftr x 6) 1020 = 4 * Z.land (Z.shiftr x 8) 255.
Proof. intros x. apply (idx_shift x 6). lia. Qed.
Lemma idx14 : forall x, Z.land (Z.shiftr x 14) 1020 = 4 * Z.land (Z.shiftr x 16) 255.
Proof. intros x. apply (idx_shift x 14). lia. Qed.

(** byte 1's entry (       + 4 i + 1024) and byte 2's (       + 4 i + 2047 + 1) *)
Local Ltac ix1 X MX c w RD :=
  rewrite (idx6 X), (land_shiftr_mod32 X 8 255) by (cbn; lia); rewrite MX;
  pose proof (land255_range (Z.shiftr (Z.lxor c w) 8));
  lazymatch goal with MI : mem_inv bosegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (btab_rd mm 1 (Z.land (Z.shiftr (Z.lxor c w) 8) 255) (137472 + 4 * Z.land (Z.shiftr (Z.lxor c w) 8) 255 + 1024) MI
                  ltac:(lia) (land255_range _) ltac:(lia)) as RD end.
Local Ltac ix2 X MX c w RD :=
  rewrite (idx14 X), (land_shiftr_mod32 X 16 255) by (cbn; lia); rewrite MX; rewrite ?add2047_1;
  pose proof (land255_range (Z.shiftr (Z.lxor c w) 16));
  lazymatch goal with MI : mem_inv bosegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (btab_rd mm 2 (Z.land (Z.shiftr (Z.lxor c w) 16) 255) (137472 + 4 * Z.land (Z.shiftr (Z.lxor c w) 16) 255 + 2048) MI
                  ltac:(lia) (land255_range _) ltac:(lia)) as RD end.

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

(** byte 3's entry (srliw 24; slli 2;        + 4 i + 3072) *)
Local Ltac ix3 X MX c w RD :=
  change (bv_wrap 32 X) with (X mod 2^32); rewrite MX;
  rewrite (idx24 (Z.lxor c w)) by (apply lxor32_range; lia); rewrite ?add2047_1025;
  pose proof (land255_range (Z.shiftr (Z.lxor c w) 24));
  lazymatch goal with MI : mem_inv bosegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (btab_rd mm 3 (Z.land (Z.shiftr (Z.lxor c w) 24) 255) (137472 + 4 * Z.land (Z.shiftr (Z.lxor c w) 24) 255 + 3072) MI
                  ltac:(lia) (land255_range _) ltac:(lia)) as RD end.

Definition CRCB_BR : Z := (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x168)).
Definition CRCB_BRX : Z := (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x708)).

(** a lane register: its low 32 bits are the lane *)
Definition lane (x : word) (c : Z) : Prop := bv_unsigned x mod 2^32 = c.

Definition hideP (P : Prop) : Prop := P.

(** a new lane register's low half is braid1 of the old lane and word: push mod 2^32 to the four entries *)
Local Ltac lane_close :=
  unfold lane; unfold ubsan_halts.GzW.S1.cks.CkModel.braid1; cbv zeta;
  repeat first [ rewrite wz_mod32 | rewrite sx32_mod32 | rewrite lxor_mod32 ];
  rewrite ?(Z.mod_small (ubsan_halts.GzW.S1.cks.CkTables.btab _ _)) by (apply btab_range);
  apply Z.bits_inj'; intros ?n ?Hn; rewrite !Z.lxor_spec; btauto.

(** a compare against a small negative immediate (li a0,-k): its unsigned value *)
Lemma bvu_neg : forall z, - 2^63 <= z < 0 -> bv_unsigned (Z_to_bv 64 z) = z + 2^64.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. change (bv_wrap 64 z) with (z mod 2^64).
  symmetry. apply (Z.mod_unique z (2^64) (-1)); lia.
Qed.
Local Ltac brFk := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia;
  rewrite ?bvu_neg in K by lia; [exfalso; lia | clear K].

(** a table entry's read on the current memory (after a spill), as ix0 .. ix3 pose it *)
Local Ltac rd_at k i a RD :=
  lazymatch goal with MI : mem_inv bosegs ?mm |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (btab_rd mm k i a MI ltac:(lia) (land255_range _) ltac:(lia)) as RD end.

Section BRAID.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (m0 : mem) (lo spz : Z).
Hypothesis AM : forall m', munch [(lo, spz)] m0 m' -> wmono bosegs m0 m' -> ART RT Σ m'.
Hypothesis ORb : shz_or RT Σ CRCB_BTAB 4096.

Lemma crcB_braid_loop : forall (n : nat) (p : Z) (bs : list byte) (L0 L1 L2 L3 L4 : word) (c0 c1 c2 c3 c4 : Z)
    (ra sp gp tp t0 t1 s0 s1 a0 a2 a4 s6 s7 s8 s9 s10 s11 t3 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (j24 j32 : list byte) (wb w8 : word) (sv : list cell) (m : mem),
  (20 * S n <= length bs)%nat -> 0 < p -> p mod 4 = 0 -> p + Z.of_nat (length bs) < 2^47 ->
  (p + Z.of_nat (length bs) <= bv_unsigned sp \/ bv_unsigned sp + 144 <= p) ->
  lo <= bv_unsigned sp -> bv_unsigned sp + 144 <= spz -> 0x7fff7f800000 <= lo ->
  lane L0 c0 -> lane L1 c1 -> lane L2 c2 -> lane L3 c3 -> lane L4 c4 ->
  munch [(lo, spz)] m0 m -> wmono bosegs m0 m -> mem_inv bosegs m -> length j24 = 8%nat -> length j32 = 8%nat ->
  rw_cells bosegs m (bv_unsigned sp) (C8 wb :: C8 w8 :: C8 (wz 0) :: CB 8 j24 :: CB 8 j32 :: sv) ->
  bytes_at bosegs m p bs -> acc bosegs m p (Z.of_nat (length bs)) ->
  evt bosegs (fun ms' => exists (L0' L1' L2' L3' L4' ra' t0' t1' s0' s1' a0' a4' s7' s8' s9' s10' s11' t3' t5' t6' : word)
                               (j24' j32' : list byte) (m' : mem),
      ms' = MS (mkR ra' sp gp tp t0' t1' (wz 0) s0' s1' a0' (wz (p + 20 * Z.of_nat (S n))) a2 (wz (p + 20 * Z.of_nat (S n))) a4'
                    L0' L4' (wz SHB) w8 (wz CRCB_BTAB) L2' L1' s6 s7' s8' s9' s10' s11' t3' L3' t5' t6')
               F (wz CRCB_BRX) fc None m' (seg_rom bosegs)
      /\ munch [(bv_unsigned sp + 24, bv_unsigned sp + 40)] m m' /\ wmono bosegs m m'
      /\ munch [(lo, spz)] m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m' /\ length j24' = 8%nat /\ length j32' = 8%nat
      /\ rw_cells bosegs m' (bv_unsigned sp) (C8 wb :: C8 w8 :: C8 (wz 0) :: CB 8 j24' :: CB 8 j32' :: sv)
      /\ (let cs := ubsan_halts.GzW.S1.cks.CkModel.braid_state [c0; c1; c2; c3; c4] (S n) (map (fun b : byte =>
        bv_unsigned b) bs) in
          lane L0' (nth 0 cs 0) /\ lane L1' (nth 1 cs 0) /\ lane L2' (nth 2 cs 0) /\ lane L3' (nth 3 cs 0) /\ lane L4' (nth 4 cs 0)))
    (MS (mkR ra sp gp tp t0 t1 (wz (Z.of_nat (S n))) s0 s1 a0 (wz p) a2 (wz p) a4 L0 L4 (wz SHB) w8 (wz CRCB_BTAB)
             L2 L1 s6 s7 s8 s9 s10 s11 t3 L3 t5 t6)
        F (wz CRCB_BR) fc None m (seg_rom bosegs)).
Proof using AF AM ORb.
  intros n. induction n as [n IH] using lt_wf_ind. intros until m.
  intros LEN PP P4 PH DJ LO1 LO2 LOW HL0 HL1 HL2 HL3 HL4 MU WM MI J24 J32 FR BY ACC.
  unfold CRCB_BR, CRCB_BRX, CRCB_BTAB, CRCB_CTAB.
  pose proof ORb as ORb'. unfold CRCB_BTAB in ORb'.
  pose proof (munch_refl [(bv_unsigned sp + 24, bv_unsigned sp + 40)] m) as MUs. pose proof (wmono_refl bosegs m) as WMs.
  destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 [|b9 [|b10 [|b11 [|b12 [|b13 [|b14 [|b15 [|b16 [|b17 [|b18 [|b19 rest]]]]]]]]]]]]]]]]]]]];
    try (cbn [length] in LEN; lia).
  cbn [length] in LEN, PH, DJ, ACC |- *.
  set (blk := [b0; b1; b2; b3; b4; b5; b6; b7; b8; b9; b10; b11; b12; b13; b14; b15; b16; b17; b18; b19]).
  apply (proj1 (bytes_at_app bosegs m p blk rest)) in BY. destruct BY as (BY20 & BYr).
  pose proof (bytes_at_ov_read bosegs m p blk 0 4 BY20 ltac:(cbn; lia)) as RW0.
  pose proof (bytes_at_ov_read bosegs m p blk 4 4 BY20 ltac:(cbn; lia)) as RW1.
  pose proof (bytes_at_ov_read bosegs m p blk 8 4 BY20 ltac:(cbn; lia)) as RW2.
  pose proof (bytes_at_ov_read bosegs m p blk 12 4 BY20 ltac:(cbn; lia)) as RW3.
  pose proof (bytes_at_ov_read bosegs m p blk 16 4 BY20 ltac:(cbn; lia)) as RW4.
  cbn [blk firstn skipn Z.of_nat Pos.of_succ_nat Pos.succ] in RW0, RW1, RW2, RW3, RW4.
  rewrite Z.add_0_r in RW0.
  change (Z.of_nat 4) with 4 in RW1. change (Z.of_nat 8) with 8 in RW2.
  change (Z.of_nat 12) with 12 in RW3. change (Z.of_nat 16) with 16 in RW4.
  rewrite <- le4_w4 in RW0, RW1, RW2, RW3, RW4.
  (* the turn head's check: the slot at sp + 16 is zero *)
  zstep. sl.
  (* the five words' shadows and the pointer-overflow checks; each shadow check's outcomes join after it *)
  zstep. zstep.
  let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
    az_sh4 ACC p 0 RS OK BB; rewrite ?Z.add_0_r in RS, OK;
    zstep; rewrite (sxb_small _) by lia; join 14 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x180)); [zstep; sh_cases4 OK|
      clear OK BB RS].
  zstep. zstep. brFk.
  wck ACC p 4 28 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x1a0)).
  zstep. zstep. brFk.
  wck ACC p 8 30 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x1c0)).
  zstep. zstep. brFk.
  wck ACC p 12 31 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x1e0)).
  zstep. zstep. brFk. zstep. zstep. brFk.
  wck ACC p 16 8 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x208)).
  set (w0 := ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3)).
  set (w1 := ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b4) (bv_unsigned b5) (bv_unsigned b6) (bv_unsigned b7)).
  set (w2 := ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b8) (bv_unsigned b9) (bv_unsigned b10) (bv_unsigned b11)).
  set (w3 := ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b12) (bv_unsigned b13) (bv_unsigned b14) (bv_unsigned
    b15)).
  set (w4' := ubsan_halts.GzW.S1.cks.CkModel.wle (bv_unsigned b16) (bv_unsigned b17) (bv_unsigned b18) (bv_unsigned
    b19)).
  unfold lane in HL0, HL1, HL2, HL3, HL4.
  assert (Rc0 : 0 <= c0 < 2^32) by (rewrite <- HL0; apply Z.mod_pos_bound; lia).
  assert (Rc1 : 0 <= c1 < 2^32) by (rewrite <- HL1; apply Z.mod_pos_bound; lia).
  assert (Rc2 : 0 <= c2 < 2^32) by (rewrite <- HL2; apply Z.mod_pos_bound; lia).
  assert (Rc3 : 0 <= c3 < 2^32) by (rewrite <- HL3; apply Z.mod_pos_bound; lia).
  assert (Rc4 : 0 <= c4 < 2^32) by (rewrite <- HL4; apply Z.mod_pos_bound; lia).
  assert (Rw0 : 0 <= w0 < 2^32) by (unfold w0; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rw1 : 0 <= w1 < 2^32) by (unfold w1; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rw2 : 0 <= w2 < 2^32) by (unfold w2; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rw3 : 0 <= w3 < 2^32) by (unfold w3; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  assert (Rw4 : 0 <= w4' < 2^32) by (unfold w4'; rewrite <- w4_mod32; apply Z.mod_pos_bound; lia).
  (*                       *) zstep. xrem (w4 b0 b1 b2 b3) L0 c0 w0 X0 RX0 MX0 HL0.
  (*                       *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                       *) ix0 X0 MX0 c0 w0 RD00. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                                       *) sl.
  (*                       *) zstep. xrem (w4 b4 b5 b6 b7) L1 c1 w1 X1 RX1 MX1 HL1.
  (*                       *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                       *) ix0 X1 MX1 c1 w1 RD10. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                      *) zstep. xrem (w4 b8 b9 b10 b11) L2 c2 w2 X2 RX2 MX2 HL2.
  (*                      *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                       *) ix0 X2 MX2 c2 w2 RD20. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                      *) zstep. xrem (w4 b12 b13 b14 b15) L3 c3 w3 X3 RX3 MX3 HL3.
  (*                      *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                       *) ix0 X3 MX3 c3 w3 RD30. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                      *) zstep. xrem (w4 b16 b17 b18 b19) L4 c4 w4' X4 RX4 MX4 HL4.
  (*                      *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                       *) ix0 X4 MX4 c4 w4' RD40. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                        *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                       *) ix1 X0 MX0 c0 w0 RD01. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                        *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                       *) ix1 X1 MX1 c1 w1 RD11. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                       *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                       *) ix1 X2 MX2 c2 w2 RD21. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                       *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                       *) ix1 X3 MX3 c3 w3 RD31. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                       *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                       *) ix1 X4 MX4 c4 w4' RD41. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                        *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                     *) zstep.
  (*                       *) ix2 X0 MX0 c0 w0 RD02. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                        *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                     *) zstep.
  (*                       *) ix2 X1 MX1 c1 w1 RD12. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                       *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                     *) zstep.
  (*                       *) ix2 X2 MX2 c2 w2 RD22. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                      *) lazymatch type of BYr with ?T => change T with (hideP T) in BYr end. zs.
  (*                                       *) sl.
  (*                      *) zs.
  (*                  *) zstep.
  (*                       *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                     *) zstep.
  (*                       *) ix2 X3 MX3 c3 w3 RD32. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) clear RD22. rd_at 2 (Z.land (Z.shiftr (Z.lxor c2 w2) 16) 255) (137472 + 4 * Z.land (Z.shiftr (Z.lxor c2 w2) 16) 255 + 2048) RD22. zstep.
  (*                                       *) sl.
  (*                  *) zstep.
  (*                       *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                     *) zstep.
  (*                       *) ix2 X4 MX4 c4 w4' RD42. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                  *) zstep.
  (*                          *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                        *) zstep.
  (*                       *) ix3 X0 MX0 c0 w0 RD03. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                                       *) sl.
  (*                  *) zstep.
  (*                          *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                        *) zstep.
  (*                       *) ix3 X1 MX1 c1 w1 RD13. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                                       *) sl.
  (*                  *) zstep.
  (*                         *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                        *) zstep.
  (*                        *) zstep.
  (*                       *) ix3 X2 MX2 c2 w2 RD23. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                         *) zstep.
  (*                        *) zstep.
  (*                       *) zstep.
  (*                        *) zstep.
  (*                      *) zstep.
  (*                       *) ix3 X3 MX3 c3 w3 RD33. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                         *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                       *) ix3 X4 MX4 c4 w4' RD43. zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                     *) zstep.
  (*                                       *) sl.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                       *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                                       *) zstep.
  (* the turn's facts on the new memory: the spill slots junk cells again, the rest of the buffer *)
  pose proof (rw_cells_merge bosegs _ _ [C8 wb; C8 w8; C8 (wz 0)] [C8 _] (C8 _ :: sv) FR) as FRm1.
  cbn [app cells_size csize Nat.add] in FRm1. clear FR.
  pose proof (rw_cells_merge bosegs _ _ [C8 wb; C8 w8; C8 (wz 0); CB 8 _] [C8 _] sv FRm1) as FRm.
  cbn [app cells_size csize Nat.add] in FRm. clear FRm1.
  unfold hideP in BYr. replace (p + Z.of_nat (length blk)) with (p + 20) in BYr by (unfold blk; cbn; lia).
  pose proof (bytes_at_transport bosegs _ m _ _ _ BYr MUs ltac:(cbn [disjoint_from]; split; [lia| exact I])) as BYr1.
  pose proof (acc_transport1 _ _ m _ p _ ACC MUs ltac:(lia) ltac:(lia) ltac:(unfold shad, SHB; Z.div_mod_to_equations; lia)) as ACC1.
  rewrite ubsan_halts.GzW.S1.cks.CkMathCrc.braid_state_S_front. cbn [firstn skipn map].
  cbn [ubsan_halts.GzW.S1.cks.CkModel.braid_step map combine ubsan_halts.GzW.S1.cks.CkModel.words_le fst snd]. fold w0
    w1 w2 w3 w4'.
  if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* another turn *)
    destruct n as [|n']; [lia|].
    replace (Z.of_nat (S (S n')) + -1) with (Z.of_nat (S n')) by lia.
    replace (p + 20 * Z.of_nat (S (S n'))) with (p + 20 + 20 * Z.of_nat (S n')) by lia.
    eapply evt_mono.
    + eapply (IH n' ltac:(lia) (p + 20) rest _ _ _ _ _ (ubsan_halts.GzW.S1.cks.CkModel.braid1 c0 w0)
      (ubsan_halts.GzW.S1.cks.CkModel.braid1 c1 w1) (ubsan_halts.GzW.S1.cks.CkModel.braid1 c2 w2)
                 (ubsan_halts.GzW.S1.cks.CkModel.braid1 c3 w3) (ubsan_halts.GzW.S1.cks.CkModel.braid1 c4 w4')).
      all: first [ lane_close | lia | exact MU | exact WM | exact MI
                 | (cbn [cells_bytes cbytes]; rewrite ?app_nil_r; apply length_le8) | exact FRm | exact BYr1
                 | exact (acc_sub bosegs _ p _ (p + 20) (Z.of_nat (length rest)) ACC1 ltac:(lia) ltac:(lia)) ].
    + cbv beta. intros ms' HPOST. cbv zeta in HPOST.
      destruct HPOST as (L0'' & L1'' & L2'' & L3'' & L4'' & ra' & t0' & t1' & s0' & s1' & a0' & a4' & s7' & s8' & s9' & s10'
                     & s11' & t3' & t5' & t6' & j24'' & j32'' & m'' & -> & MU1 & WM1 & MU2 & WM2 & MI2 & J2 & J3 & FR2 & LN).
      exists L0'', L1'', L2'', L3'', L4'', ra', t0', t1', s0', s1', a0', a4', s7', s8', s9', s10', s11', t3', t5', t6', j24'', j32'', m''.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MUs| exact MU1]|]. split; [eapply wmono_trans; [exact WMs| exact WM1]|].
      split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2|]. split; [exact J2|]. split; [exact J3|]. split; [exact FR2|].
      cbv zeta. exact LN.
  - (* the last turn: out *)
    assert (En : n = 0%nat) by lia. subst n.
    change (Z.of_nat 1) with 1. replace (p + 20 * 1) with (p + 20) by lia.
    zstep. apply evt_done. cbv zeta.
    exn_20. eexists (cells_bytes [C8 _]). eexists (cells_bytes [C8 _]). eexists.
    split; [reflexivity|]. split; [exact MUs|]. split; [exact WMs|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [(cbn [cells_bytes cbytes]; rewrite ?app_nil_r; apply length_le8)|]. split; [(cbn [cells_bytes cbytes]; rewrite ?app_nil_r; apply length_le8)|]. split; [exact FRm|].
    cbn [ubsan_halts.GzW.S1.cks.CkModel.braid_state ubsan_halts.GzW.S1.cks.CkModel.braid_run
      ubsan_halts.GzW.S1.cks.CkModel.blocks_of nth].
    repeat split; lane_close.
Qed.
End BRAID.
