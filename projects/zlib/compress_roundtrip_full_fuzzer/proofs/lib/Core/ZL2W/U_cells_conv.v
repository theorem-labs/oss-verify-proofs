(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.U_cells_conv — turning a fresh CB 8 / CB 4 cell into a C8 / C4 word cell (          ,           ).
      A carved frame's unwritten slots come out as byte blocks; a statement that wants them as words (a local a
      callee writes through a pointer, a slot read before it is written) converts them here.  Copied from
      ClsA3.W.WCells (mmap-port), over any segment list rather than one image. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma cc_bytes_le_to_Z_range : forall bs : list byte, (0 <= bytes_le_to_Z bs < 2^(8 * Z.of_nat (length bs)))%Z.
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

Lemma cc_Z_to_le_bytes_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  pose proof (cc_bytes_le_to_Z_range bs) as HR.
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

Lemma cc_le8_bytes : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (cc_bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8)) with (2^64) in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply cc_Z_to_le_bytes_to_Z.
Qed.

Lemma cc_le4_bytes : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le4, le_bytes_to_word.
  pose proof (cc_bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 4)) with (2^32) in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply cc_Z_to_le_bytes_to_Z.
Qed.

Lemma cc_cb8 : forall segs m A pre post bs, rw_cells segs m A (pre ++ CB 8 bs :: post) ->
  rw_cells segs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros segs m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite cc_le8_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma cc_cb4 : forall segs m A pre post bs, rw_cells segs m A (pre ++ CB 4 bs :: post) ->
  rw_cells segs m A (pre ++ C4 (le_bytes_to_word bs) :: post).
Proof.
  intros segs m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite cc_le4_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

(** A CB block of 8 + 4 + 4 bytes seen as one C8 and two C4 word cells. *)
Lemma cc_cb16 : forall segs m A pre post bs, rw_cells segs m A (pre ++ CB 16 bs :: post) ->
  exists w8 w4a w4b : word, rw_cells segs m A (pre ++ C8 w8 :: C4 w4a :: C4 w4b :: post).
Proof.
  intros segs m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  exists (le_bytes_to_word (firstn 8 bs)), (le_bytes_to_word (firstn 4 (skipn 8 bs))),
         (le_bytes_to_word (skipn 12 bs)).
  assert (L8 : length (firstn 8 bs) = 8%nat) by (rewrite length_firstn; lia).
  assert (L4a : length (firstn 4 (skipn 8 bs)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  assert (L4b : length (skipn 12 bs) = 4%nat) by (rewrite length_skipn; lia).
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. cbn. tauto.
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *.
    rewrite cc_le8_bytes, cc_le4_bytes, cc_le4_bytes by assumption.
    replace (firstn 8 bs ++ firstn 4 (skipn 8 bs) ++ skipn 12 bs ++ cells_bytes post) with (bs ++ cells_bytes post).
    + exact Hb.
    + rewrite !app_assoc. f_equal.
      rewrite <- (firstn_skipn 8 bs) at 1. rewrite <- app_assoc. f_equal.
      rewrite <- (firstn_skipn 4 (skipn 8 bs)) at 1. f_equal. rewrite skipn_skipn. reflexivity.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
