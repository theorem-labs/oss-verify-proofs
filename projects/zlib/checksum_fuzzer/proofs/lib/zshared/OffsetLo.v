(* OffsetLo.v (shared walk): the low part of an auipc pair, for the I-type instructions the 93 shared
   functions use as low parts (277 loads, 213 addi, 6 jalr; 5 stores, S-type, not covered).
   A low part is [ilo_word wm d] (OffsetPair.v): the instruction [wm] with its immediate field zero, and the field
   filled with [lo12 d].  Proved once, for any [wm]:
   - ilo_bits: every field below bit 20 (opcode, rd, funct3, rs1) is [wm]'s;
   - ilo_imm: the immediate field is [lo12 d];
   then the decode of a load ([load_word]) and of a jalr ([jalr_word]) whose immediate is [lo12 d], and
   [lo_value]: the base register an auipc set plus the low part is the pair's target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import OffsetPair.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma ilo_low : forall wm L lo len, 0 <= wm < 2^20 -> 0 <= L -> Z.of_N lo + Z.of_N len <= 20 ->
  (wm + L * 2^20) / 2^(Z.of_N lo) mod 2^(Z.of_N len) = wm / 2^(Z.of_N lo) mod 2^(Z.of_N len).
Proof.
  intros wm L lo len Hw HL Hl.
  set (a := Z.of_N lo) in *. set (b := Z.of_N len) in *.
  assert (Ha : 0 <= a) by (subst a; lia). assert (Hb : 0 <= b) by (subst b; lia).
  replace (L * 2^20) with ((L * 2^(20 - a - b) * 2^b) * 2^a)
    by (rewrite <- !Z.mul_assoc, <- !Z.pow_add_r by lia; f_equal; f_equal; lia).
  rewrite Z.div_add by (apply Z.pow_nonzero; lia).
  rewrite Z.mod_add by (apply Z.pow_nonzero; lia).
  reflexivity.
Qed.

Lemma ilo_range : forall wm d, 0 <= wm < 2^20 -> 0 <= ilo_word wm d < 2^32.
Proof.
  intros wm d Hw. unfold ilo_word. pose proof (Z.mod_pos_bound (lo12 d) (2^12) ltac:(lia)). lia.
Qed.

(** The fields below bit 20 are [wm]'s. *)
Lemma ilo_bits : forall wm d lo len, 0 <= wm < 2^20 -> Z.of_N lo + Z.of_N len <= 20 ->
  bits lo len (Z_to_bv 32 (ilo_word wm d)) = Z_to_bv len (wm / 2^(Z.of_N lo) mod 2^(Z.of_N len)).
Proof.
  intros wm d lo len Hw Hl. apply bits_val; [apply ilo_range; exact Hw|].
  unfold ilo_word. apply ilo_low; [exact Hw | apply Z.mod_pos_bound; lia | exact Hl].
Qed.

(** The immediate field is [lo12 d]. *)
Lemma ilo_imm : forall wm d, 0 <= wm < 2^20 -> bits 20 12 (Z_to_bv 32 (ilo_word wm d)) = Z_to_bv 12 (lo12 d).
Proof.
  intros wm d Hw. pose proof (Z.mod_pos_bound (lo12 d) (2^12) ltac:(lia)) as HL.
  transitivity (Z_to_bv 12 (lo12 d mod 2^12)).
  - apply bits_val; [apply ilo_range; exact Hw|]. unfold ilo_word. cbn [Z.of_N].
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. rewrite Z.add_0_l. apply Z.mod_small. lia.
  - apply Z_to_bv_mod. rewrite Z.mod_mod by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

Lemma ilo_not_ecall : forall wm d, 0 <= wm < 2^20 -> wm mod 2^7 <> 0x73 -> is_ecall (Z_to_bv 32 (ilo_word wm d)) = false.
Proof.
  intros wm d Hw Hop. pose proof (ilo_range wm d Hw) as HW.
  pose proof (ilo_low wm (lo12 d mod 2^12) 0 7 Hw ltac:(apply Z.mod_pos_bound; lia) ltac:(cbn; lia)) as E.
  cbn [Z.of_N] in E. rewrite Z.pow_0_r, !Z.div_1_r in E.
  unfold is_ecall, bv_eqb. rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; cbn; lia).
  apply Z.eqb_neq. intros C. unfold ilo_word in C. rewrite C in E. cbv in E. lia.
Qed.

(** The base register an auipc at [pc] set to the pair's high part, plus the low part, is the target [t]. *)
Lemma lo_value : forall pc t, pair_fits (t - pc) = true ->
  (Z_to_bv 64 (pc + hi20 (t - pc) * 2^12) + sext 64 (Z_to_bv 12 (lo12 (t - pc))))%bv = Z_to_bv 64 t.
Proof.
  intros pc t _. rewrite addi_lo_value by apply lo12_range. f_equal. apply pair_target.
Qed.

(** * Loads *)

Definition load_word (f3 rd rs : Z) : Z := 0x03 + rd * 2^7 + f3 * 2^12 + rs * 2^15.
Definition ld_sz (f3 : Z) : msize := match f3 with 0 | 4 => SZ1 | 1 | 5 => SZ2 | 2 | 6 => SZ4 | _ => SZ8 end.
Definition ld_sg (f3 : Z) : bool := f3 <? 4.

Definition jalr_word (rd rs : Z) : Z := 0x67 + rd * 2^7 + rs * 2^15.

Ltac lfld := unfold load_word, jalr_word in *; Z.div_mod_to_equations; lia.

Lemma load_lo_decode : forall f3 rd rs d, 0 <= f3 < 7 -> 0 <= rd < 32 -> 0 <= rs < 32 ->
  decode_any (Z_to_bv 32 (ilo_word (load_word f3 rd rs) d))
  = Some (Load (ld_sz f3) (ld_sg f3) (Z_to_bv 5 rd) (Z_to_bv 5 rs) (Z_to_bv 12 (lo12 d)), 4).
Proof.
  intros f3 rd rs d Hf Hrd Hrs.
  assert (Hw : 0 <= load_word f3 rd rs < 2^20) by (unfold load_word; lia).
  set (w := Z_to_bv 32 (ilo_word (load_word f3 rd rs) d)).
  assert (F0 : bits 0 2 w = Z_to_bv 2 3).
  { unfold w. rewrite ilo_bits by (exact Hw || (cbn; lia)). f_equal. cbn [Z.of_N]. lfld. }
  assert (F1 : bits 0 7 w = Z_to_bv 7 0x03).
  { unfold w. rewrite ilo_bits by (exact Hw || (cbn; lia)). f_equal. cbn [Z.of_N]. lfld. }
  assert (F2 : bits 7 5 w = Z_to_bv 5 rd).
  { unfold w. rewrite ilo_bits by (exact Hw || (cbn; lia)). f_equal. cbn [Z.of_N]. lfld. }
  assert (F3 : bits 12 3 w = Z_to_bv 3 f3).
  { unfold w. rewrite ilo_bits by (exact Hw || (cbn; lia)). f_equal. cbn [Z.of_N]. lfld. }
  assert (F4 : bits 15 5 w = Z_to_bv 5 rs).
  { unfold w. rewrite ilo_bits by (exact Hw || (cbn; lia)). f_equal. cbn [Z.of_N]. lfld. }
  assert (F5 : bits 20 12 w = Z_to_bv 12 (lo12 d)) by (unfold w; apply ilo_imm; exact Hw).
  unfold decode_any. rewrite F0. change (bv_unsigned (Z_to_bv 2 3)) with 3.
  destruct (decide (3 = 3)) as [_|C]; [|congruence].
  unfold decode. rewrite F1. change (bv_unsigned (Z_to_bv 7 0x03)) with 0x03. cbv beta zeta iota.
  rewrite F3. rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia).
  unfold f_rd, f_rs1, imm_i. rewrite F2, F4, F5.
  assert (E : f3 = 0 \/ f3 = 1 \/ f3 = 2 \/ f3 = 3 \/ f3 = 4 \/ f3 = 5 \/ f3 = 6) by lia.
  destruct E as [->|[->|[->|[->|[->|[->| ->]]]]]]; reflexivity.
Qed.

Lemma jalr_lo_decode : forall rd rs d, 0 <= rd < 32 -> 0 <= rs < 32 ->
  decode_any (Z_to_bv 32 (ilo_word (jalr_word rd rs) d))
  = Some (Jalr (Z_to_bv 5 rd) (Z_to_bv 5 rs) (Z_to_bv 12 (lo12 d)), 4).
Proof.
  intros rd rs d Hrd Hrs.
  assert (Hw : 0 <= jalr_word rd rs < 2^20) by (unfold jalr_word; lia).
  set (w := Z_to_bv 32 (ilo_word (jalr_word rd rs) d)).
  assert (F0 : bits 0 2 w = Z_to_bv 2 3).
  { unfold w. rewrite ilo_bits by (exact Hw || (cbn; lia)). f_equal. cbn [Z.of_N]. lfld. }
  assert (F1 : bits 0 7 w = Z_to_bv 7 0x67).
  { unfold w. rewrite ilo_bits by (exact Hw || (cbn; lia)). f_equal. cbn [Z.of_N]. lfld. }
  assert (F2 : bits 7 5 w = Z_to_bv 5 rd).
  { unfold w. rewrite ilo_bits by (exact Hw || (cbn; lia)). f_equal. cbn [Z.of_N]. lfld. }
  assert (F3 : bits 12 3 w = Z_to_bv 3 0).
  { unfold w. rewrite ilo_bits by (exact Hw || (cbn; lia)). f_equal. cbn [Z.of_N]. lfld. }
  assert (F4 : bits 15 5 w = Z_to_bv 5 rs).
  { unfold w. rewrite ilo_bits by (exact Hw || (cbn; lia)). f_equal. cbn [Z.of_N]. lfld. }
  assert (F5 : bits 20 12 w = Z_to_bv 12 (lo12 d)) by (unfold w; apply ilo_imm; exact Hw).
  unfold decode_any. rewrite F0. change (bv_unsigned (Z_to_bv 2 3)) with 3.
  destruct (decide (3 = 3)) as [_|C]; [|congruence].
  unfold decode. rewrite F1. change (bv_unsigned (Z_to_bv 7 0x67)) with 0x67. cbv beta zeta iota.
  rewrite F3. change (bv_unsigned (Z_to_bv 3 0)) with 0. cbv beta zeta iota.
  unfold f_rd, f_rs1, imm_i. rewrite F2, F4, F5. reflexivity.
Qed.
