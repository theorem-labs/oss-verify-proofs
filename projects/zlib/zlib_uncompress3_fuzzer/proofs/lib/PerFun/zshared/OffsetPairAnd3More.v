(* SPDX-License-Identifier: MIT *)
(* 4 modules, each named after the file that it was; other files name them OffsetPairAnd3More.<module>: OffsetPair,
   CodeAt, OffsetLo, SymZb. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics Riscv.Prelude Riscv.Instr
  Riscv.Decode Riscv.DecodeC Riscv.Sem LinuxProcessSem.MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module OffsetPair.
(* module OffsetPair (shared walk): how a RISC-V instruction holds an offset to another symbol, proved
   once for every offset.  A masked instruction has its offset field zero; a filled one has the field set from
   [target - pc].  For [jal], the 20-bit J field holds the whole offset; for an [auipc] pair, [auipc] holds the high
   20 bits and the next instruction ([jalr], [addi] or a load) the low 12 bits, which sum to the offset.  The lemmas
   say what the filled words decode to and where the offsets lead.  No machine state, no image. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Open Scope Z_scope.

(** * Bit-field arithmetic *)

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma Z_to_bv_mod : forall n x y, x mod 2^(Z.of_N n) = y mod 2^(Z.of_N n) -> Z_to_bv n x = Z_to_bv n y.
Proof. intros n x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. exact H. Qed.

Lemma bits_lit : forall lo len W, 0 <= W < 2^32 ->
  bits lo len (Z_to_bv 32 W) = Z_to_bv len (W / 2^(Z.of_N lo)).
Proof.
  intros lo len W HW. unfold bits. apply bv_eq. rewrite bv_extract_unsigned, !Z_to_bv_unsigned.
  rewrite (bv_wrap_small 32 W) by (unfold bv_modulus; cbn; lia).
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma lor_mul_add : forall x y k, 0 <= k -> 0 <= y < 2^k -> Z.lor (x * 2^k) y = x * 2^k + y.
Proof.
  intros x y k Hk Hy.
  assert (L : Z.land (x * 2^k) y = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i k) as [C|C].
    - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - rewrite <- (Z.mod_small y (2^k)) by lia. rewrite Z.mod_pow2_bits_high by lia. apply andb_false_r. }
  rewrite <- Z.lxor_lor by exact L. symmetry. apply Z.add_nocarry_lxor. exact L.
Qed.

Lemma concat_u : forall n n1 n2 (x : bv n1) (y : bv n2), n = (n1 + n2)%N ->
  bv_unsigned (bv_concat n x y) = bv_unsigned x * 2^(Z.of_N n2) + bv_unsigned y.
Proof.
  intros n n1 n2 x y E. rewrite bv_concat_unsigned by exact E. rewrite Z.shiftl_mul_pow2 by lia.
  apply lor_mul_add; [lia|]. pose proof (bv_unsigned_in_range n2 y) as R. unfold bv_modulus in R. lia.
Qed.

(** * jal: a 21-bit even offset in the J field *)

Definition jenc (d : Z) : Z :=
  ((d / 2^20) mod 2) * 2^31 + ((d / 2) mod 2^10) * 2^21 + ((d / 2^11) mod 2) * 2^20 + ((d / 2^12) mod 2^8) * 2^12.

(** [jal rd, pc + d]; [jal_word rd 0] is the masked word. *)
Definition jal_word (rd d : Z) : Z := 0x6f + rd * 2^7 + jenc d.

Section JFields.
  Variables (rd d : Z).
  Hypothesis Hrd : 0 <= rd < 32.
  Let f20 := (d / 2^20) mod 2.
  Let f1 := (d / 2) mod 2^10.
  Let f11 := (d / 2^11) mod 2.
  Let f12 := (d / 2^12) mod 2^8.
  Lemma jal_word_eq : jal_word rd d = 0x6f + rd * 2^7 + f20 * 2^31 + f1 * 2^21 + f11 * 2^20 + f12 * 2^12.
  Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd; @d; @Hrd; @f20; @f1; @f11; @f12; @f; @L]). unfold jal_word, jenc.
    subst f20 f1 f11 f12. lia. Qed.
  Lemma jf_ranges : 0 <= f20 < 2 /\ 0 <= f1 < 2^10 /\ 0 <= f11 < 2 /\ 0 <= f12 < 2^8.
  Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd; @d; @Hrd; @f20; @f1; @f11; @f12; @f; @L]). subst f20 f1 f11 f12.
    repeat split; apply Z.mod_pos_bound; lia. Qed.
  Lemma jal_word_range : 0 <= jal_word rd d < 2^32.
  Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd; @d; @Hrd; @f; @L]). rewrite jal_word_eq. pose proof jf_ranges. lia.
    Qed.
  Ltac jfld := rewrite jal_word_eq; pose proof jf_ranges; Z.div_mod_to_equations; lia.
  Lemma jf_op2 : jal_word rd d / 2^(Z.of_N 0) mod 2^(Z.of_N 2) = 3. Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd;
    @d; @Hrd; @f; @L]). cbn [Z.of_N]. jfld. Qed.
  Lemma jf_op : jal_word rd d / 2^(Z.of_N 0) mod 2^(Z.of_N 7) = 0x6f. Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd;
    @d; @Hrd; @f; @L]). cbn [Z.of_N]. jfld. Qed.
  Lemma jf_rd : jal_word rd d / 2^(Z.of_N 7) mod 2^(Z.of_N 5) = rd. Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd;
    @d; @Hrd; @f; @L]). cbn [Z.of_N]. jfld. Qed.
  Lemma jf_31 : jal_word rd d / 2^(Z.of_N 31) mod 2^(Z.of_N 1) = f20. Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd;
    @d; @Hrd; @f; @L]). cbn [Z.of_N]. jfld. Qed.
  Lemma jf_12 : jal_word rd d / 2^(Z.of_N 12) mod 2^(Z.of_N 8) = f12. Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd;
    @d; @Hrd; @f; @L]). cbn [Z.of_N]. jfld. Qed.
  Lemma jf_20 : jal_word rd d / 2^(Z.of_N 20) mod 2^(Z.of_N 1) = f11. Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd;
    @d; @Hrd; @f; @L]). cbn [Z.of_N]. jfld. Qed.
  Lemma jf_21 : jal_word rd d / 2^(Z.of_N 21) mod 2^(Z.of_N 10) = f1. Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd;
    @d; @Hrd; @f; @L]). cbn [Z.of_N]. rewrite jal_word_eq. pose proof jf_ranges as (? & ? & ? & ?).
    symmetry. apply (Z.mod_unique_pos _ _ f20); [lia|].
    symmetry. apply (Z.div_unique_pos _ _ _ (0x6f + rd * 2^7 + f11 * 2^20 + f12 * 2^12)); lia. Qed.
  Lemma jf_join : Z.even d = true -> f20 * 2^20 + (f12 * 2^12 + (f11 * 2^11 + (f1 * 2 + 0))) = d mod 2^21.
  Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd; @d; @Hrd; @f20; @f1; @f11; @f12; @f; @L]).
    intros He. apply Z.even_spec in He. destruct He as [e ->]. subst f20 f1 f11 f12.
    Z.div_mod_to_equations. lia.
  Qed.
End JFields.

Lemma bits_val : forall lo len W v, 0 <= W < 2^32 -> W / 2^(Z.of_N lo) mod 2^(Z.of_N len) = v ->
  bits lo len (Z_to_bv 32 W) = Z_to_bv len v.
Proof.
  intros lo len W v HW E. rewrite bits_lit by exact HW. apply Z_to_bv_mod.
  rewrite <- E. rewrite Z.mod_mod by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

Lemma jal_decode : forall rd d, 0 <= rd < 32 -> Z.even d = true ->
  decode_any (Z_to_bv 32 (jal_word rd d)) = Some (Jal (Z_to_bv 5 rd) (Z_to_bv 21 d), 4).
Proof.
  intros rd d Hrd He. pose proof (jal_word_range rd d Hrd) as HW.
  set (w := Z_to_bv 32 (jal_word rd d)).
  assert (F0 : bits 0 2 w = Z_to_bv 2 3) by (apply bits_val; [exact HW | apply jf_op2; exact Hrd]).
  assert (F1 : bits 0 7 w = Z_to_bv 7 0x6f) by (apply bits_val; [exact HW | apply jf_op; exact Hrd]).
  assert (F2 : bits 7 5 w = Z_to_bv 5 rd) by (apply bits_val; [exact HW | apply jf_rd; exact Hrd]).
  unfold decode_any. rewrite F0. change (bv_unsigned (Z_to_bv 2 3)) with 3.
  destruct (decide (3 = 3)) as [_|C]; [|congruence].
  unfold decode. rewrite F1. change (bv_unsigned (Z_to_bv 7 0x6f)) with 0x6f. cbv beta zeta iota.
  unfold f_rd. rewrite F2. do 3 f_equal.
  unfold imm_j. apply bv_eq. rewrite !concat_u by reflexivity.
  unfold w. rewrite !bits_lit by exact HW. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  pose proof (jf_31 rd d Hrd) as E31. pose proof (jf_12 rd d Hrd) as E12.
  pose proof (jf_20 rd d Hrd) as E20. pose proof (jf_21 rd d Hrd) as E21.
  rewrite E31, E12, E20, E21. change (bv_unsigned (0 : bv 1)) with 0. cbn [Z.of_N].
  apply (jf_join rd d); assumption.
Qed.

Lemma jal_not_ecall : forall rd d, 0 <= rd < 32 -> is_ecall (Z_to_bv 32 (jal_word rd d)) = false.
Proof.
  intros rd d Hrd. pose proof (jal_word_range rd d Hrd) as HW. pose proof (jf_op rd d Hrd) as E. cbn [Z.of_N] in E.
  unfold is_ecall, bv_eqb. rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; cbn; lia).
  apply Z.eqb_neq. intros C. rewrite C in E. cbv in E. discriminate.
Qed.

Lemma sext_lit : forall k d, (0 < k)%N -> - 2^(Z.of_N k - 1) <= d < 2^(Z.of_N k - 1) ->
  bv_signed (Z_to_bv k d) = d.
Proof.
  intros k d Hk Hd. rewrite Z_to_bv_signed. apply bv_swrap_small.
  unfold bv_half_modulus, bv_modulus.
  replace (2 ^ Z.of_N k / 2) with (2 ^ (Z.of_N k - 1)); [lia|].
  rewrite Z.pow_sub_r by lia. rewrite Z.pow_1_r. reflexivity.
Qed.

Lemma add_lits : forall x y, (Z_to_bv 64 x + Z_to_bv 64 y)%bv = Z_to_bv 64 (x + y).
Proof. intros x y. apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned. apply bv_wrap_add_idemp. Qed.

Lemma jal_target : forall pc d, -2^20 <= d < 2^20 ->
  (Z_to_bv 64 pc + sext 64 (Z_to_bv 21 d))%bv = Z_to_bv 64 (pc + d).
Proof.
  intros pc d Hd. unfold sext.
  assert (E : bv_sign_extend 64 (Z_to_bv 21 d) = Z_to_bv 64 d).
  { apply bv_eq. rewrite bv_sign_extend_unsigned, Z_to_bv_unsigned, sext_lit by (cbn; lia). reflexivity. }
  rewrite E. apply add_lits.
Qed.

(** * auipc pair: a 32-bit offset split into a high 20-bit part (in [auipc]) and a low 12-bit part (in the next
      instruction's I field, here [addi]), the two summing to the offset *)

Definition hi20 (d : Z) : Z := (d + 2^11) / 2^12.
Definition lo12 (d : Z) : Z := d - hi20 d * 2^12.

Lemma hi_lo : forall d, hi20 d * 2^12 + lo12 d = d.
Proof. intros d. unfold lo12. lia. Qed.

Lemma lo12_range : forall d, -2^11 <= lo12 d < 2^11.
Proof. intros d. unfold lo12, hi20. Z.div_mod_to_equations. lia. Qed.

(** The offsets one pair can hold. *)
Definition pair_fits (d : Z) : bool := (-2^31 <=? d) && (d <? 2^31 - 2^11).

Lemma hi20_range : forall d, pair_fits d = true -> -2^19 <= hi20 d < 2^19.
Proof.
  intros d H. unfold pair_fits in H. apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  unfold hi20. Z.div_mod_to_equations. lia.
Qed.

(** [auipc rd, hi20 d]; [auipc_word rd 0] is the masked word. *)
Definition auipc_word (rd d : Z) : Z := 0x17 + rd * 2^7 + (hi20 d mod 2^20) * 2^12.
(** [addi rd, rs, 0]: a masked I-type word. *)
Definition addi_word (rd rs : Z) : Z := 0x13 + rd * 2^7 + rs * 2^15.
(** A masked I-type word [wm] with its I field filled with [lo12 d]. *)
Definition ilo_word (wm d : Z) : Z := wm + (lo12 d mod 2^12) * 2^20.

Section UFields.
  Variables (rd d : Z).
  Hypothesis Hrd : 0 <= rd < 32.
  Let f := hi20 d mod 2^20.
  Lemma uf_range : 0 <= f < 2^20. Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd; @d; @Hrd; @f; @L]). subst f. apply
    Z.mod_pos_bound. lia. Qed.
  Lemma auipc_word_range : 0 <= auipc_word rd d < 2^32.
  Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd; @d; @Hrd; @f; @L]). unfold auipc_word. pose proof uf_range. fold f.
    lia. Qed.
  Ltac ufld := unfold auipc_word; fold f; pose proof uf_range; Z.div_mod_to_equations; lia.
  Lemma uf_op2 : auipc_word rd d / 2^(Z.of_N 0) mod 2^(Z.of_N 2) = 3. Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd;
    @d; @Hrd; @f; @L]). cbn [Z.of_N]. ufld. Qed.
  Lemma uf_op : auipc_word rd d / 2^(Z.of_N 0) mod 2^(Z.of_N 7) = 0x17. Proof using rd d Hrd. ltac2:(PinC.pin_clear
    [@rd; @d; @Hrd; @f; @L]). cbn [Z.of_N]. ufld. Qed.
  Lemma uf_rd : auipc_word rd d / 2^(Z.of_N 7) mod 2^(Z.of_N 5) = rd. Proof using rd d Hrd. ltac2:(PinC.pin_clear [@rd;
    @d; @Hrd; @f; @L]). cbn [Z.of_N]. ufld. Qed.
  Lemma uf_imm : auipc_word rd d / 2^(Z.of_N 12) mod 2^(Z.of_N 20) = f. Proof using rd d Hrd. ltac2:(PinC.pin_clear
    [@rd; @d; @Hrd; @f; @L]). cbn [Z.of_N]. ufld. Qed.
End UFields.

Lemma auipc_decode : forall rd d, 0 <= rd < 32 ->
  decode_any (Z_to_bv 32 (auipc_word rd d)) = Some (Auipc (Z_to_bv 5 rd) (Z_to_bv 20 (hi20 d)), 4).
Proof.
  intros rd d Hrd. pose proof (auipc_word_range rd d Hrd) as HW.
  set (w := Z_to_bv 32 (auipc_word rd d)).
  assert (F0 : bits 0 2 w = Z_to_bv 2 3) by (apply bits_val; [exact HW | apply uf_op2; exact Hrd]).
  assert (F1 : bits 0 7 w = Z_to_bv 7 0x17) by (apply bits_val; [exact HW | apply uf_op; exact Hrd]).
  assert (F2 : bits 7 5 w = Z_to_bv 5 rd) by (apply bits_val; [exact HW | apply uf_rd; exact Hrd]).
  assert (F3 : bits 12 20 w = Z_to_bv 20 (hi20 d)).
  { transitivity (Z_to_bv 20 (hi20 d mod 2^20)); [apply bits_val; [exact HW | apply uf_imm; exact Hrd] |].
    apply Z_to_bv_mod. rewrite Z.mod_mod by (apply Z.pow_nonzero; lia). reflexivity. }
  unfold decode_any. rewrite F0. change (bv_unsigned (Z_to_bv 2 3)) with 3.
  destruct (decide (3 = 3)) as [_|C]; [|congruence].
  unfold decode. rewrite F1. change (bv_unsigned (Z_to_bv 7 0x17)) with 0x17. cbv beta zeta iota.
  unfold f_rd, imm_u. rewrite F2, F3. reflexivity.
Qed.

Lemma auipc_not_ecall : forall rd d, 0 <= rd < 32 -> is_ecall (Z_to_bv 32 (auipc_word rd d)) = false.
Proof.
  intros rd d Hrd. pose proof (auipc_word_range rd d Hrd) as HW. pose proof (uf_op rd d Hrd) as E. cbn [Z.of_N] in E.
  unfold is_ecall, bv_eqb. rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; cbn; lia).
  apply Z.eqb_neq. intros C. rewrite C in E. cbv in E. discriminate.
Qed.

Lemma auipc_target : forall pc h, -2^19 <= h < 2^19 ->
  (Z_to_bv 64 pc + sext 64 (bv_concat 32 (Z_to_bv 20 h) (Z_to_bv 12 0)))%bv = Z_to_bv 64 (pc + h * 2^12).
Proof.
  intros pc h Hh. unfold sext.
  assert (E : bv_sign_extend 64 (bv_concat 32 (Z_to_bv 20 h) (Z_to_bv 12 0)) = Z_to_bv 64 (h * 2^12)).
  { apply bv_eq. rewrite bv_sign_extend_unsigned, Z_to_bv_unsigned. f_equal.
    unfold bv_signed, bv_swrap. rewrite concat_u by reflexivity. rewrite !Z_to_bv_unsigned.
    unfold bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
    change (2 ^ 32 / 2) with (2^31). Z.div_mod_to_equations. lia. }
  rewrite E. apply add_lits.
Qed.

Section IFields.
  Variables (rd rs d : Z).
  Hypothesis Hrd : 0 <= rd < 32.
  Hypothesis Hrs : 0 <= rs < 32.
  Let L := lo12 d mod 2^12.
  Lemma if_range : 0 <= L < 2^12. Proof using rd rs d Hrd Hrs. ltac2:(PinC.pin_clear [@rd; @rs; @d; @Hrd; @Hrs; @L;
    @f]). subst L. apply Z.mod_pos_bound. lia. Qed.
  Lemma addi_lo_range : 0 <= ilo_word (addi_word rd rs) d < 2^32.
  Proof using rd rs d Hrd Hrs. ltac2:(PinC.pin_clear [@rd; @rs; @d; @Hrd; @Hrs; @L; @f]). unfold ilo_word, addi_word.
    pose proof if_range. fold L. lia. Qed.
  Ltac ifld := unfold ilo_word, addi_word; fold L; pose proof if_range; Z.div_mod_to_equations; lia.
  Lemma if_op2 : ilo_word (addi_word rd rs) d / 2^(Z.of_N 0) mod 2^(Z.of_N 2) = 3. Proof using rd rs d Hrd Hrs.
    ltac2:(PinC.pin_clear [@rd; @rs; @d; @Hrd; @Hrs; @f; @L]). cbn [Z.of_N]. ifld. Qed.
  Lemma if_op : ilo_word (addi_word rd rs) d / 2^(Z.of_N 0) mod 2^(Z.of_N 7) = 0x13. Proof using rd rs d Hrd Hrs.
    ltac2:(PinC.pin_clear [@rd; @rs; @d; @Hrd; @Hrs; @f; @L]). cbn [Z.of_N]. ifld. Qed.
  Lemma if_rd : ilo_word (addi_word rd rs) d / 2^(Z.of_N 7) mod 2^(Z.of_N 5) = rd. Proof using rd rs d Hrd Hrs.
    ltac2:(PinC.pin_clear [@rd; @rs; @d; @Hrd; @Hrs; @f; @L]). cbn [Z.of_N]. ifld. Qed.
  Lemma if_f3 : ilo_word (addi_word rd rs) d / 2^(Z.of_N 12) mod 2^(Z.of_N 3) = 0. Proof using rd rs d Hrd Hrs.
    ltac2:(PinC.pin_clear [@rd; @rs; @d; @Hrd; @Hrs; @f; @L]). cbn [Z.of_N]. ifld. Qed.
  Lemma if_rs : ilo_word (addi_word rd rs) d / 2^(Z.of_N 15) mod 2^(Z.of_N 5) = rs. Proof using rd rs d Hrd Hrs.
    ltac2:(PinC.pin_clear [@rd; @rs; @d; @Hrd; @Hrs; @f; @L]). cbn [Z.of_N]. ifld. Qed.
  Lemma if_imm : ilo_word (addi_word rd rs) d / 2^(Z.of_N 20) mod 2^(Z.of_N 12) = L. Proof using rd rs d Hrd Hrs.
    ltac2:(PinC.pin_clear [@rd; @rs; @d; @Hrd; @Hrs; @f; @L]). cbn [Z.of_N]. ifld. Qed.
End IFields.

Lemma addi_lo_decode : forall rd rs d, 0 <= rd < 32 -> 0 <= rs < 32 ->
  decode_any (Z_to_bv 32 (ilo_word (addi_word rd rs) d))
  = Some (OpImm ALU_ADD (Z_to_bv 5 rd) (Z_to_bv 5 rs) (Z_to_bv 12 (lo12 d)), 4).
Proof.
  intros rd rs d Hrd Hrs. pose proof (addi_lo_range rd rs d Hrd Hrs) as HW.
  set (w := Z_to_bv 32 (ilo_word (addi_word rd rs) d)).
  assert (F0 : bits 0 2 w = Z_to_bv 2 3) by (apply bits_val; [exact HW | apply if_op2; assumption]).
  assert (F1 : bits 0 7 w = Z_to_bv 7 0x13) by (apply bits_val; [exact HW | apply if_op; assumption]).
  assert (F2 : bits 7 5 w = Z_to_bv 5 rd) by (apply bits_val; [exact HW | apply if_rd; assumption]).
  assert (F3 : bits 12 3 w = Z_to_bv 3 0) by (apply bits_val; [exact HW | apply if_f3; assumption]).
  assert (F4 : bits 15 5 w = Z_to_bv 5 rs) by (apply bits_val; [exact HW | apply if_rs; assumption]).
  assert (F5 : bits 20 12 w = Z_to_bv 12 (lo12 d)).
  { transitivity (Z_to_bv 12 (lo12 d mod 2^12)); [apply bits_val; [exact HW | apply if_imm; assumption] |].
    apply Z_to_bv_mod. rewrite Z.mod_mod by (apply Z.pow_nonzero; lia). reflexivity. }
  unfold decode_any. rewrite F0. change (bv_unsigned (Z_to_bv 2 3)) with 3.
  destruct (decide (3 = 3)) as [_|C]; [|congruence].
  unfold decode. rewrite F1. change (bv_unsigned (Z_to_bv 7 0x13)) with 0x13. cbv beta zeta iota.
  rewrite F3. change (bv_unsigned (Z_to_bv 3 0)) with 0. cbv beta zeta iota.
  unfold f_rd, f_rs1, imm_i. rewrite F2, F4, F5. reflexivity.
Qed.

Lemma addi_lo_not_ecall : forall rd rs d, 0 <= rd < 32 -> 0 <= rs < 32 ->
  is_ecall (Z_to_bv 32 (ilo_word (addi_word rd rs) d)) = false.
Proof.
  intros rd rs d Hrd Hrs. pose proof (addi_lo_range rd rs d Hrd Hrs) as HW. pose proof (if_op rd rs d Hrd Hrs) as E.
  cbn [Z.of_N] in E.
  unfold is_ecall, bv_eqb. rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; cbn; lia).
  apply Z.eqb_neq. intros C. rewrite C in E. cbv in E. discriminate.
Qed.

Lemma addi_lo_value : forall x lo, -2^11 <= lo < 2^11 ->
  (Z_to_bv 64 x + sext 64 (Z_to_bv 12 lo))%bv = Z_to_bv 64 (x + lo).
Proof.
  intros x lo Hlo. unfold sext.
  assert (E : bv_sign_extend 64 (Z_to_bv 12 lo) = Z_to_bv 64 lo).
  { apply bv_eq. rewrite bv_sign_extend_unsigned, Z_to_bv_unsigned, sext_lit by (cbn; lia). reflexivity. }
  rewrite E. apply add_lits.
Qed.

(** The pair lands on its target: [pc + hi20 (t - pc) * 2^12 + lo12 (t - pc) = t]. *)
Lemma pair_target : forall pc t, pc + hi20 (t - pc) * 2^12 + lo12 (t - pc) = t.
Proof. intros pc t. pose proof (hi_lo (t - pc)). lia. Qed.
End OffsetPair.

Module CodeAt.
(* module CodeAt (shared walk): the one code hypothesis of a shared walk, and its boolean check.
   [code_at segs a bs]: every 4-byte instruction fetch window at an even offset of [bs] reads [bs]'s bytes from an
   immutable executable segment of [segs], at base address [a].  A link proves it for one image by computing
   [code_atb], a boolean comparison of bytes (no machine state is involved). *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import OffsetPair.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition b0 : byte := Z_to_bv 8 0.

Definition word4 (bs : list byte) (k : nat) : bv 32 :=
  le4 (nth (k + 3) bs b0) (nth (k + 2) bs b0) (nth (k + 1) bs b0) (nth k bs b0).

Definition code_at (segs : list Segment) (a : Z) (bs : list byte) : Prop :=
  0 <= a /\ a + Z.of_nat (length bs) < 2^64 /\ a mod 2 = 0 /\
  forall k : nat, Z.even (Z.of_nat k) = true -> (k + 4 <= length bs)%nat ->
    code_read segs (Z_to_bv 64 (a + Z.of_nat k)) 4 = Some (firstn 4 (skipn k bs)).

Fixpoint bytes_eqb (l1 l2 : list byte) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: r1, y :: r2 => Z.eqb (bv_unsigned x) (bv_unsigned y) && bytes_eqb r1 r2
  | _, _ => false
  end.

Lemma bytes_eqb_eq : forall l1 l2, bytes_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|x r1 IH]; intros [|y r2] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [H1 H2]. apply Z.eqb_eq in H1. apply bv_eq in H1. subst. f_equal. apply IH, H2.
Qed.

Definition opt_bytes_eqb (o : option (list byte)) (l : list byte) : bool :=
  match o with Some l' => bytes_eqb l' l | None => false end.

Definition code_atb (segs : list Segment) (a : Z) (bs : list byte) : bool :=
  (0 <=? a) && (a + Z.of_nat (length bs) <? 2^64) && (a mod 2 =? 0) &&
  forallb (fun k => opt_bytes_eqb (code_read segs (Z_to_bv 64 (a + Z.of_nat k)) 4) (firstn 4 (skipn k bs)))
          (List.filter (fun k => Z.even (Z.of_nat k)) (seq 0 (length bs - 3))).

Lemma code_atb_sound : forall segs a bs, code_atb segs a bs = true -> code_at segs a bs.
Proof.
  intros segs a bs H. unfold code_atb in H.
  apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.eqb_eq in H3.
  split; [lia|]. split; [lia|]. split; [lia|].
  intros k Hk Hl. rewrite forallb_forall in H4.
  specialize (H4 k ltac:(apply filter_In; split; [apply in_seq; lia | exact Hk])).
  unfold opt_bytes_eqb in H4. destruct (code_read segs _ 4) as [l'|]; [|discriminate].
  f_equal. apply bytes_eqb_eq, H4.
Qed.

Lemma firstn4_skipn : forall (l : list byte) k, (k + 4 <= length l)%nat ->
  firstn 4 (skipn k l) = [nth k l b0; nth (k + 1) l b0; nth (k + 2) l b0; nth (k + 3) l b0].
Proof.
  induction l as [|x l IH]; intros k Hk; cbn [length] in Hk; [lia|].
  destruct k as [|k].
  - destruct l as [|x1 [|x2 [|x3 l]]]; cbn [length] in Hk; try lia. reflexivity.
  - cbn [skipn]. rewrite IH by lia. reflexivity.
Qed.

Lemma code_fetch : forall segs a bs k, code_at segs a bs ->
  0 <= k -> Z.even k = true -> k + 4 <= Z.of_nat (length bs) ->
  fetch_word segs (Z_to_bv 64 (a + k)) = Some (word4 bs (Z.to_nat k)).
Proof.
  intros segs a bs k (A0 & A1 & A2 & H) K0 KE KL.
  assert (E2 : (a + k) mod 2 = 0).
  { apply Z.even_spec in KE. destruct KE as [j Hj]. subst k.
    rewrite <- Z.add_mod_idemp_l by lia. rewrite A2, Z.add_0_l, Z.mul_comm. apply Z.mod_mul. lia. }
  assert (NE : Z.even (Z.of_nat (Z.to_nat k)) = true) by (rewrite Z2Nat.id by lia; exact KE).
  unfold fetch_word.
  rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; cbn; lia).
  rewrite E2. cbn [Z.eqb negb].
  replace (a + k) with (a + Z.of_nat (Z.to_nat k)) by lia.
  rewrite (H (Z.to_nat k) NE ltac:(lia)).
  rewrite firstn4_skipn by lia. reflexivity.
Qed.

(** * Code from masked words and symbol fields *)

(** One 4-byte instruction of a function: a word with no field ([IW]); a [jal rd, t] whose J field holds the
    offset to the symbol address [t] ([IJ]; masked word [jal_word rd 0]); the [auipc rd] of a pair that reaches [t]
    ([IA]; its U field holds the high part of the offset); or the pair's second instruction, the masked I-type word
    [wm] whose I field holds the low part of the offset from the [auipc] [back] bytes before it ([IL]). *)
Inductive item := IW (w : Z) | IJ (rd : Z) (t : Z) | IA (rd : Z) (t : Z) | IL (wm : Z) (t : Z) (back : Z).

Definition item_word (a k : Z) (x : item) : Z :=
  match x with
  | IW w => w
  | IJ rd t => jal_word rd (t - (a + k))
  | IA rd t => auipc_word rd (t - (a + k))
  | IL wm t back => ilo_word wm (t - (a + k - back))
  end.

(** The field of a filled [jal] holds its offset exactly: even and within 2^20. *)
Definition jal_fits (d : Z) : bool := (-2^20 <=? d) && (d <? 2^20) && Z.even d.

Definition item_okb (a k : Z) (x : item) : bool :=
  match x with
  | IW w => (0 <=? w) && (w <? 2^32)
  | IJ rd t => (0 <=? rd) && (rd <? 32) && jal_fits (t - (a + k))
  | IA rd t => (0 <=? rd) && (rd <? 32) && pair_fits (t - (a + k))
  | IL wm t back => (0 <=? wm) && (wm <? 2^20) && pair_fits (t - (a + k - back))
  end.

Fixpoint items_okb (a k : Z) (l : list item) : bool :=
  match l with [] => true | x :: r => item_okb a k x && items_okb a (k + 4) r end.

Definition word_bytes (w : Z) : list byte :=
  [Z_to_bv 8 w; Z_to_bv 8 (w / 2^8); Z_to_bv 8 (w / 2^16); Z_to_bv 8 (w / 2^24)].

Fixpoint fill_from (a k : Z) (l : list item) : list byte :=
  match l with
  | [] => []
  | x :: r => word_bytes (item_word a k x) ++ fill_from a (k + 4) r
  end.

(** The bytes of a function at base [a]: its masked words with each field filled from its symbol. *)
Definition fill (a : Z) (l : list item) : list byte := fill_from a 0 l.

Lemma le4_word_bytes : forall w, 0 <= w < 2^32 ->
  le4 (Z_to_bv 8 (w / 2^24)) (Z_to_bv 8 (w / 2^16)) (Z_to_bv 8 (w / 2^8)) (Z_to_bv 8 w) = Z_to_bv 32 w.
Proof.
  intros w Hw. apply bv_eq. unfold le4, le2. rewrite !concat_u by reflexivity. rewrite !Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N]. Z.div_mod_to_equations. lia.
Qed.

Lemma item_word_range : forall a k x, item_okb a k x = true -> 0 <= item_word a k x < 2^32.
Proof.
  intros a k [w|rd t|rd t|wm t back] H; cbn [item_okb item_word] in H |- *.
  - apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
  - apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H1 H2].
    apply jal_word_range. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
  - apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H1 H2].
    apply auipc_word_range. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
  - apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H1 H2].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2. unfold ilo_word.
    pose proof (Z.mod_pos_bound (lo12 (t - (a + k - back))) (2^12) ltac:(lia)). lia.
Qed.

Lemma items_okb_nth : forall a l k i, items_okb a k l = true -> (i < length l)%nat ->
  item_okb a (k + 4 * Z.of_nat i) (nth i l (IW 0)) = true.
Proof.
  intros a l. induction l as [|x r IH]; intros k i Hok Hi; cbn [length] in Hi; [lia|].
  cbn [items_okb] in Hok. apply andb_true_iff in Hok as [Hx Hr].
  destruct i as [|i]; cbn [nth].
  - rewrite Z.add_0_r. exact Hx.
  - replace (k + 4 * Z.of_nat (S i)) with (k + 4 + 4 * Z.of_nat i) by lia. apply IH; [exact Hr | lia].
Qed.

Lemma fill_from_length : forall a k l, length (fill_from a k l) = (4 * length l)%nat.
Proof.
  intros a k l. revert k. induction l as [|x r IH]; intros k; [reflexivity|].
  cbn [fill_from]. rewrite length_app, IH. cbn [length word_bytes]. lia.
Qed.

Lemma word4_fill_from : forall a l k i, items_okb a k l = true -> (i < length l)%nat ->
  word4 (fill_from a k l) (4 * i) = Z_to_bv 32 (item_word a (k + 4 * Z.of_nat i) (nth i l (IW 0))).
Proof.
  intros a l. induction l as [|x r IH]; intros k i Hok Hi; cbn [length] in Hi; [lia|].
  cbn [items_okb] in Hok. apply andb_true_iff in Hok as [Hx Hr].
  destruct i as [|i].
  - cbn [fill_from nth]. unfold word4, word_bytes. cbn [nth app Nat.add].
    rewrite Z.add_0_r. apply le4_word_bytes. eapply item_word_range. exact Hx.
  - cbn [fill_from nth].
    replace (4 * S i)%nat with (4 + 4 * i)%nat by lia.
    unfold word4 at 1. unfold word_bytes. cbn [app].
    replace (4 + 4 * i + 3)%nat with (S (S (S (S (4 * i + 3)))))%nat by lia.
    replace (4 + 4 * i + 2)%nat with (S (S (S (S (4 * i + 2)))))%nat by lia.
    replace (4 + 4 * i + 1)%nat with (S (S (S (S (4 * i + 1)))))%nat by lia.
    replace (4 + 4 * i)%nat with (S (S (S (S (4 * i)))))%nat by lia.
    cbn [nth]. fold (word4 (fill_from a (k + 4) r) (4 * i)).
    rewrite IH by (assumption || lia). f_equal. f_equal. lia.
Qed.

(** The one code hypothesis of a walk: the image's bytes at [a] are the function's masked code with its fields filled
    from the symbol values in [l], and each filled field holds its offset exactly. *)
Definition code_ok (segs : list Segment) (a : Z) (l : list item) : Prop :=
  code_at segs a (fill a l) /\ items_okb a 0 l = true.

(** What a link computes. *)
Definition code_okb (segs : list Segment) (a : Z) (l : list item) : bool :=
  code_atb segs a (fill a l) && items_okb a 0 l.

Lemma code_okb_sound : forall segs a l, code_okb segs a l = true -> code_ok segs a l.
Proof.
  intros segs a l H. apply andb_true_iff in H as [H1 H2]. split; [apply code_atb_sound, H1 | exact H2].
Qed.

(** The fetch at offset [k] of a function whose code hypothesis holds: the word of its item [k / 4]. *)
Lemma fetch_item : forall segs a l k, code_at segs a (fill a l) -> items_okb a 0 l = true ->
  ((0 <=? k) && (k mod 4 =? 0) && (k / 4 <? Z.of_nat (length l)))%bool = true ->
  fetch_word segs (Z_to_bv 64 (a + k)) = Some (Z_to_bv 32 (item_word a k (nth (Z.to_nat (k / 4)) l (IW 0)))).
Proof.
  intros segs a l k C Hok Hk.
  apply andb_true_iff in Hk as [Hk H3]. apply andb_true_iff in Hk as [H1 H2].
  apply Z.leb_le in H1. apply Z.eqb_eq in H2. apply Z.ltb_lt in H3.
  assert (Ek : k = 4 * (k / 4)) by (Z.div_mod_to_equations; lia).
  rewrite (code_fetch segs a (fill a l) k C H1).
  - f_equal. unfold fill.
    replace (Z.to_nat k) with (4 * Z.to_nat (k / 4))%nat by lia.
    rewrite word4_fill_from by (assumption || lia). f_equal. f_equal. lia.
  - rewrite Ek. apply Z.even_spec. exists (2 * (k / 4)). lia.
  - unfold fill. rewrite fill_from_length. lia.
Qed.

Lemma item_ok_at : forall a l k, items_okb a 0 l = true ->
  ((0 <=? k) && (k mod 4 =? 0) && (k / 4 <? Z.of_nat (length l)))%bool = true ->
  item_okb a k (nth (Z.to_nat (k / 4)) l (IW 0)) = true.
Proof.
  intros a l k Hok Hk.
  apply andb_true_iff in Hk as [Hk H3]. apply andb_true_iff in Hk as [H1 H2].
  apply Z.leb_le in H1. apply Z.eqb_eq in H2. apply Z.ltb_lt in H3.
  replace k with (0 + 4 * Z.of_nat (Z.to_nat (k / 4))) at 1 by (Z.div_mod_to_equations; lia).
  apply items_okb_nth; [exact Hok | lia].
Qed.
End CodeAt.

Module OffsetLo.
(* module OffsetLo (shared walk): the low part of an auipc pair, for the I-type instructions that the shared functions
   use as low parts (loads, addi, jalr; the few stores, S-type, are not covered). A low part is [ilo_word wm d] (module
   OffsetPair):
   the instruction [wm] with its immediate field zero, and the field filled with [lo12 d]. Proved once, for any [wm]:
   - ilo_bits: every field below bit 20 (opcode, rd, funct3, rs1) is [wm]'s;
   - ilo_imm: the immediate field is [lo12 d]; then the decode of a load ([load_word]) and of a jalr ([jalr_word]) whose
   immediate is [lo12 d], and [lo_value]: the base register an auipc set plus the low part is the pair's target. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OffsetPair.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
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
End OffsetLo.

Module SymZb.
(* module SymZb (shared walk): one hypothesis for the facts a caller's shared walk holds only for a callee.
   A caller's shared walk applies each callee's shared lemma to the callee's facts: the code facts of
   the callee's own callees, the range facts of variables only the callee has, its order facts.  As separate
   section hypotheses they would be in the context of every proof of the walk, and every lia and zify would
   scan them (IrdPShared, the walk of read's interceptor: 22 such facts).  [zbundle P] holds their conjunction
   under a name that lia does not open; the callee's lemma takes them by projections, and a link proves the bundle
   with [zb_solve]. *)
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia.
Import CodeAt.

Definition zbundle (P : Prop) : Prop := P.
Arguments zbundle : simpl never.

(** In a link (closed values): a code fact by its boolean check, an image fact by computation, else lia. *)
Ltac zb_one :=
  lazymatch goal with
  | |- code_at ?sg ?x (fill ?x ?l) => exact (proj1 (code_okb_sound sg x l ltac:(vm_compute; reflexivity)))
  | |- _ = true => vm_compute; reflexivity
  | |- _ => Stdlib.micromega.Lia.lia
  end.

Ltac zb_solve := unfold zbundle; repeat match goal with |- _ /\ _ => split end; zb_one.
End SymZb.
