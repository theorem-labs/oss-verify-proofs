(* OffsetPair.v (shared walk): how a RISC-V instruction holds an offset to another symbol, proved
   once for every offset.  A masked instruction has its offset field zero; a filled one has the field set from
   [target - pc].  For [jal], the 20-bit J field holds the whole offset; for an [auipc] pair, [auipc] holds the high
   20 bits and the next instruction ([jalr], [addi] or a load) the low 12 bits, which sum to the offset.  The lemmas
   say what the filled words decode to and where the offsets lead.  No machine state, no image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Open Scope Z_scope.

(** * Bit-field arithmetic *)

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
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
