(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]





 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac pg := match goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC" pc end.

(** branch taken / not taken; the refuted side by lia over the zified condition *)
Ltac br_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ zify_cond K | exfalso; zify_cond K; lia ]
  end.
Ltac br_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ exfalso; zify_cond K; lia | zify_cond K ]
  end.
(** same, when the refutation needs a user tactic [tac] *)
Ltac br_t_by K tac :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ zify_cond K | exfalso; zify_cond K; tac ]
  end.
Ltac br_f_by K tac :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ exfalso; zify_cond K; tac | zify_cond K ]
  end.

Lemma land7_mod8 : forall a, 0 <= a -> a mod 8 = 0 -> Z.land a 7 = 0.
Proof. intros a Ha Hm. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact Hm. Qed.

Lemma land15_mod16 : forall a, 0 <= a -> a mod 16 = 0 -> Z.land a 15 = 0.
Proof. intros a Ha Hm. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2^4) with 16. exact Hm. Qed.

(** the pointer-overflow guard clang emits for [p + i] with [p != 0]: [(p != 0) ^ (p + i == 0)] is 1 *)
Lemma ptr_guard_xor : forall p s, 0 < p -> 1 <= s -> Z.lxor (Z.b2z (0 <? p)) (Z.b2z (s <? 1)) = 1.
Proof.
  intros p s Hp Hs. replace (0 <? p) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (s <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

(** [nth_error] of a byte list at an in-range Z index, and its value as the walks see it *)
Definition zbyte_at (bs : list byte) (i : Z) : Z :=
  match nth_error bs (Z.to_nat i) with Some b => bv_unsigned b | None => 0 end.

Lemma zbyte_at_range : forall bs i, 0 <= zbyte_at bs i < 256.
Proof.
  intros bs i. unfold zbyte_at. destruct (nth_error bs (Z.to_nat i)) as [b|]; [| lia].
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma nth_error_in : forall (bs : list byte) i, 0 <= i -> i < Z.of_nat (length bs) ->
  exists b, nth_error bs (Z.to_nat i) = Some b /\ zbyte_at bs i = bv_unsigned b.
Proof.
  intros bs i Hi Hl. unfold zbyte_at. destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:E.
  - exists b. split; reflexivity.
  - exfalso. apply nth_error_None in E. lia.
Qed.

(** [dsl_frame_hdr]'s / [dsl_u16]'s byte assembly: [slliw hi,8 ; or lo] *)
Lemma lor_bytes : forall lo hi, 0 <= lo < 256 -> 0 <= hi -> Z.lor (hi * 256) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi.
  assert (L : Z.land (hi * 256) lo = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_dec n 8).
    - replace (hi * 256) with (hi * 2^8) by reflexivity. rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - assert (T : Z.testbit lo n = false).
      { apply Z.testbit_false; [lia|]. rewrite Z.div_small; [reflexivity|]. split; [lia|].
        apply Z.lt_le_trans with 256; [lia|]. change 256 with (2^8). apply Z.pow_le_mono_r; lia. }
      rewrite T. apply Bool.andb_false_r. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. lia.
Qed.

Lemma u16_of_bytes : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (bv_swrap 32 (Z.shiftl hi 8) mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2^8) with 256.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  rewrite (Z.mod_small (hi * 256 + 2147483648)) by lia.
  replace (hi * 256 + 2147483648 - 2147483648) with (hi * 256) by lia.
  rewrite Z.mod_small by lia. apply lor_bytes; lia.
Qed.

(** rename the current memory of an [evt] goal *)
Ltac name_mem mname :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mname
  | |- _ _ _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into mname     (* implM segs c s Q ms *)
  end.

(** byte/halfword assembly by shifted ORs ([dsl_u32], [dsl_u16]) and the 32-bit zero extension [slli 32; srli 32] *)
Lemma lor_pow2 : forall k x y, 0 <= k -> 0 <= x < 2^k -> 0 <= y -> Z.lor (y * 2^k) x = x + y * 2^k.
Proof.
  intros k x y Hk Hx Hy.
  assert (L : Z.land (y * 2^k) x = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_dec n k).
    - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - assert (T : Z.testbit x n = false).
      { apply Z.testbit_false; [lia|]. rewrite Z.div_small; [reflexivity|]. split; [lia|].
        apply Z.lt_le_trans with (2^k); [lia|]. apply Z.pow_le_mono_r; lia. }
      rewrite T. apply Bool.andb_false_r. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. lia.
Qed.
Lemma shl_mod64_small : forall y k, 0 <= k -> 0 <= y -> y * 2^k < 2^64 -> Z.shiftl y k mod 18446744073709551616 = y * 2^k.
Proof. intros y k Hk Hy Hb. rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. change 18446744073709551616 with (2^64). nia. Qed.
Lemma zext32_small : forall v, 0 <= v < 2^32 -> Z.shiftr (Z.shiftl v 32 mod 18446744073709551616) 32 = v.
Proof.
  intros v Hv. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by (change 18446744073709551616 with (2^32 * 2^32); nia).
  rewrite Z.shiftr_div_pow2 by lia. apply Z.div_mul; lia.
Qed.

Lemma Forall_firstn' : forall {A} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n. induction n as [|n IH]; intros l H; [constructor|]. destruct l as [|x l]; cbn; [constructor|].
  inversion H; subst. constructor; [assumption|]. apply IH. assumption.
Qed.
Lemma Forall_skipn' : forall {A} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n. induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|x l]; cbn; [constructor|].
  inversion H; subst. apply IH. assumption.
Qed.

(** [xori r,x,-1] = bitwise complement of an unsigned 64-bit value (clang's [p + k] no-wrap guards) *)
Lemma lxor_ones64 : forall x, 0 <= x < 2^64 -> Z.lxor x 18446744073709551615 = 18446744073709551615 - x.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64).
  assert (T : forall i, 64 <= i -> Z.testbit x i = false).
  { intros i Hi. apply Z.testbit_false; [lia|]. rewrite Z.div_small; [reflexivity|]. split; [lia|].
    apply Z.lt_le_trans with (2^64); [lia|]. apply Z.pow_le_mono_r; lia. }
  assert (L : Z.land (Z.lxor x (Z.ones 64)) x = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.lxor_spec, Z.bits_0.
    destruct (Z_lt_dec i 64).
    - rewrite Z.ones_spec_low by lia. destruct (Z.testbit x i); reflexivity.
    - rewrite Z.ones_spec_high, T by lia. reflexivity. }
  pose proof (Z.add_nocarry_lxor _ _ L) as E.
  replace (Z.lxor (Z.lxor x (Z.ones 64)) x) with (Z.ones 64) in E.
  2:{ rewrite (Z.lxor_comm (Z.lxor x (Z.ones 64)) x), <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity. }
  lia.
Qed.

(** [lw] of a C4 cell holding a non-negative [int] (= Common/Stdio_pure.sx32_small, copied to keep this file's imports
    minimal: importing the stdio layer switches the step engine's normal forms) *)
Lemma sx32_small : forall e, -2^31 <= e < 2^31 -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e He. unfold sx32. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64)%Z with 18446744073709551616%Z. Z.div_mod_to_equations. nia.
Qed.

Lemma unsigned_lit8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. lia. Qed.

(** byte-range facts by enumeration (c0 is a byte) *)
Fixpoint zforallb (n : nat) (z : Z) (f : Z -> bool) : bool :=
  match n with O => true | S n' => f z && zforallb n' (z + 1) f end.
Lemma zforallb_spec : forall n z f, zforallb n z f = true -> forall x, z <= x < z + Z.of_nat n -> f x = true.
Proof.
  induction n as [|n IH]; intros z f H x Hx; [lia|]. cbn [zforallb] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec x z) as [->|NE]; [exact H1|]. apply (IH (z + 1) f H2). lia.
Qed.
Lemma byte_cases : forall (f : Z -> bool), zforallb 256 0 f = true -> forall c0, 0 <= c0 < 256 -> f c0 = true.
Proof. intros f H c0 Hc. apply (zforallb_spec 256 0 f H). lia. Qed.

(** [raw % 28] as clang computes it in target_run U (       -       : reciprocal multiply by 37, no division):
    q = ((raw << 56 >> 58) * 37) >> 8 (= raw / 28 for a byte), then raw + (int32)(4q - 32q), masked to a byte *)
Lemma op_mod28 : forall raw, 0 <= raw < 256 ->
  Z.land ((raw + bv_swrap 32
     ((Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl raw 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 2) mod 18446744073709551616 -
      (Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl raw 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 5) mod 18446744073709551616))
     mod 18446744073709551616) 255 = raw mod 28.
Proof.
  intros raw H.
  pose proof (byte_cases (fun r => Z.land ((r + bv_swrap 32
     ((Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl r 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 2) mod 18446744073709551616 -
      (Z.shiftl (Z.shiftr ((Z.shiftr (Z.shiftl r 56 mod 18446744073709551616) 58 * 37) mod 18446744073709551616) 8) 5) mod 18446744073709551616))
     mod 18446744073709551616) 255 =? r mod 28) ltac:(vm_compute; reflexivity) raw H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Lemma Z_to_bv_mod64' : forall e, Z_to_bv 64 (e mod 18446744073709551616) = Z_to_bv 64 e.
Proof. intros e. change 18446744073709551616 with (2^64). apply Z_to_bv_mod64. Qed.

(** [addiw] of a small non-negative value *)
Lemma swrap32_id : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

