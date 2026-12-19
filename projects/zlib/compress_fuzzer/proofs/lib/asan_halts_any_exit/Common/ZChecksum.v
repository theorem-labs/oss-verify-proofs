(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Common/ZChecksum.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(** * Common/ZChecksum — the functional model for zlib's two checksums.

    TRUST BOUNDARY: image-INDEPENDENT proof library.  Pure Gallina: no
    binary, no register, no memory.  This is the model the [crc32_z] and
    [adler32_z] walks state their
    postconditions against.

    ** The finding that shapes this file

    zlib 1.3.1 computes CRC-32 with a BRAIDED implementation (N = 5 lanes of
    W = 4 bytes, so 20 bytes per round) driven by two static tables,
    [crc_table] (256 words) and [crc_braid_table] (4 x 256 words).  Read
    naively that is a GF(2)[x]/p development: zlib BUILDS the braid table as
    [multmodp (i << 24) (x2nmodp ((N*W + 3 - k) << 3, 0))], i.e. polynomial
    multiplication modulo the CRC polynomial, and the obvious plan is to
    formalise the quotient ring, the [multmodp] ladder and the [x2nmodp]
    exponentiation, then prove the braid identity by algebra.  That plan is
    what makes crc32_z look research-grade.

    It is not necessary.  Everything collapses to ONE operator:

      [xt c]  — multiply by x in the reflected representation, i.e.
                [c >> 1] with the polynomial folded in when the low bit is
                set.  This is the innermost line of zlib's own table
                generator.

    With [xtn n = xt iterated n times], all four facts below hold, and each
    was CHECKED NUMERICALLY against the bytes in the reference image before
    a line of Rocq was written (the tables live at 0x580b8 and 0x58538):

      crc_table[n]          = xtn 8 n
      crc_step c b          = xtn 8 (c XOR b)                (b < 256)
      crc_braid_table[k][i] = xtn ((23-k)*8) (i << 24)        (N=5, W=4)
      xt (a XOR b)          = xt a XOR xt b                   (linearity)

    So there is no ring to build: the braid identity is linear algebra over
    [Z.lxor] plus exponent bookkeeping, and [braid_round c w] is exactly
    [xtn 160 (c XOR w)] — absorb the lane's four bytes, then advance past the
    other sixteen.  [braid_round4_xtn] below is that theorem, and it is what
    turns crc32_z from a research item into a mechanical walk.

    ** What is here

    - [xt]/[xtn] and their algebra (linearity, additivity, range, the
      shift laws that let a byte be pulled out of a word);
    - the byte-wise CRC model ([crc_step], [crc32_fold], [crc32_model]);
    - the braided model ([absorb4], [braid_tab], [braid_round]) and the two
      theorems relating it to the byte-wise one;
    - the Adler-32 model, in BOTH the mathematical form (reduce every byte)
      and the deferred form the machine actually runs (reduce once per NMAX
      block), plus the congruence between them;
    - the magic-division statement the compiled modulo reduction needs.

    Table CONTENTS are not checked here: they are image-specific, so a proof
    about one binary states them as facts about that binary's image, against
    this file's functions. *)

From Stdlib Require Import ZArith NArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.

Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZChecksum () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01I47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4prod00I46Stdlib;setoid_ring<Ring_polynom5PExpr00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list02C46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK46Stdlib;setoid_ring<Ring_polynom5PExpr07K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr09K46Stdlib;setoid_ring<Ring_polynom5PExpr03C56Stdlib6ZArith6BinInt1Z4to_NK47Corelib4Init5Logic4True01K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremI46Stdlib;setoid_ring<Ring_polynom3Mon00I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring<Ring_polynom:norm_substC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z?shiftl_mul_pow2I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic6eq_indK46Stdlib;setoid_ring<Ring_polynom5PExpr05C56Stdlib6ZArith6BinInt1Z4lxorC56Stdlib6ZArith6BinInt1Z@add_nocarry_lxorC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Common9ZChecksum@land_shiftl_disjC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K47Corelib4Init9Datatypes3nat02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr07K47Corelib7Numbers7BinNums1N02K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Common9ZChecksum6wordLEI47Corelib4Init9Datatypes3nat00C56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z9land_onesC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Common9ZChecksum5byteZC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z7div_divC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC56Stdlib6ZArith6BinInt1Z<eq_decidableI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z9mod_smallK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC46Stdlib9micromega;ZifyClasses;rew_iff_revC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula03C56Stdlib6ZArith6BinInt1Z7div_1_rC99OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit6Common9ZChecksum:wordLE_sum".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* =========================================================================
   1.  The operator
   ========================================================================= *)

(** The reflected CRC-32 polynomial, zlib's [0xedb88320]. *)
Definition POLY : Z := 3988292384.

(** Multiply by x, reflected.  Verbatim the body of zlib's table loop. *)
Definition xt (c : Z) : Z := Z.lxor (Z.shiftr c 1) (if Z.odd c then POLY else 0).

(** Iterated.  [xtn (S n) c = xtn n (xt c)] — the step is applied FIRST, so
    that induction on [n] peels the operator off the argument side, which is
    the direction every proof below wants. *)
Fixpoint xtn (n : nat) (c : Z) : Z :=
  match n with O => c | S k => xtn k (xt c) end.

Lemma xtn_O : forall c, xtn 0 c = c. Proof. reflexivity. Qed.
Lemma xtn_S : forall n c, xtn (S n) c = xtn n (xt c). Proof. reflexivity. Qed.

Lemma xtn_add : forall m n c, xtn (m + n) c = xtn n (xtn m c).
Proof.
  induction m as [|m IH]; intros n c; cbn; [reflexivity | apply IH].
Qed.

Lemma xtn_S_out : forall n c, xtn (S n) c = xt (xtn n c).
Proof.
  intros n c. replace (S n) with (n + 1)%nat by lia.
  rewrite xtn_add. reflexivity.
Qed.

(* -------------------------------------------------------------------------
   Linearity
   ------------------------------------------------------------------------- *)

Lemma odd_lxor : forall a b, Z.odd (Z.lxor a b) = xorb (Z.odd a) (Z.odd b).
Proof.
  intros a b. rewrite <- !Z.bit0_odd. rewrite Z.lxor_spec. reflexivity.
Qed.

Lemma shiftr_lxor : forall a b n,
  Z.shiftr (Z.lxor a b) n = Z.lxor (Z.shiftr a n) (Z.shiftr b n).
Proof.
  intros a b n. apply Z.bits_inj'. intros m Hm.
  rewrite Z.lxor_spec, !Z.shiftr_spec, Z.lxor_spec by lia. reflexivity.
Qed.

Lemma xt_xor : forall a b, xt (Z.lxor a b) = Z.lxor (xt a) (xt b).
Proof.
  intros a b. unfold xt. rewrite shiftr_lxor, odd_lxor.
  destruct (Z.odd a), (Z.odd b); cbn [xorb];
    apply Z.bits_inj'; intros m Hm;
    rewrite ?Z.lxor_spec, ?Z.bits_0; btauto.
Qed.

Lemma xtn_xor : forall n a b, xtn n (Z.lxor a b) = Z.lxor (xtn n a) (xtn n b).
Proof.
  induction n as [|n IH]; intros a b; cbn; [reflexivity|].
  rewrite xt_xor. apply IH.
Qed.

Lemma xt_0 : xt 0 = 0. Proof. reflexivity. Qed.

Lemma xtn_0 : forall n, xtn n 0 = 0.
Proof. induction n as [|n IH]; cbn; [reflexivity | rewrite xt_0; exact IH]. Qed.

(* -------------------------------------------------------------------------
   Range: 32 bits in, 32 bits out
   ------------------------------------------------------------------------- *)

(** A 32-bit bound survives [lxor].  Used for [xt]'s range and for the
    byte-wise fold's. *)
Lemma lxor_bound32 : forall a b,
  0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.lxor a b < 4294967296.
Proof.
  intros a b Ha Hb.
  assert (Hn : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  split; [exact Hn|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|Hz]; [rewrite E; lia|].
  replace 4294967296 with (2 ^ 32) by reflexivity.
  apply (proj2 (Z.log2_lt_pow2 (Z.lxor a b) 32 ltac:(lia))).
  eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|].
  apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [E|Ha0]; [rewrite E; cbn; lia|].
    apply (proj1 (Z.log2_lt_pow2 a 32 ltac:(lia))). cbn. lia.
  - destruct (Z.eq_dec b 0) as [E|Hb0]; [rewrite E; cbn; lia|].
    apply (proj1 (Z.log2_lt_pow2 b 32 ltac:(lia))). cbn. lia.
Qed.

Lemma xt_range : forall c, 0 <= c < 4294967296 -> 0 <= xt c < 4294967296.
Proof.
  intros c Hc. unfold xt.
  assert (H1 : 0 <= Z.shiftr c 1 < 4294967296).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|].
    apply Z.le_lt_trans with c; [apply Z.div_le_upper_bound; lia | lia]. }
  destruct (Z.odd c).
  - apply lxor_bound32; [exact H1 | unfold POLY; lia].
  - rewrite Z.lxor_0_r. exact H1.
Qed.

Lemma xtn_range : forall n c, 0 <= c < 4294967296 -> 0 <= xtn n c < 4294967296.
Proof.
  induction n as [|n IH]; intros c Hc; cbn; [exact Hc | apply IH, xt_range, Hc].
Qed.

(* -------------------------------------------------------------------------
   The shift law: [xt] on an even value is a plain shift, so [k] steps
   cancel a [<< k].  This is what lets a byte be pulled out of a word.
   ------------------------------------------------------------------------- *)

Lemma xt_even : forall v, 0 <= v -> Z.odd v = false -> xt v = Z.shiftr v 1.
Proof. intros v _ Hv. unfold xt. rewrite Hv. apply Z.lxor_0_r. Qed.

Lemma odd_shiftl_S : forall b k, 0 <= b -> Z.odd (Z.shiftl b (Z.of_nat (S k))) = false.
Proof.
  intros b k Hb. rewrite <- Z.bit0_odd, Z.shiftl_spec_low by lia. reflexivity.
Qed.

Lemma shiftr_shiftl_S : forall b k, 0 <= b ->
  Z.shiftr (Z.shiftl b (Z.of_nat (S k))) 1 = Z.shiftl b (Z.of_nat k).
Proof.
  intros b k Hb. rewrite Z.shiftr_shiftl_l by lia.
  f_equal. lia.
Qed.

(** [k] applications of [xt] cancel a shift of [k + m], leaving [<< m]. *)
Lemma xtn_shiftl : forall k m b, 0 <= b ->
  xtn k (Z.shiftl b (Z.of_nat (k + m))) = Z.shiftl b (Z.of_nat m).
Proof.
  induction k as [|k IH]; intros m b Hb; cbn [xtn].
  - f_equal.
  - replace (S k + m)%nat with (S (k + m)) by lia.
    rewrite xt_even by
      (first [ apply Z.shiftl_nonneg; exact Hb | apply odd_shiftl_S; exact Hb ]).
    rewrite shiftr_shiftl_S by exact Hb. apply IH. exact Hb.
Qed.

Corollary xtn_shiftl_exact : forall k b, 0 <= b ->
  xtn k (Z.shiftl b (Z.of_nat k)) = b.
Proof.
  intros k b Hb.
  replace (Z.of_nat k) with (Z.of_nat (k + 0)) by (f_equal; lia).
  rewrite (xtn_shiftl k 0 b Hb). cbn [Z.of_nat]. apply Z.shiftl_0_r.
Qed.

(** and hence, at any exponent at least [k], a shifted byte costs [k] fewer
    steps. *)
Lemma xtn_shifted_byte : forall n k b, 0 <= b -> (k <= n)%nat ->
  xtn n (Z.shiftl b (Z.of_nat k)) = xtn (n - k) b.
Proof.
  intros n k b Hb Hk.
  replace n with (k + (n - k))%nat at 1 by lia.
  rewrite xtn_add, xtn_shiftl_exact by exact Hb. reflexivity.
Qed.

(* =========================================================================
   2.  Byte-wise CRC-32
   ========================================================================= *)

Definition byteZ (c : Z) (k : nat) : Z :=
  Z.land (Z.shiftr c (8 * Z.of_nat k)) 255.

Lemma byteZ_range : forall c k, 0 <= byteZ c k < 256.
Proof.
  intros c k. unfold byteZ.
  replace 255 with (Z.ones 8) by reflexivity.
  rewrite Z.land_ones by lia.
  change (2 ^ 8) with 256. apply Z.mod_pos_bound. lia.
Qed.

(** zlib's [crc_table]. *)
Definition crc_tab (n : Z) : Z := xtn 8 n.

(** One byte absorbed: [(c >> 8) XOR crc_table[(c XOR b) & 0xff]].  The
    identity below is what removes the table from the algebra. *)
Definition crc_step (c b : Z) : Z := xtn 8 (Z.lxor c b).

Definition crc_fold (c : Z) (bs : list Z) : Z := fold_left crc_step bs c.

(** The exported entry point: zlib's [crc32_z] complements in and out. *)
Definition MASK32 : Z := 4294967295.
Definition crc32_model (init : Z) (bs : list Z) : Z :=
  Z.lxor (crc_fold (Z.lxor init MASK32) bs) MASK32.

Lemma crc_fold_nil : forall c, crc_fold c [] = c. Proof. reflexivity. Qed.
Lemma crc_fold_cons : forall c b bs, crc_fold c (b :: bs) = crc_fold (crc_step c b) bs.
Proof. reflexivity. Qed.
Lemma crc_fold_app : forall bs cs c, crc_fold c (bs ++ cs) = crc_fold (crc_fold c bs) cs.
Proof. intros bs cs c. unfold crc_fold. apply fold_left_app. Qed.

Lemma crc_fold_range : forall bs c, 0 <= c < 4294967296 ->
  (forall b, In b bs -> 0 <= b < 256) -> 0 <= crc_fold c bs < 4294967296.
Proof.
  induction bs as [|b bs IH]; intros c Hc Hb; [exact Hc|].
  rewrite crc_fold_cons. apply IH.
  - unfold crc_step. apply xtn_range. apply lxor_bound32; [exact Hc|].
    assert (Hb0 : 0 <= b < 256) by (apply Hb; left; reflexivity). lia.
  - intros x Hx. apply Hb. right. exact Hx.
Qed.

(* =========================================================================
   3.  The braided CRC, and why it is the same thing
   ========================================================================= *)

(** A four-byte little-endian word. *)
Definition wordLE (b0 b1 b2 b3 : Z) : Z :=
  Z.lxor b0 (Z.lxor (Z.shiftl b1 8) (Z.lxor (Z.shiftl b2 16) (Z.shiftl b3 24))).

(** Splitting a 32-bit value into its four bytes, as [xtn] sees it. *)
(** The split proved by a cleaner route: [xtn] on a word equals the XOR of
    [xtn] on its shifted bytes, and [xtn_shifted_byte] discharges each
    shift.  Stating it over [wordLE] rather than over [byteZ] avoids all
    bit-extraction reasoning, and [wordLE] is the form both the walk and the
    braid table present anyway. *)
Lemma xtn_wordLE : forall n b0 b1 b2 b3,
  0 <= b0 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 -> (24 <= n)%nat ->
  xtn n (wordLE b0 b1 b2 b3)
  = Z.lxor (xtn n b0)
      (Z.lxor (xtn (n - 8) b1) (Z.lxor (xtn (n - 16) b2) (xtn (n - 24) b3))).
Proof.
  intros n b0 b1 b2 b3 H0 H1 H2 H3 Hn. unfold wordLE.
  rewrite !xtn_xor.
  replace 8 with (Z.of_nat 8) by reflexivity.
  replace 16 with (Z.of_nat 16) by reflexivity.
  replace 24 with (Z.of_nat 24) by reflexivity.
  rewrite (xtn_shifted_byte n 8 b1) by (assumption || lia).
  rewrite (xtn_shifted_byte n 16 b2) by (assumption || lia).
  rewrite (xtn_shifted_byte n 24 b3) by (assumption || lia).
  reflexivity.
Qed.

(** Absorbing a whole little-endian word is four [crc_step]s — and it is
    [xtn 32] of the XOR, with no table in sight. *)
Theorem crc_step4 : forall c b0 b1 b2 b3,
  0 <= b0 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 ->
  crc_step (crc_step (crc_step (crc_step c b0) b1) b2) b3
  = xtn 32 (Z.lxor c (wordLE b0 b1 b2 b3)).
Proof.
  intros c b0 b1 b2 b3 H0 H1 H2 H3. unfold crc_step.
  rewrite (xtn_xor 32 c (wordLE b0 b1 b2 b3)).
  rewrite (xtn_wordLE 32 b0 b1 b2 b3) by (assumption || lia).
  cbn [Nat.sub].
  rewrite !xtn_xor, <- !xtn_add.
  cbn [Nat.add].
  rewrite !Z.lxor_assoc. reflexivity.
Qed.

(** zlib's [crc_braid_table[k][i]], N = 5 lanes of W = 4 bytes.  The
    exponent is [(N*W + 3 - k) * 8 = (23 - k) * 8]: the byte's own position
    within the word, plus the 20-byte stride the lane skips. *)
Definition braid_tab (k : nat) (i : Z) : Z := xtn ((23 - k) * 8) (Z.shiftl i 24).

(** and equivalently, with the [<< 24] cancelled. *)
Lemma braid_tab_alt : forall k i, 0 <= i -> (k <= 3)%nat ->
  braid_tab k i = xtn ((23 - k) * 8 - 24) i.
Proof.
  intros k i Hi Hk. unfold braid_tab.
  replace 24 with (Z.of_nat 24) by reflexivity.
  rewrite (xtn_shifted_byte ((23 - k) * 8) 24 i) by (assumption || lia).
  reflexivity.
Qed.

(** One lane's round: the four table lookups zlib XORs together.  The four
    bytes are arguments rather than extracted here, because the machine has
    them in four separate registers ([zext.b] and [srliw] produce them) and
    because it keeps every bit-extraction obligation on the walk's side of
    the interface, where the register facts already live. *)
Definition braid_round4 (b0 b1 b2 b3 : Z) : Z :=
  Z.lxor (braid_tab 0 b0)
    (Z.lxor (braid_tab 1 b1) (Z.lxor (braid_tab 2 b2) (braid_tab 3 b3))).

(** THE BRAID THEOREM.  A lane round absorbs the lane's four bytes and
    advances the result past the other sixteen bytes of the block:
    [xtn 160 = xtn 128 . xtn 32], absorb four then skip sixteen.  Everything
    the braided main loop does is this, five times per round.

    Note what this does NOT need: no polynomial type, no [multmodp], no
    [x2nmodp], no quotient ring.  The whole content is [xtn_wordLE] plus
    exponent arithmetic — which is why crc32_z is a mechanical walk and not
    a research item. *)
Theorem braid_round4_xtn : forall b0 b1 b2 b3,
  0 <= b0 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 ->
  braid_round4 b0 b1 b2 b3 = xtn 160 (wordLE b0 b1 b2 b3).
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3. unfold braid_round4.
  rewrite !braid_tab_alt by (assumption || lia).
  rewrite (xtn_wordLE 160 b0 b1 b2 b3) by (assumption || lia).
  cbn [Nat.sub Nat.mul]. reflexivity.
Qed.

(** Absorbing a four-byte word, named for the walk. *)
Definition absorb4 (c w : Z) : Z := xtn 32 (Z.lxor c w).

Lemma braid_round4_absorb : forall c b0 b1 b2 b3,
  0 <= b0 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 ->
  xtn 128 (absorb4 c (wordLE b0 b1 b2 b3))
  = xtn 160 (Z.lxor c (wordLE b0 b1 b2 b3)).
Proof.
  intros. unfold absorb4. rewrite <- xtn_add. reflexivity.
Qed.

(* -------------------------------------------------------------------------
   The two bridges the walk needs between a 32-bit register value and its
   four bytes.  Both are stated over [byteZ], which is exactly what the
   machine's [zext.b] / [srliw] pair computes.
   ------------------------------------------------------------------------- *)

Lemma testbit_high : forall v n m, 0 <= v < 2 ^ n -> 0 <= n <= m ->
  Z.testbit v m = false.
Proof.
  intros v n m Hv Hm.
  destruct (Z.eq_dec v 0) as [E|Hv0]; [rewrite E; apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|].
  assert (Z.log2 v < n) by (apply (proj1 (Z.log2_lt_pow2 v n ltac:(lia))); lia).
  lia.
Qed.

Lemma land_shiftl_disj : forall x y k, 0 <= x < 2 ^ k -> 0 <= k -> 0 <= y ->
  Z.land x (Z.shiftl y k) = 0.
Proof.
  intros x y k Hx Hk Hy. apply Z.bits_inj'. intros m Hm.
  rewrite Z.land_spec, Z.bits_0, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec m k) as [Hlt|Hge].
  - rewrite (Z.testbit_neg_r y (m - k)) by lia. apply Bool.andb_false_r.
  - rewrite (testbit_high x k m Hx) by lia. reflexivity.
Qed.

Lemma wordLE_sum : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  wordLE b0 b1 b2 b3 = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZChecksum ()) [] "p%1p%2p%3p%4p'2g0000S10Q10Q10Q10g000NS11g000iS12g001ES13f3O2g001cS14f3g002?S15g002]S16Q16Q16Q16Q16Q16Q16Q16g003BS17O1O1S18O1S19O1S1:O1O1O1O1S1;O1S1<O2O2S1=Q1=Q1=Q1=g003gS1>Q10g004ES1?f4g004bS1@Q15Q16Q17O1O1S1AQ15Q16Q16Q16g005?S1BQ17O1O1O1O1S1CO1S1DO2S1EO2S1FQ10g005dS1GQ10f0Q1?Q15Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q1;O1O1O1O1O1O1O1O1S1HO1O1O1O1O1O1O1O1O1S1If5O2O3i201zpB0120g006>S1Jg006^S1Kg007>S1LQ10O1Q1LQ10O1O2S1MO1S1Ng007hS1OQ1MO1S1Pg008HS1QQ10f5Q1JQ10O1O3Q1OQ10O1g008hS1Rg009WS1Sf0f1g00:FS1TQ10g00;0S1UQ10Q17O2S1Vg00;ZS1WQ10g00<DS1XQ10Q1AO2S1Yg00<nS1ZQ1DO1O3O3S1[Q1TQ10Q1XQ10Q1IO2S1\Q1VO3S1]g00=LS1^g00=hg00>BS1_g00>bS1`O2S1aQ1GQ1_g00?BQ10Q13Q15Q17O1g00@3S1bQ1?g00@PS1cg00@mS1dg00AJS1eg00AgS1ff1O:S1gQ1OQ1KQ1KQ10g00BHO2g00C0Q10O1O2O1S1hg00CXS1iQ10Q1eg00D>S1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q1[O<Q1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q1]O<O4i213lmppB2121Q1`O3dO7i227fv_listpB2122i238hyp_listpB2123Q1GQ10Q1FQ1?Q1If4O2S1kO3S1leQ1leg00DkS1mf4Q1DO2S1ng00EKS1of4Q1DQ11Q12Q13f4O2Q14f4Q1<O2Q12Q13Q1DO2S1pf0Q12Q13f6O2S1qQ14f7Q1<O2Q11Q12Q13f9O2S1rQ14f9Q1<O2S1sQ1pf5Q12Q13f;O2S1tQ14f<Q1<O2S1uQ11Q12Q13f>O2S1vQ14f>Q1<O2S1wQ1pf:Q12Q13f@O2S1xQ14fAQ1<O2S1yQ11Q12Q13fCO2S1zQ14fCQ1<O2S1{Q1pf?Q12Q13fEO2S1|Q14fFQ1<O2S1}Q1Jg00F4S1~O1Q1OQ1~O1g00F`S20Q10O1g00G>S21Q10O1g00G\S22g00H@S23Q10O1g00HkS24g00IJS25Q25g00IjS26g00JJS27Q10g00K5S28Q10Q13O2S29g00KXS2:Q28Q10Q1DO2O4g00L?S2;O7g00L_Q23Q10O1Q26O2S2<g00MAf0f2Q1aQ1GQ1_g00N3f0f2O2Q1`O3dg00N_Q10Q13f1O3O4S2=i244__ffpB2124i258__varmappB2125i265__witpB2126Q1pf0i277__arithpB2127S2>i282H6pB0128i292H0pB0129f1f0O2n2001000000121000000i2:2H5pB012:i2;2H1pB012;f1f0O2n2001000000121000000i2<2H4pB012<i2=2H2pB012=f1f0O2n2001000000121000000i2>2H3pB012>i2?1HpB012?f1f0O2n2001000000121000000O3O6Q1GQ10Q1nQ1kO3Q1>Q10Q1?f6Q1@Q1AQ15Q1:O1S2?O2S2@O2S2AQ10Q1GQ10f0Q1?Q15Q1HO1S2Bf7O2O3pB0120Q1NQ1PQ1QQ10f7Q1JQ10O1O3Q1OQ10O1Q1RQ1Sf0f1Q1TQ10Q1VQ1WQ10Q1YQ1ZQ2?O1O3S2CO3S2DQ1TQ10Q1XQ10Q2BO2S2EQ1VO3S2FQ1^Q1aQ1GQ1_Q1gQ1hQ1iQ10Q1eQ1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q2DO<Q1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q2FO<S2GO4pB2121Q1`O3dO7pB2122pB2123Q1GQ10Q2AQ1?Q2Bf6O2S2HO3S2IeQ2IeQ1mf6Q2?O2S2JQ1of6Q2?Q11Q12Q13f5O2Q14f5Q1<O2Q12Q13Q2?O2S2Kf1Q12Q13f7O2Q14f8Q1<O2S2LQ11Q12Q13f:O2S2MQ14f:Q1<O2S2NQ2Kf6Q12Q13f<O2S2OQ14f=Q1<O2S2PQ11Q12Q13f?O2S2QQ14f?Q1<O2S2RQ2Kf;Q12Q13fAO2S2SQ14fBQ1<O2S2TQ11Q12Q13fDO2S2UQ14fDQ1<O2S2VQ2Kf@Q12Q13fFO2S2WQ14fGQ1<O2S2XQ1JQ1~O1Q1OQ1~O1Q20Q10O1Q21Q10O1Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q29Q2:Q28Q10Q2?O2O4Q2;O7Q2<Q2=pB2124pB2125pB2126Q2Kf0pB2127S2YpB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000O3O6Q1GQ10Q2JQ2HO3Q1>Q10Q1?f8Q1@Q1AQ15Q19O1S2ZO2S2[O2S2\Q10Q1GQ10f0Q1?Q1<f9O2S2]O3pB0120Q1NQ1PQ1QQ10f9Q1JQ10O1O3S2^Q1OQ10O1Q1RQ1Sf0f1Q1TQ10Q1VQ1WQ10Q1YQ1ZQ2ZO1O3S2_O3S2`Q1TQ10Q1XQ10Q1<O2S2aQ1VO3S2bQ1^Q1aQ1GQ1_Q1gQ1hQ1iQ10Q1eQ1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q2`O<Q1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q2bO<O4pB2121Q1`O3dO7pB2122pB2123Q1GQ10Q2\Q1?Q1<f8O2S2cO3S2deQ2deQ1mf8Q2ZO2S2eQ1of8Q2ZQ11Q1qQ14f6Q1<O2Q12Q13Q2ZO2S2ff2Q12Q13f8O2S2gQ1sQ11Q1tQ14f;Q1<O2S2hQ2ff7Q12Q13f=O2S2iQ1wQ11Q1xQ14f@Q1<O2S2jQ2ff<Q12Q13fBO2S2kQ1{Q11Q1|Q14fEQ1<O2S2lQ2ffAQ12Q13fGO2S2mQ14fHQ1<O2S2nQ1JQ1~O1Q1OQ1~O1Q20Q10O1Q21Q10O1Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q29Q2:Q28Q10Q2ZO2O4Q2;O7Q2<Q2=pB2124pB2125pB2126Q2ff0pB2127S2opB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000O3O6Q1GQ10Q2eQ2cO3g00O>S2pQ10Q1bQ1mf8Q2?O2S2qQ1mf7Q1DO2S2rO2Q10Q1GQ10f0Q1bQ1?Q2Bf9O2S2sQ1?Q1If8O2O2S2tO3pB0120Q1>Q10Q1?Q2Bf8O2S2uQ10Q1GQ10Q1bf0Q1mf8Q1DO2S2vO2Q2tO3pB0120Q1>Q10Q1?Q1If7O2S2wQ10Q1GQ10Q1bQ2sf0O2Q2tO3pB0120Q1NQ1PQ1QQ10f9Q1QQ10f8Q1JQ10O1O3O3Q1OQ10O1Q1RQ1Sf0f1g00OZS2xQ10Q2FQ1TQ10Q1\Q1UQ10Q16Q17O1O2S2yO3O3S2zQ2zQ1^Q1aQ1GQ1_Q1gQ1hQ1iQ10Q1eQ1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q2zO<S2{Q2{O4pB2121Q1`O3dO7pB2122pB2123Q1GQ10Q1bQ2uQ2wO2S2|Q2|O3eQ2rf2O6Q2qf1O6g00PDS2}Q2qQ2rO2S2~g00PbS30Q2qQ2rQ1>Q10Q2uQ10Q1GQ10g00QLS31f0Q2vO2Q13O3pB0120Q1>Q10Q2uQ10Q1GQ10f0Q2sO3pB0120Q1NQ1PQ2^Q1OQ10O1Q1RQ1Sf0f1Q2FQ2FQ1^Q1aQ1GQ1_Q1gQ1hQ1iQ10Q1eQ2GQ2GO4pB2121Q1`O3dO7pB2122pB2123Q1GQ10Q2uQ2uO3eQ2qf1O6Q1GQ10Q2qQ2uO3Q2pQ10Q1mf9Q2?O2S32Q10Q1GQ10Q31f0Q1mf9Q1DO2S33O2Q13O3pB0120g00QjS34Q32f8Q1DQ1>Q10Q2sQ10Q11Q12Q13f0O2S35Q14f0Q1EO2O2pB0120g00SLS36Q1AQ1DO2Q14Q13Q1AO2S37Q1pQ14Q13Q1EO2pB1000pB1000Q12Q13Q1AO2S38g00T4S39g00TPS3:Q1AQ1Df1O3pB0000i2@2HapB012@Q38Q39Q12Q13Q1EO2pB1000pB112@Q11Q2MQ2NQ11Q12Q13Q1?Q2Bf<O2S3;O2Q14Q3;Q1EO2O2f6Q2OQ2PQ11Q2QQ2RQ11Q12Q13Q1?Q2Bf@O2S3<O2Q14Q3<Q1EO2O2f;Q2SQ2TQ11Q2UQ2VQ11Q12Q13Q1?Q2BfDO2S3=O2Q14Q3=Q1EO2O2f@Q2WQ2XQ11Q12Q13fIO2S3>Q14fIQ1<O2S3?Q11Q12Q13Q1?Q2BfHO2S3@O2Q14Q3@Q1EO2O2fEQ12Q13fKO2S3AQ14fLQ1<O2S3BQ10Q1QQ1~g00U4S3Cg00U`S3DQ10g00VIS3EO2S3Fg00VhS3Gg00WTS3HQ10Q3FQ3DQ10g00X=S3IQ3IQ3EO1O1S3JO2S3KO3g00X\S3LO2O2S3MQ1QQ1~Q3GQ3HQ10g00YHS3NQ10g00Z1S3OQ10Q2BO2Q3KO3Q3FO3Q3LO2Q1JQ1~O1O3O3Q1OQ1~O1g00ZZS3PQ10f1O2S3QQ21Q10O1g00[8S3RQ23Q10O1Q24Q25Q25Q26Q22Q23Q10O1Q24Q25Q25Q26Q27Q10g00[\S3SQ10Q17O2S3Tg00\?S3UQ28Q10Q1<O2S3VO4Q2;O7S3Wg00\fS3XQ25O1Q3RQ23Q10O1Q24Q25Q25Q26Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q29Q2:Q3TO4Q2;O7S3YQ3XQ25O1g00]HS3ZQ23Q10O1Q24Q25Q25Q26Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q29Q2:g00]lS3[Q10Q28Q10Q2BO2S3\Q3TO3S3]O4Q2;O7Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q3]Q3Ug00^OS3^Q10Q28Q10Q1AO2S3_g00_2S3`Q1CO1O3O4Q2;O7O7O8O8Q2<Q2=pB2124pB2125pB2126i2A4__x1pB012AQ10Q14f0Q1<O2S3aQ12Q13f1O2S3bQ11Q12Q13Q1?Q2Bf2O2S3cO2Q14Q3cQ1EO2O2pB1000pB1000pB112Af0fLf9f:O3pB2127pB0128pB0129f1f0O2n2001000010121000000pB012:pB012;f1f0O2n2001000010121000000pB012<pB012=f1f0O2n2001000010121000000pB012>pB012?f1f0O2n2001000010121000000i2B6__sat4pB212Bi2C6__sat5pB212CQ11Q12Q13Q2sO2Q14Q2sQ1EO2O2eQ32f2O6Q11Q2gQ2LQ1pf4Q2MQ2hQ11Q2iQ2PQ1pf9Q2QQ2jQ11Q2kQ2TQ1pf>Q2UQ2lQ11Q2mQ2XQ1pfCQ3>Q14fJQ1<O2S3dQ2>pB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000Q11Q2gQ2LQ1rf4Q2MQ2hQ11Q2iQ2PQ2if9Q2QQ2jQ11Q2kQ2TQ2Sf>Q2UQ2lQ11Q2mQ2XQ1|fCQ3>Q3dQ10Q1JQ1~O1Q1OQ1~O1Q3QQ21Q10O1Q3RQ23Q10O1Q24Q25Q25Q26Q3YQ3XQ25O1Q3YO8Q2<Q2=pB2124pB2125pB2126pB012AQ10Q35Q3bpB1000pB112Af0fIf>O2pB2127pB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000O6Q2sf0O6pB212?Q2qf1O6O3O6Q1GQ10Q2~Q2|O3Q1>Q10Q2tQ10Q1GQ10Q2}Q1mf;Q2ZO2S3ef0O2Q1bQ1?Q1<f;O2S3fQ1bQ1?Q2Bf:O2S3gQ1?Q1If9O2S3hO2S3iO2S3jO3pB0120Q2pQ10Q1bQ1mf:Q2ZO2S3kQ2tO2Q10Q1GQ10f0Q3jO3pB0120Q1>Q10Q1?Q1<f:O2S3lQ10Q1GQ10Q1bf0Q3iO2Q3jO3pB0120Q1NQ1PQ1QQ10f;Q1QQ10f:Q2^O3S3mO3Q1OQ10O1Q1RQ1Sf0f1Q2xQ10Q2bQ2xQ10Q1TQ10Q2EQ2yO3Q1TQ10Q1\Q1UQ10Q1BQ17O1O2S3nO3O3O3S3oQ3oQ1^Q1aQ1GQ1_Q1gQ1hQ1iQ10Q1eQ1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q3oO<S3pQ3pO4pB2121Q1`O3dO7pB2122pB2123Q1GQ10Q1bQ3lQ2tO2S3qQ3qO3eQ3kf1O6Q2}Q3kQ2tO2Q30Q3kQ2tQ1>Q10Q1?Q1bf9Q2cO2S3rQ2@O2S3sQ10Q1GQ10f0Q3iO3pB0120Q1NQ1PQ3mQ1OQ10O1Q1RQ1Sf0f1Q1TQ10Q2xQ10Q1VQ1TQ10Q2aQ2yO3S3tO3S3uQ2CO3S3vQ2zQ1^Q1aQ1GQ1_Q1gQ1hQ1iQ10Q1eQ1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q3vO<Q2{O4pB2121Q1`O3dO7pB2122pB2123Q1GQ10Q3sQ2tO3S3weQ3weQ1mQ3rQ2?O2S3xQ1oQ3rQ2?Q11Q2gQ2LQ2Kf4Q2MQ2hQ11Q2iQ2PQ2Kf9Q2QQ2jQ11Q2kQ2TQ2Kf>Q2UQ2lQ11Q2mQ2XQ2KfCQ3>Q3dQ2YpB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000O3O6Q1GQ10Q3xQ2tO3Q2pQ10Q1mQ1bf:Q2]O2S3yQ2?O2Q10Q1GQ10Q31Q1mf<Q2ZO2f0O2Q13O3pB0120Q1>Q10Q3fQ10Q1GQ10Q31f0Q1mQ1bf;Q3lO2S3zQ2?O2O2Q13O3pB0120Q34Q3fQ3yQ2?Q36Q1AQ2?O2Q37Q2KQ14Q13Q2@O2pB1000pB1000Q38Q39Q3:Q1AQ2?f1O3pB0000pB012@Q38Q39Q12Q13Q2@O2pB1000pB112@Q11Q1tQ2hQ11Q12Q13Q1?Q1<f>O2S3{O2Q14Q3{Q2@O2O2f7Q2iQ1wQ11Q1xQ2jQ11Q12Q13Q1?Q1<fBO2S3|O2Q14Q3|Q2@O2O2f<Q2kQ1{Q11Q1|Q2lQ11Q12Q13Q1?Q1<fFO2S3}O2Q14Q3}Q2@O2O2fAQ2mQ2nQ11Q12Q13fJO2S3~Q3dQ11Q12Q13Q1?Q1<fJO2S40O2Q14Q40Q2@O2O2fFQ12Q13fLO2S41Q14fMQ1<O2Q10Q1QQ1~Q3MQ1QQ1~Q3GQ3HQ10Q3NQ10Q3OQ10Q1<O2S42Q3KO3Q3FO3Q3LO2Q1JQ1~O1O3O3Q1OQ1~O1Q3QQ21Q10O1Q3RQ23Q10O1Q24Q25Q25Q26Q3WQ3XQ25O1Q3RQ23Q10O1Q24Q25Q25Q26Q3YQ3XQ25O1Q3ZQ23Q10O1Q24Q25Q25Q26Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q29Q2:Q3[Q10Q3VQ3TO3S43O4Q2;O7Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q43Q3UQ3^Q10Q3_Q3`Q1:O1O3O4Q2;O7O7O8O8Q2<Q2=pB2124pB2125pB2126pB012AQ10Q3aQ3bQ11Q12Q13Q1?Q1<f2O2S44O2Q14Q44Q2@O2O2pB1000pB1000pB112Af0fNf5f6O3pB2127pB0128pB0129f1f0O2n2001000010121000000pB012:pB012;f1f0O2n2001000010121000000pB012<pB012=f1f0O2n2001000010121000000pB012>pB012?f1f0O2n2001000010121000000pB212BpB212CQ11Q12Q13Q3fO2Q14Q3fQ2@O2O2eQ11Q1rQ1sQ2Kf5Q1tQ1uQ11Q1vQ1wQ2Kf:Q1xQ1yQ11Q1zQ1{Q2Kf?Q1|Q1}Q11Q12Q13fHO2S45Q2nQ2KfDQ3~Q14fKQ1<O2S46Q2YpB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000Q11Q1rQ1sQ12Q13Q3zO2f5Q1tQ1uQ11Q1vQ1wQ12Q13Q1bf?Q3{O2O2f:Q1xQ1yQ11Q1zQ1{Q12Q13Q1bfCQ3|O2O2f?Q1|Q1}Q11Q45Q2nQ12Q13Q1bfGQ3}O2O2fDQ3~Q46Q10Q10Q1QQ1~Q3CQ3HQ10Q3DQ10Q3IQ3EO1O2Q3FO3S47Q3GQ3HQ10Q3FQ3DQ10Q3IQ3JO1S48O2S49O3Q3LO2O2Q1JQ1~O1O3Q1OQ1~O1g00_PS4:Q10Q3PQ10f2O2S4;f1Q20Q10O1O4Q21Q10O1Q3RQ23Q10O1Q24Q25Q25Q26Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q29Q2:Q3SQ10Q16Q17O1O2S4<O4Q2;O7S4=Q3XQ25O1Q3RQ23Q10O1Q24Q25Q25Q26Q3YQ3XQ25O1Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q29Q2:g00_nS4>Q10Q3TQ3[Q10Q3VQ4<O3O3S4?O4Q2;O7O8O8Q2<Q2=pB2124pB2125pB2126pB012Ai2D4__x2pB012DQ10Q10Q3bQ3bQ12Q13Q1bf2Q1?Q1<f3O2O2O2pB1000pB1000pB112ApB112Df0fJfKf>f:O4pB2127pB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000O6Q3ef2O6Q3if0O6pB212?O3O6Q2}Q32Q2vO2S4@f0O6Q1GQ10Q2}Q3kQ4@O2Q3qO3Q1>Q10Q3jQ10Q1GQ10Q2}f=f0O2Q1bQ1bQ1bf=Q1?Q1<f<O2S4AO2Q1?Q2Bf;O2S4BO2S4CQ1?Q1If:O2S4DO2S4EO3pB0120Q2pQ10Q1bf<Q3jO2S4FQ10Q1GQ10f0Q4EO3pB0120Q1NQ1PQ1QQ10f=Q1QQ10f<Q1QQ10f;Q1QQ10f:Q1JQ10O1O3O3O3S4GO3Q1OQ10O1Q1RQ1Sf0f1Q2xQ10Q1VQ2xQ10Q3tQ2xQ10Q1TQ10Q2EQ3nO3S4HQ1TQ10Q1\Q1UQ10Q18O2O3S4IO3O3O3S4JQ2xQ10Q2xQ10Q3uQ4HO3S4KQ4IO3S4LQ1^Q1aQ1GQ1_Q1gQ1hQ1iQ10Q1eQ1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q4JO<Q1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q4LO<O4pB2121Q1`O3dO7pB2122pB2123Q1GQ10Q4FQ1bQ1bQ1bf<Q3fO2Q3gO2S4MQ3hO2O3eQ2}f<Q3jO2Q30f<Q3jQ1>Q10Q1?Q1bQ3zQ2sO2S4NQ2[O2S4OQ10Q1GQ10f0Q1bQ4AQ1bQ4BQ4DO2O2S4PO3pB0120Q1NQ1PQ4GQ1OQ10O1Q1RQ1Sf0f1Q1TQ10Q4KQ2_O3S4QQ3oQ1^Q1aQ1GQ1_Q1gQ1hQ1iQ10Q1eQ1jQ10Q13Q15Q17O1Q1bQ1?Q1cQ1dQ1eQ1fQ1Sf0Q4QO<Q3pO4pB2121Q1`O3dO7pB2122pB2123Q1GQ10Q4OQ3jO3S4ReQ4ReQ1mQ4NQ2ZO2S4SQ1oQ4NQ2ZQ11Q1rQ1sQ2ff5Q1tQ1uQ11Q1vQ1wQ2ff:Q1xQ1yQ11Q1zQ1{Q2ff?Q1|Q1}Q11Q45Q2nQ2ffDQ3~Q46Q2opB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000O3O6Q1GQ10Q4SQ3jO3Q2pQ10Q1mQ4MQ2ZO2Q10Q1GQ10Q31f>f0O2Q13O3pB0120Q34f=Q4MQ2ZQ36Q1AQ2ZO2Q37Q2fQ14Q13Q2[O2pB1000pB1000Q38Q39Q3:Q1AQ2Zf1O3pB0000pB012@Q38Q39Q12Q13Q2[O2pB1000pB112@Q11Q2OQ1uQ11Q1xQ14f@Q2[O2O2f8Q1vQ2RQ11Q2SQ1yQ11Q2UQ14fDQ2[O2O2f=Q1zQ2VQ11Q2WQ1}Q11Q45Q14fHQ2[O2O2fBQ45Q3?Q11Q3AQ46Q11Q41Q14fLQ2[O2O2fGQ12Q13fMO2Q14fNQ1<O2Q10Q1JQ1~O1Q1OQ1~O1Q3QQ21Q10O1Q3RQ23Q10O1Q24Q25Q25Q26Q3WQ3XQ25O1Q3RQ23Q10O1Q24Q25Q25Q26Q3YQ3XQ25O1Q3ZQ23Q10O1Q24Q25Q25Q26Q3YQ22Q23Q10O1Q24Q25Q25Q26Q27Q10Q3TQ3UQ3^Q10Q3_Q3`Q19O1O3O4Q2;O7O7O8O8Q2<Q2=pB2124pB2125pB2126pB012AQ10Q3aQ3bQ11Q12Q13f2O2S4TQ14f2Q2[O2O2pB1000pB1000pB112Af0fPf1f2O3pB2127pB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000pB212BpB212CQ11Q2iQ14f=Q2[O2O2eQ11Q2MQ2NQ2ff6Q2OQ2PQ11Q2QQ2RQ2ff;Q2SQ2TQ11Q2UQ2VQ2ff@Q2WQ2XQ11Q3>Q3?Q2ffEQ3AQ3BQ2opB0128pB0129f1f0O2n2001000000121000000pB012:pB012;f1f0O2n2001000000121000000pB012<pB012=f1f0O2n2001000000121000000pB012>pB012?f1f0O2n2001000000121000000Q11Q2MQ2NQ12Q13Q4CO2f6Q2OQ2PQ11Q2QQ2RQ12Q13Q1bQ1bfAQ1?Q1<f@O2O2Q1?Q2Bf?O2O2O2f;Q2SQ2TQ11Q2UQ2VQ12Q13Q1bQ1bfEQ1?Q1<fDO2O2Q1?Q2BfCO2O2O2f@Q2WQ2XQ11Q3>Q3?Q12Q13Q1bQ1bfIQ1?Q1<fHO2O2Q1?Q2BfGO2O2O2fEQ3AQ3BQ10Q10Q10Q1QQ1~Q3CQ47Q3GQ3HQ10Q3FQ3HQ10Q3NQ10Q42Q3DQ10Q3IQ48O1O2O3Q49O3O3Q3LO2O2Q1JQ1~O1O3Q1OQ1~O1Q4:Q10Q4;f1Q3PQ10f3O2O4Q21Q10O1Q3RQ23Q10O1Q24Q25Q25Q26Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q29Q2:Q3SQ10Q1BQ17O1O2S4UO4Q2;O7Q3XQ25O1Q3RQ23Q10O1Q24Q25Q25Q26Q4=Q3XQ25O1Q3RQ23Q10O1Q24Q25Q25Q26Q3YQ3XQ25O1Q22Q23Q10O1Q24Q25Q25Q26Q27Q10Q29Q2:Q4>Q10Q4?Q3[Q10Q3\Q4UO3O3O4Q2;O7O8O8O8Q2<Q2=pB2124pB2125pB2126pB012ApB012Di2E4__x3pB012EQ10Q10Q10Q4TQ4TQ4TQ12Q13Q1bQ1bf3Q1?Q1<f4O2O2Q1?Q2Bf5O2S4VO2O2pB1000pB1000pB1000pB112ApB112DpB112Ef0fKfLfMf>f:f6O6pB2127pB0128pB0129f1f0O2n2001000010121000000pB012:pB012;f1f0O2n2001000010121000000pB012<pB012=f1f0O2n2001000010121000000pB012>pB012?f1f0O2n2001000010121000000O6Q4Pf0O6pB212?O3O6Q2}Q3eQ2}Q1mf:Q2?O2Q33O2O2f0O6i2F1BpB212Fi2G1ApB212Gi2H2S1pB212Hi2I2S2pB212Ii2J2S3pB212JQ1GQ10g00`Qf7f6f5f4O4Q1bQ1bQ1bf7Q1?Q1<f6O2O2Q4VO2Q1kO2O3epB012>pB012=pB012;pB0129i2K2b3pB012Ki2L2b2pB012Li2M2b1pB012Mi2N2b0pB012No").
Qed.

(** A 32-bit value IS the little-endian word of its own four bytes. *)
Lemma wordLE_bytes : forall v, 0 <= v < 4294967296 ->
  wordLE (byteZ v 0) (byteZ v 1) (byteZ v 2) (byteZ v 3) = v.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZChecksum ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002]S17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17g003BS18O1O1S19O1S1:O1S1;O1O1O1O1S1<O1O1O1O1O1O1O1O1S1=O1O1O1O1O1O1O1O1S1>O1O1O1O1O1O1O1O1S1?O1S1@O2S1AO2g00aiS1Bg00=hS1CQ10Q16g005?S1DQ1DQ1DQ1DQ1DQ1DQ1DQ18O1O1S1EO1S1FO1O1O1O1O1S1GO2g005dS1HQ10g00bHQ16Q1:O1S1IO1S1JQ1GO3g00O>S1KQ10Q1JQ10Q1HQ10g00QLS1Lg00bfS1Mf4g004ES1NQ1Ig00cFS1Of2O1O2S1PO2f0O2g00cfS1Qg00dFS1Rf4g004bS1SQ16Q17Q18O1O1S1TQ1PO2O2Q16Q1<O1S1UO2S1VO3i201zpB0120g003gS1WQ10Q1QQ1Mf3Q1NQ1IQ1Of1O1O2S1XO2S1YQ1SQ1TQ1IO2S1ZO2Q10Q1HQ10f0Q1VO3pB0120Q1WQ10Q1Rf3Q1SQ1TQ1XO2O2S1[Q10Q1HQ10Q1Qf0Q1ZO2Q1VO3pB0120Q1CQ10Q1QQ1[Q1UO2O2Q1Yg00dcf3Q1Xg00eLf1O1Q12Q13Q1Of1O1O2Q11Q12Q13f4O2S1\Q15f4Q1@O2Q12Q13Q1NQ1IQ1Of3O1O2O2f3Q12Q13f6O2S1]Q15f7Q1@O2Q10g008HS1^g00F4S1_g00U4S1`g00U`S1aQ10g00VIS1bO2S1cg00VhS1dg00WTS1eQ10Q1cQ1aQ10g00X=S1fQ1fQ1bO1O1S1gO2S1hO3g00X\S1iO2O2g006>S1jQ1_O1O3g007hS1kQ1_O1g00ZZS1lQ10f1O2S1mg00G>S1nQ10O1g00[8S1og00H@S1pQ10O1g00HkS1qg00IJS1rQ1rg00IjS1sg00G\S1tQ1pQ10O1Q1qQ1rQ1rQ1sg00JJS1uQ10g00K5S1vQ10Q13O2S1wg00KXS1xg00[\S1yQ10Q18O2S1zO4g00L?S1{O7S1|g00\fS1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xg00]lS1~Q10Q1vQ10Q1IO2S20Q1zO3O4Q1{O7O8g00L_Q1pQ10O1Q1sO2S21g00MAf0f2Q1Cg00>BS22g00>bS23O2Q1HQ22g00N3f0f2O2Q23O3dg00N_Q10Q13f1O3O4S24i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124Q10Q14Q12Q13Q1NQ1If1O2O2pB1000pB1124f0Q1Of7O1f5O2i257__arithpB2125i262H0pB0126i271HpB0127f1f0O2n2011000000121000000i284cstrpB2128O3O6Q1LQ1YQ1JO2g00f1Q1YQ1IQ11Q12Q13f3O2S25Q15f3Q1@O2S26Q12Q13Q1IO2S27f2Q12Q13f5O2S28Q15f6Q1@O2S29Q1jQ1_O1Q1kQ1_O1g00F`S2:Q10O1Q1nQ10O1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ20O4Q1{O7Q21Q24pB2121pB2122pB2123Q27f0pB2125pB0126pB0127f1f0O2n2011000000121000000O3O6Q1Gf0O6pB2127Q1HQ10g00fTS2;f2f0O2Q1QQ1Rf2Q1SQ1TQ1NQ1IQ1Of0O1O2O2O2Q1UO2O3S2<ei291kpB0129Q1BQ2<pB1129Q1WQ10g00@3S2=Q2=Q2=Q2;f2Q1bO2S2>Q1NQ1UQ2;f2Q1fQ1bO1O2S2?O2O2Q1NQ16Q1=O1S2@Q2;f2Q1gO2S2AO2O2Q1NQ16Q1>O1S2BQ2;f2Q1fQ1gO1S2CO2S2DO2O2Q10Q1HQ10f0f3O3pB0120Q1WQ10Q1QQ1Rf2Q1SQ1TQ1NQ1IQ1OQ1bO1O2O2S2EO2Q1UO2S2FQ10Q1HQ10Q2=Q2=Q2=f0Q1NQ1UQ2;f3Q1fQ1bO1O2O2O2Q1NQ2@Q2;f3Q1gO2O2S2GO2Q1NQ2BQ2;f3Q2CO2O2S2HO2f3O3pB0120Q1WQ10Q1QQ1Rf2Q1SQ1TQ1NQ1IQ1OQ1fQ1bO1O1S2IO2S2JO2S2KO2Q1UO2S2LQ10Q1HQ10Q2=Q2=Q2=Q1QQ1Rf3Q2EO2S2MQ1UO2S2NQ1NQ1Uf0O2S2OO2Q2GO2Q2HO2f3O3pB0120Q1WQ10Q1QQ1Rf2Q1SQ1TQ1NQ1IQ1OQ1gO1S2PO2S2QO2S2RO2Q1UO2S2SQ10Q1HQ10Q2=Q2=Q2=Q2NQ1NQ1UQ1QQ1Rf3Q2KO2S2TQ1UO2O2S2UO2S2VQ1NQ2@f0O2O2Q2HO2f3O3pB0120Q1WQ10Q1QQ1Rf2Q1SQ1TQ1NQ1IQ1OQ2CO1S2WO2S2XO2S2YO2Q1UO2S2ZQ10Q1HQ10Q2=Q2=Q2VQ1NQ2@Q1QQ1Rf3Q2RO2S2[Q1UO2O2S2\O2Q1NQ2Bf0O2O2f3O3pB0120Q1WQ10f2Q10Q1HQ10Q2=Q2=Q2=Q1Qf0Q1UO2Q2UO2Q2\O2Q1NQ2BQ1QQ1Rf3Q2YO2S2]Q1UO2O2O2f3O3pB0120g00gkS2^f2Q1UQ11Q12Q13f2O2Q15f2Q1@O2g00hLS2_Q1HQ10Q1UQ13O3S2`O1S2af1Q1\Q15f5Q1@O2Q1jQ1_O1Q1kQ1_O1Q2:Q10O1Q1nQ10O1g00heS2bQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1vQ10Q1UO2S2cg00iIS2dQ1wO4Q1{O7O6S2eQ21Q24pB2121pB2122pB2123Q2`g00j0S2fpB1000S2gf0pB2125S2hpB0126pB0127f1f0O2n2011000000121000000O3Q1HQ10f2Q2=Q1NQ1UQ1Rf2Q1UO2O2Q1Qf2Q1UO2O2O3Q1WQ10Q1Rf3Q1NQ1UQ1UO2O2Q10Q1HQ10f0Q1Rf4Q2@O2S2iO3pB0120Q1CQ10Q1Rf3Q2@O2S2jO2Q1RQ1Rf3Q1UO2S2kQ1UO2S2lg00jMS2mf3Q1UQ1Ug00jnS2nf3Q1UO2S2oQ25Q12Q13Q1UO2S2pQ12Q13Q1Qf5Q1UO2O2pB1000pB1000S2qg00k_S2rf4Q1UO2S2sQ1\Q2pQ12Q13Q1Rf6Q1UO2S2tO2pB1000pB1000S2uQ2^f5Q1UO2S2vQ2aQ1HQ10f6Q2=Q1NQ1UQ2tO2Q1Qf6Q1UO2S2wO2O3pB1000S2xg00lPS2yf6Q1UO2S2zQ15Q13Q1UO2S2{Q11Q12Q13Q1Qf7Q1UO2S2|O2S2}Q15Q2|Q1UO2O2pB1000S2~g00m7S30f7Q1UO2S31Q15Q1UQ13O2S32Q11Q15Q1UQ1Qf8Q1UO2S33O2Q12Q33Q13O2O2pB1000S34g00m^S35f8Q1UO2S36Q2`Q1HQ10Q1Rf9Q1UO2S37Q13O3pB1000S38g00nDS39f9Q1UO2S3:Q2`Q1HQ10Q1Qf:Q1UO2S3;f:O3pB1000S3<Q1Rf:Q1UO2S3=Q10Q1Qf;Q1UO2S3>Q10Q11Q12Q13f<O2S3?Q15f<Q1@O2S3@Q2af;Q12Q13f>O2S3AQ15f?Q1@O2S3Bf;f1O1Q2pQ1]pB1000S3Cf=f2O1Q3CQ2hi2:6__sat3pB212:i2;6__sat2pB212;S3Di2<2H5pB012<i2=2H4pB012=f1f0O2n2011000000121000000i2>1rpB212>i2?1qpB212?i2@2H3pB212@i2A2H2pB212Ai2B2H1pB212BpB2126pB2127pB212;pB212:Q2oQ2qQ2sQ2uQ2vQ2xQ2zQ2~Q31Q34Q36Q38Q3:Q3<Q3=Q10Q3>Q10Q11Q3?Q3@Q2{f;Q3AQ3Bf;f1O1Q3Cf=f2O1Q3CQ1jQ1_O1Q1kQ1_O1Q2:Q10O1Q1nQ10O1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wg00\?S3EQ2cO4Q1{O7S3FQ21Q24pB2121pB2122pB2123Q2{f0pB2125S3GpB212:pB212;pB012<pB012=f1f0O2n2011000000121000000pB212>pB212?pB212@pB212ApB212BpB2126pB2127pB212;pB212:O5O6Q1HQ10Q2lQ2jO3Q1KQ10Q1RQ1Rf4Q1UO2S3HQ1UO2Q10Q1HQ10Q1Rf5Q1UO2S3IQ2=Q2OQ1QQ3IQ1UO2O2O3pB0120Q2^Q3HQ1UQ2nf4Q1UO2S3JQ1\Q2pQ12Q13Q2wO2pB1000pB1000S3KQ2rf5Q1UO2S3LQ28Q2pQ12Q13Q1Rf7Q1UO2S3MO2S3NpB1000pB1000S3OQ2^f6Q1UO2Q2aQ1HQ10f7Q2=Q1NQ1UQ3MO2Q2|O2O3pB1000Q2yf7Q1UO2Q2{Q11Q12Q13Q33O2Q15Q33Q1UO2O2pB1000Q30f8Q1UO2Q32Q11Q15Q1UQ1Qf9Q1UO2S3PO2Q12Q3PQ13O2O2pB1000Q35f9Q1UO2Q2`Q1HQ10Q3=Q13O3pB1000Q39f:Q1UO2Q2`Q1HQ10Q3>f;O3pB1000Q1Rf;Q1UO2Q10Q1Qf<Q1UO2S3QQ10Q11Q12Q13f=O2S3RQ15f=Q1@O2Q2af<Q12Q13f?O2Q15f@Q1@O2Q3DpB012<pB012=f1f0O2n2011000000121000000pB212>pB212?pB212@pB212ApB212BpB2126pB2127pB212;pB212:O3Q2if0O6pB2127Q1HQ10Q2kQ2=Q1NQ1UQ2jO2Q1QQ2kQ1UO2O2O3Q1WQ10Q1Rf4Q1NQ2@Q1UO2O2Q10Q1HQ10f0Q1Rf5Q2BO2S3SO3pB0120Q1CQ10Q1Rf4Q2BO2S3TO2Q1RQ2iQ1UO2S3UQ2mf4Q2@Q1UQ3JQ3KQ3LQ3OQ2rf6Q2@O2S3VQ1]Q12Q13Q2@O2S3WQ12Q13Q1Rf8Q2@O2O2pB1000pB1000S3XQ2nQ3MQ1UO2S3YQ3NQ2pQ12Q13Q1QQ37Q1UO2O2pB1000pB1000S3ZQ2^f8Q1UO2S3[Q2aQ1HQ10f9Q2=Q1NQ1UQ37O2Q3PO2O3pB1000S3\Q2yf9Q1UO2S3]Q2{Q11Q12Q13Q3;O2Q15Q3;Q1UO2O2pB1000S3^Q30f:Q1UO2S3_Q32Q11Q15Q1UQ3>O2Q12Q3>Q13O2O2pB1000S3`Q35f;Q1UO2S3aQ2`Q1HQ10Q1Rf<Q1UO2S3bQ13O3pB1000S3cQ39f<Q1UO2S3dQ2`Q1HQ10Q1Qf=Q1UO2S3ef=O3pB1000S3fQ1Rf=Q1UO2S3gQ10Q1Qf>Q1UO2S3hQ10Q2^f?Q2@O2S3iQ2_Q1HQ10Q2@Q13O3S3jO1S3kQ1HQ10f@Q2=Q1NQ2@Q1Rf@Q2@O2O2Q1Qf@Q2@O2O2O3pB1000S3lQ2yf@Q2@O2S3mQ15Q13Q2@O2S3nQ11Q12Q13Q1QfAQ2@O2S3oO2Q15Q3oQ2@O2O2pB1000S3pQ30fAQ2@O2S3qQ15Q2@Q13O2S3rQ11Q15Q2@Q1QfBQ2@O2S3sO2Q12Q3sQ13O2O2pB1000S3tQ35fBQ2@O2S3uQ3jQ1HQ10Q1RfCQ2@O2S3vQ13O3pB1000S3wQ39fCQ2@O2S3xQ3jQ1HQ10Q1QfDQ2@O2S3yfDO3pB1000S3zQ1RfDQ2@O2S3{Q10Q1QfEQ2@O2S3|Q10Q3[Q3\Q3]Q3^Q3_Q3`Q3aQ3cQ3dQ3fQ3gQ10Q3hQ10Q11Q12Q13fMO2S3}Q15fMQ1@O2S3~Q3kfLQ12Q13fOO2S40Q15fPQ1@O2S41fJf1O1Q3WQ3RpB1000S42fLf2O1Q2pQ12Q13fEO2S43pB1000S44fNf3O1Q44g00njS45f?f8O2g00oPS46Q1HQ10f?f8O3S47Q2_Q47O1O2S48eS49Q48Q1jQ1_O1Q1kQ1_O1Q2:Q10O1Q1nQ10O1Q2bQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1vQ10Q2@O2S4:Q2dQ1wO4Q1{O7O6S4;Q21Q24pB2121pB2122pB2123Q3jQ2fpB1000S4<f0pB2125i2C3H16pB212Ci2D6__sat6pB212Di2E6__sat5pB212Ei2F6__sat4pB212Fi2G3H15pB012Gi2H3H14pB012Hf1f0O2n2011000000121000000i2I2r1pB212Ii2J2q1pB212Ji2K3H13pB212Ki2L3H12pB212Li2M3H11pB212Mi2N3H10pB212Ni2O2H9pB212Oi2P2r0pB212Pi2Q2q0pB212Qi2R2H8pB212Ri2S2H7pB212Si2T2H6pB212TpB212<pB212=pB212>pB212?pB212@pB212ApB212BpB2126pB2127pB212:pB212FpB212EpB212DQ3JQ3KQ3LQ3OQ3VQ3XQ3YQ3ZQ3[Q3\Q3]Q3^Q3_Q3`Q3aQ3cQ3dQ3fQ3gQ10Q3hQ10Q3iQ3lQ3mQ3pQ3qQ3tQ3uQ3wQ3xQ3zQ3{Q10Q3|Q10Q3[Q3\Q3]Q3^Q3_Q3`Q3aQ3cQ3dQ3fQ3gQ10Q3hQ10Q11Q3}Q3~Q2{fLQ40Q41fJf1O1Q42fLf2O1Q44fNf3O1Q44Q49Q48Q3GpB212CpB212DpB212EpB212FpB012GpB012Hf1f0O2n2011000000121000000pB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212<pB212=pB212>pB212?pB212@pB212ApB212BpB2126pB2127pB212:pB212FpB212EpB212DO5O6Q1HQ10Q3UQ3TO3Q1KQ10Q1RQ1Rf5Q2@O2S4=Q1UO2Q10Q1HQ10Q1Rf6Q2@O2S4>Q2=Q2OQ1QQ4>Q1UO2O2O3pB0120Q2^Q4=Q1UQ2nf5Q1UO2S4?Q28Q2pQ2}pB1000pB1000S4@Q2rf6Q1UO2Q1]Q2pQ12Q13Q1Rf8Q1UO2S4AO2S4BpB1000pB1000Q2rf7Q2@O2Q12Q13f7O2S4CQ3WQ12Q13Q1Rf9Q2@O2S4DO2S4EpB1000pB1000Q2nQ4AQ1UO2Q4BQ2pQ12Q13Q1QQ3=Q1UO2O2pB1000pB1000Q2^f9Q1UO2Q2aQ1HQ10f:Q2=Q1NQ1UQ3=O2Q3;O2O3pB1000Q2yf:Q1UO2Q2{Q11Q12Q13Q3>O2Q15Q3>Q1UO2O2pB1000Q30f;Q1UO2Q32Q11Q15Q1UQ3QO2Q12Q3QQ13O2O2pB1000Q35f<Q1UO2Q2`Q1HQ10Q3gQ13O3pB1000Q39f=Q1UO2Q2`Q1HQ10Q3hf>O3pB1000Q1Rf>Q1UO2S4FQ10Q1Qf?Q1UO2Q10Q2^f@Q2@O2Q3kQ1HQ10fAQ2=Q1NQ2@Q1RfAQ2@O2O2Q3oO2O3pB1000Q2yfAQ2@O2Q3nQ11Q12Q13Q3sO2Q15Q3sQ2@O2O2pB1000Q30fBQ2@O2Q3rQ11Q15Q2@Q1QfCQ2@O2S4GO2Q12Q4GQ13O2O2pB1000Q35fCQ2@O2Q3jQ1HQ10Q3{Q13O3pB1000Q39fDQ2@O2Q3jQ1HQ10Q3|fEO3pB1000Q1RfEQ2@O2Q10Q1QfFQ2@O2Q10Q3[Q3\Q3]Q3^Q3_Q3`Q3aQ3cQ3dQ3fQ3gQ10Q3hQ10Q11Q12Q13fNO2Q15fNQ1@O2Q2afMQ12Q13fPO2S4HQ15fQQ1@O2fJf1O1Q42fLf2O1Q44fNf3O1Q44Q49Q48Q2hpB212CpB212DpB212EpB212FpB012GpB012Hf1f0O2n2011000000121000000pB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212<pB212=pB212>pB212?pB212@pB212ApB212BpB2126pB2127pB212:pB212FpB212EpB212DO3Q3Sf0O6pB2127Q1HQ10Q2iQ2=Q1NQ1UQ3TO2Q1QQ2iQ1UO2O2O3g00ojQ3SQ1Ug010MS4IQ12Q13Q3SO2Q15Q3SQ1UO2g010hf5Q2BQ4?Q4@Q3VQ3XQ2rf7Q2BO2S4JQ4CQ12Q13Q2BO2S4KQ12Q13Q1Rf9Q2BO2O2pB1000pB1000S4LQ2rf8Q1UO2S4MQ12Q13f8O2Q2pQ12Q13Q3=O2S4NpB1000pB1000S4OQ2nQ4DQ1UO2S4PQ4EQ2pQ12Q13Q1QQ1Rf;Q2@O2Q1UO2O2pB1000pB1000S4QQ2nQ3=Q1UO2S4RQ4NQ2pQ12Q13Q1QQ3bQ1UO2O2pB1000pB1000S4SQ2^f;Q1UO2S4TQ2aQ1HQ10f<Q2=Q1NQ1UQ3bO2Q3QO2O3pB1000S4UQ2yf<Q1UO2S4VQ2{Q11Q12Q13Q3eO2Q15Q3eQ1UO2O2pB1000S4WQ30f=Q1UO2S4XQ32Q11Q15Q1UQ3hO2Q12Q3hQ13O2O2pB1000S4YQ35f>Q1UO2S4ZQ2`Q1HQ10Q1Rf?Q1UO2Q13O3pB1000S4[Q39f?Q1UO2S4\Q2`Q1HQ10Q1Qf@Q1UO2S4]f@O3pB1000S4^Q1Rf@Q1UO2S4_Q10Q1QfAQ1UO2S4`Q10Q2^fBQ2@O2S4aQ3kQ1HQ10fCQ2=Q1NQ2@Q3vO2Q4GO2O3pB1000S4bQ2yfCQ2@O2S4cQ3nQ11Q12Q13Q3yO2Q15Q3yQ2@O2O2pB1000S4dQ30fDQ2@O2S4eQ3rQ11Q15Q2@Q3|O2Q12Q3|Q13O2O2pB1000S4fQ35fEQ2@O2S4gQ3jQ1HQ10Q1RfFQ2@O2S4hQ13O3pB1000S4iQ39fFQ2@O2S4jQ3jQ1HQ10Q1QfGQ2@O2fGO3pB1000S4kQ1RfGQ2@O2S4lQ10Q1QfHQ2@O2S4mQ10Q2^fIQ2BO2S4nQ2_Q1HQ10Q2BQ13O3S4oO1S4pQ1HQ10fJQ2=Q1NQ2BQ1RfJQ2BO2O2Q1QfJQ2BO2O2O3pB1000S4qQ2yfJQ2BO2S4rQ15Q13Q2BO2S4sQ11Q12Q13Q1QfKQ2BO2S4tO2Q15Q4tQ2BO2O2pB1000S4uQ30fKQ2BO2S4vQ15Q2BQ13O2S4wQ11Q15Q2BQ1QfLQ2BO2S4xO2Q12Q4xQ13O2O2pB1000S4yQ35fLQ2BO2S4zQ4oQ1HQ10Q1RfMQ2BO2Q13O3pB1000S4{Q39fMQ2BO2S4|Q4oQ1HQ10Q1QfNQ2BO2fNO3pB1000S4}Q1RfNQ2BO2S4~Q10Q1QfOQ2BO2S50Q10Q2^f?Q1UO2S51Q2aQ1HQ10f@Q2=Q1NQ1UQ4_O2Q4]O2O3pB1000S52Q2yf@Q1UO2S53Q2{Q11Q12Q13Q4`O2Q15Q4`Q1UO2O2pB1000S54Q30fAQ1UO2S55Q32Q11Q15Q1UQ1QfBQ1UO2S56O2Q12Q56Q13O2O2pB1000S57Q35fBQ1UO2S58Q2`Q1HQ10Q1RfCQ1UO2Q13O3pB1000S59Q39fCQ1UO2S5:Q2`Q1HQ10Q1QfDQ1UO2fDO3pB1000S5;Q1RfDQ1UO2S5<Q10Q1QfEQ1UO2S5=Q10Q51Q52Q53Q54Q55Q57Q58Q59Q5:Q5;Q5<Q10Q5=Q10Q11Q12Q13f^O2S5>Q15f^Q1@O2S5?Q12Q13f_O2f]Q12Q13f`O2S5@Q15faQ1@O2S5AfYf1O1Q2pQ12Q13fRO2pB1000S5Bf[f2O1Q4KQ43pB1000S5Cf]f3O1Q3WQ3}pB1000S5Df_f4O1Q2pQ12Q13fTO2pB1000S5EQ45fGf9O2Q46Q1HQ10fGf9O3S5FQ2_Q5FO1O2S5GeS5HQ5GQ45fOfAO2Q46Q1HQ10fOfAO3S5IQ2_Q5IO1O2S5JeS5KQ5JQ10Q1jQ1_O1Q1kQ1_O1Q1mQ1nQ10O1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1|Q1}Q1rO1Q1|O8Q21Q24pB2121pB2122pB2123pB0124Q10Q14Q12Q13f1O2pB1000pB1124f0fif8O2pB2125i2U3H27pB212Ui2V3H26pB212Vi2W6__sat9pB212Wi2X6__sat8pB212Xi2Y6__sat7pB212YpB212Di2Z3H25pB012Zi2[3H24pB012[f1f0O2n2011000000121000000i2\2r3pB212\i2]2q3pB212]i2^3H23pB212^i2_3H22pB212_i2`3H21pB212`i2a3H20pB212ai2b3H19pB212bi2c2r2pB212ci2d2q2pB212di2e3H18pB212ei2f3H17pB212fpB212CpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212<pB212=pB212>pB212?pB212@pB212ApB212BpB2126pB2127pB212FpB212EpB212DpB212YpB212XpB212WQ4?Q4@Q3VQ3XQ4JQ4LQ4MQ4OQ4PQ4QQ4RQ4SQ4TQ4UQ4VQ4WQ4XQ4YQ4ZQ4[Q4\Q4^Q4_Q10Q4`Q10Q4aQ4bQ4cQ4dQ4eQ4fQ4gQ4iQ4jQ4kQ4lQ10Q4mQ10Q4nQ4qQ4rQ4uQ4vQ4yQ4zQ4{Q4|Q4}Q4~Q10Q50Q10Q51Q52Q53Q54Q55Q57Q58Q59Q5:Q5;Q5<Q10Q5=Q10Q51Q52Q53Q54Q55Q57Q58Q59Q5:Q5;Q5<Q10Q5=Q10Q11Q5>Q5?Q4sf]Q5@Q5AfYf1O1Q5Bf[f2O1Q5Cf]f3O1Q5Df_f4O1Q5EQ5HQ5GQ5KQ5JQ1jQ1_O1Q1kQ1_O1Q2:Q10O1Q1nQ10O1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ3EQ1vQ10Q2BO2S5LO4Q1{O7S5MQ21Q24pB2121pB2122pB2123Q4sf0pB2125pB212UpB212VpB212WpB212XpB212YpB212DpB012ZpB012[f1f0O2n2011000000121000000pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212CpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212<pB212=pB212>pB212?pB212@pB212ApB212BpB2126pB2127pB212FpB212EpB212DpB212YpB212XpB212WS5NO4g011If5Q2BQ1UQ5NQ4?Q4@Q3VQ3XQ4JQ4LQ4MQ4OQ4PQ4QQ4RQ4SQ4TQ4UQ4VQ4WQ4XQ4YQ4ZQ4[Q4\Q4^Q4_Q10Q4`Q10Q4aQ4bQ4cQ4dQ4eQ4fQ4gQ4iQ4jQ4kQ4lQ10Q4mQ10Q4nQ4qQ4rQ4uQ4vQ4yQ4zQ4{Q4|Q4}Q4~Q10Q50Q10Q51Q52Q53Q54Q55Q57Q58Q59Q5:Q5;Q5<Q10Q5=Q10Q51Q52Q53Q54Q55Q57Q58Q59Q5:Q5;Q5<Q10Q5=Q10Q11Q5>Q5?Q15f_Q1NQ2BQ1UO2S5OO2f]Q5@Q5AfYf1O1Q5Bf[f2O1Q5Cf]f3O1Q5Df_f4O1Q5EQ5HQ5GQ5KQ5JQ10Q1jQ1_O1Q1kQ1_O1Q1mQ1nQ10O1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1zQ3EQ1vQ10Q1@O2S5PO4Q1{O7Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1zQ3EQ1~Q10Q5LQ2cO3O4Q1{O7O8Q21Q24pB2121pB2122pB2123pB0124Q10Q1AQ15f1Q5OO2pB1000pB1124f0fif7O2pB2125pB212UpB212VpB212WpB212XpB212YpB212DpB012ZpB012[f1f0O2n2011000010121000000pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212CpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212<pB212=pB212>pB212?pB212@pB212ApB212BpB2126pB2127pB212FpB212EpB212DpB212YpB212XpB212WO5O4O3Q1HQ10Q1QQ3SQ1UO2Q3SO3g0125Q1HQ10Q2=Q2=Q2=Q2wQ1NQ1UQ1QQ1Rf6Q2KO2S5QQ1UO2S5RO2S5SO2S5TQ1NQ2@Q1QQ1Rf6Q2RO2S5UQ1UO2S5VO2S5WO2S5XQ1NQ2BQ1QQ1Rf6Q2YO2S5YQ1UO2S5ZO2S5[O2S5\f6O3Q1HQ10Q2=Q2=Q2=Q2wQ1NQ1UQ1QQ1Rf6Q1SQ1TQ1NQ1IQ16Q18O1O2S5]O2S5^O2S5_Q1UO2S5`O2S5aO2S5bQ1NQ2@Q1QQ1Rf6Q1SQ1TQ1NQ1IQ1TO2S5cO2S5dO2S5eQ1UO2S5fO2S5gO2S5hQ1NQ2BQ1QQ1Rf6Q1SQ1TQ1NQ1IQ16Q1DQ18O1O1S5iO2S5jO2S5kO2S5lQ1UO2S5mO2S5nO2S5of6O3g012`Q10Q10Q1HQ10O1Q10f0i2g1xpB012gQ1HQ10O1Q10Q10g013EQ1HQ10f1f0O3O1i2h1ypB012hpB012gQ5\Q5og013cS5pQ10Q10Q10Q10Q10Q10Q2=Q10f0pB012gQ10f0pB012gQ10f0pB012gQ2=Q10Q10Q1CQ10g014IS5qQ10Q10g014lS5rQ2=f1f0O2O4O2i2i1mpB012ii2j1npB012jS5sQ5XQ5hQ5pQ10Q10Q10Q10Q10Q10Q2=Q10f0pB012gQ10f0pB012gQ10f0pB012gQ2=Q5sQ5TQ5bQ5pQ10Q10Q10Q10Q10Q10Q2=Q10f0pB012gQ10f0pB012gQ10f0pB012gQ2=Q5sQ2wQ2wQ1CQ10Q2wO2Q5SQ5aQ5pQ10Q10Q10Q10Q10Q10Q1NQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1NQ10Q10Q1CQ10Q5qQ10Q10Q5rQ1Nf1f0O2O4O2pB012ipB012jS5tQ1UQ1UQ1CQ10Q1UO2S5uQ5RQ5`Q5pQ10Q10Q10Q10Q10Q10Q1QQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1QQ10Q10Q1CQ10Q5qQ10Q10Q5rQ1Qf1f0O2O4O2pB012ipB012jS5vQ5QQ5_Q5pQ10Q10Q10Q10Q10Q10Q1RQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1RQ10Q10Q1CQ10Q5qQ10Q10Q5rQ1Rf1f0O2O4O2pB012ipB012jS5wf6f6Q1CQ10f6O2S5xQ2KQ5^Q5pQ10Q10Q10Q10Q10Q10Q1SQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1SQ10Q10Q1CQ10Q5qQ10Q10Q5rQ1Sf1f0O2O4O2pB012ipB012jS5yQ1TQ1TQ1CQ10Q1TO2S5zQ2JQ5]Q5pQ10Q10Q10Q10Q10Q10Q1NQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1NQ5tQ1IQ1IQ1CQ10Q1IO2S5{Q2IQ16Q18O1g015PS5|Q1BQ10Q10Q10Q1OQ1OQ10f0pB012gQ10f0pB012gQ1BQ1CQ10Q1Of0O1O2pB012gS5}Q1fQ1bO1Q16Q18O1Q1CQ10Q16Q18O1O2O<OBOBOBQ1UQ1UQ5uOBOBOBQ5WQ5gQ5pQ10Q10Q10Q10Q10Q10Q1NQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1NQ5tQ2@Q2@Q1CQ10Q2@O2Q5VQ5fQ5pQ10Q10Q10Q10Q10Q10Q1QQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1QQ5vQ5UQ5eQ5pQ10Q10Q10Q10Q10Q10Q1RQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1RQ5wf6f6Q5xQ2RQ5dQ5pQ10Q10Q10Q10Q10Q10Q1SQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1SQ5yQ1TQ1TQ5zQ2QQ5cQ5pQ10Q10Q10Q10Q10Q10Q1NQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1NQ5tQ1IQ1IQ5{Q2PQ1TQ5|Q1BQ10Q10Q10Q1OQ1OQ10f0pB012gQ10f0pB012gQ5}Q1gQ1TQ5zO<OBOBOBQ1UQ1UQ5uOBOBOBQ5[Q5nQ5pQ10Q10Q10Q10Q10Q10Q1NQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1NQ5tQ2BQ2BQ1CQ10Q2BO2Q5ZQ5mQ5pQ10Q10Q10Q10Q10Q10Q1QQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1QQ5vQ5YQ5lQ5pQ10Q10Q10Q10Q10Q10Q1RQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1RQ5wf6f6Q5xQ2YQ5kQ5pQ10Q10Q10Q10Q10Q10Q1SQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1SQ5yQ1TQ1TQ5zQ2XQ5jQ5pQ10Q10Q10Q10Q10Q10Q1NQ10f0pB012gQ10f0pB012gQ10f0pB012gQ1NQ5tQ1IQ1IQ5{Q2WQ5iQ5|Q1BQ10Q10Q10Q1OQ1OQ10f0pB012gQ10f0pB012gQ5}Q2CQ5iQ1CQ10Q5iO2O<OBOBOBQ1UQ1UQ5uOBOBOBf6f6Q5xO<Q2nQ5_Q1UO2Q12Q13Q5_O2Q2pQ12Q13Q1QQ1Rf8Q5^O2Q1UO2O2pB1000pB1000Q2nf7Q1UO2Q4CQ2pQ12Q13Q3PO2pB1000pB1000g00SLS5~Q1TQ5]O2Q15Q13Q1TO2S60Q12Q13Q5]O2Q15Q13Q5^O2S61pB1000pB1000Q12Q13Q1TO2S62g00T4S63g00TPS64Q1TQ5]f1O3pB0000i2k2HapB012kQ62Q63Q12Q13Q5^O2S65pB1000pB112kQ2rf:Q2BO2Q12Q13f:O2Q4KQ12Q13Q1Rf<Q2BO2O2pB1000pB1000Q2rf;Q2@O2Q12Q13f;O2Q3WQ12Q13Q1Rf=Q2@O2O2pB1000pB1000Q2rf<Q1UO2Q3?Q2pQ12Q13Q4FO2pB1000pB1000Q2rf=Q5kO2Q3RQ12Q13Q5kO2S66Q12Q13Q1Rf?Q5kO2O2pB1000pB1000Q2rf>Q5dO2Q3AQ12Q13Q5dO2S67Q12Q13Q1Rf@Q5dO2O2pB1000pB1000Q5~Q1TQ5cO2Q60Q12Q13Q5cO2Q15Q13Q5dO2S68pB1000pB1000Q62Q63Q64Q1TQ5cf1O3pB0000pB012kQ62Q63Q67pB1000pB112kQ5~Q1TQ5jO2Q60Q12Q13Q5jO2Q15Q13Q5kO2S69pB1000pB1000Q62Q63Q64Q1TQ5jf1O3pB0000pB012kQ62Q63Q66pB1000pB112kQ2nQ1RfCQ2BO2S6:Q1UO2Q12Q13Q6:O2Q2pQ12Q13Q1QQ1RfEQ2BO2Q1UO2O2pB1000pB1000Q2nQ3{Q1UO2Q12Q13Q3{O2Q2pQ12Q13Q1QQ4hQ1UO2O2pB1000pB1000Q2nQ1RfEQ1UO2S6;Q1UO2Q12Q13Q6;O2Q2pQ12Q13Q1QQ1RfGQ1UO2S6<Q1UO2O2pB1000pB1000Q2rfFQ5^O2Q12Q13fFO2Q65Q12Q13Q1RfHQ5^O2O2pB1000pB1000Q2nQ1RfGQ5kO2S6=Q1UO2Q12Q13Q6=O2Q2pQ12Q13Q1QQ1RfIQ5kO2Q1UO2O2pB1000pB1000Q2nQ1RfHQ5dO2S6>Q1UO2Q12Q13Q6>O2Q2pQ12Q13Q1QQ1RfJQ5dO2Q1UO2O2pB1000pB1000Q2^fIQ5^O2Q2_Q1HQ10Q5^Q13O3S6?O1Q1HQ10fJQ2=Q1NQ5^Q1RfJQ5^O2O2Q1QfJQ5^O2O2O3pB1000Q2yfJQ5^O2Q61Q11Q12Q13Q1QfKQ5^O2S6@O2Q15Q6@Q5^O2O2pB1000Q30fKQ5^O2Q15Q5^Q13O2Q11Q15Q5^Q1QfLQ5^O2S6AO2Q12Q6AQ13O2O2pB1000Q35fLQ5^O2Q6?Q1HQ10Q1RfMQ5^O2Q13O3pB1000Q39fMQ5^O2Q6?Q1HQ10Q1QfNQ5^O2fNO3pB1000Q1RfNQ5^O2Q10Q1QfOQ5^O2Q10Q2^fPQ5dO2Q2_Q1HQ10Q5dQ13O3S6BO1Q1HQ10fQQ2=Q1NQ5dQ1RfQQ5dO2O2Q1QfQQ5dO2O2O3pB1000Q2yfQQ5dO2Q68Q11Q12Q13Q1QfRQ5dO2S6CO2Q15Q6CQ5dO2O2pB1000Q30fRQ5dO2Q15Q5dQ13O2Q11Q15Q5dQ1QfSQ5dO2S6DO2Q12Q6DQ13O2O2pB1000Q35fSQ5dO2Q6BQ1HQ10Q1RfTQ5dO2Q13O3pB1000Q39fTQ5dO2Q6BQ1HQ10Q1QfUQ5dO2fUO3pB1000Q1RfUQ5dO2Q10Q1QfVQ5dO2Q10Q2^fWQ5kO2Q2_Q1HQ10Q5kQ13O3S6EO1Q1HQ10fXQ2=Q1NQ5kQ1RfXQ5kO2O2Q1QfXQ5kO2O2O3pB1000Q2yfXQ5kO2Q69Q11Q12Q13Q1QfYQ5kO2S6FO2Q15Q6FQ5kO2O2pB1000Q30fYQ5kO2Q15Q5kQ13O2Q11Q15Q5kQ1QfZQ5kO2S6GO2Q12Q6GQ13O2O2pB1000Q35fZQ5kO2Q6EQ1HQ10Q1Rf[Q5kO2Q13O3pB1000Q39f[Q5kO2Q6EQ1HQ10Q1Qf\Q5kO2f\O3pB1000Q1Rf\Q5kO2Q10Q1Qf]Q5kO2Q10Q2^f^Q1UO2Q2aQ1HQ10f_Q2=Q1NQ1UQ1Rf_Q1UO2O2Q1Qf_Q1UO2O2O3pB1000Q2yf_Q1UO2Q2{Q11Q12Q13Q1Qf`Q1UO2S6HO2Q15Q6HQ1UO2O2pB1000Q30f`Q1UO2Q32Q11Q15Q1UQ1QfaQ1UO2S6IO2Q12Q6IQ13O2O2pB1000Q35faQ1UO2Q2`Q1HQ10Q1RfbQ1UO2Q13O3pB1000Q39fbQ1UO2Q2`Q1HQ10Q1QfcQ1UO2fcO3pB1000Q1RfcQ1UO2Q10Q1QfdQ1UO2Q10Q2^fFQ1UO2S6JQ2aQ1HQ10fGQ2=Q1NQ1UQ6<O2Q1QfGQ1UO2O2O3pB1000S6KQ2yfGQ1UO2S6LQ2{Q11Q12Q13Q1QfHQ1UO2S6MO2Q15Q6MQ1UO2O2pB1000S6NQ30fHQ1UO2S6OQ32Q11Q15Q1UQ1QfIQ1UO2S6PO2Q12Q6PQ13O2O2pB1000S6QQ35fIQ1UO2S6RQ2`Q1HQ10Q1RfJQ1UO2Q13O3pB1000S6SQ39fJQ1UO2S6TQ2`Q1HQ10Q1QfKQ1UO2fKO3pB1000S6UQ1RfKQ1UO2S6VQ10Q1QfLQ1UO2S6WQ10Q6JQ6KQ6LQ6NQ6OQ6QQ6RQ6SQ6TQ6UQ6VQ10Q6WQ10Q6JQ6KQ6LQ6NQ6OQ6QQ6RQ6SQ6TQ6UQ6VQ10Q6WQ10Q2^fzQ2@O2Q3kQ1HQ10f{Q2=Q1NQ2@Q1Rf{Q2@O2O2Q1Qf{Q2@O2O2O3pB1000Q2yf{Q2@O2Q3nQ11Q12Q13Q1Qf|Q2@O2S6XO2Q15Q6XQ2@O2O2pB1000Q30f|Q2@O2Q3rQ11Q15Q2@Q1Qf}Q2@O2S6YO2Q12Q6YQ13O2O2pB1000Q35f}Q2@O2Q3jQ1HQ10Q1Rf~Q2@O2Q13O3pB1000Q39f~Q2@O2Q3jQ1HQ10Q1Qp+01@Q2@O2p+01@O3pB1000Q1Rp+01@Q2@O2Q10Q1Qp+01AQ2@O2Q10Q2^p+01BQ2BO2Q4pQ1HQ10p+01CQ2=Q1NQ2BQ1Rp+01CQ2BO2O2Q1Qp+01CQ2BO2O2O3pB1000Q2yp+01CQ2BO2Q4sQ11Q12Q13Q1Qp+01DQ2BO2S6ZO2Q15Q6ZQ2BO2O2pB1000Q30p+01DQ2BO2Q4wQ11Q15Q2BQ1Qp+01EQ2BO2S6[O2Q12Q6[Q13O2O2pB1000Q35p+01EQ2BO2Q4oQ1HQ10Q1Rp+01FQ2BO2Q13O3pB1000Q39p+01FQ2BO2Q4oQ1HQ10Q1Qp+01GQ2BO2p+01GO3pB1000Q1Rp+01GQ2BO2Q10Q1Qp+01HQ2BO2Q10Q2^fTQ1UO2Q2aQ1HQ10fUQ2=Q1NQ1UQ1RfUQ1UO2O2Q1QfUQ1UO2O2O3pB1000Q2yfUQ1UO2Q2{Q11Q12Q13Q1QfVQ1UO2S6\O2Q15Q6\Q1UO2O2pB1000Q30fVQ1UO2Q32Q11Q15Q1UQ1QfWQ1UO2S6]O2Q12Q6]Q13O2O2pB1000Q35fWQ1UO2Q2`Q1HQ10Q1RfXQ1UO2Q13O3pB1000Q39fXQ1UO2Q2`Q1HQ10Q1QfYQ1UO2fYO3pB1000Q1RfYQ1UO2Q10Q1QfZQ1UO2Q10Q51Q52Q53Q54Q55Q57Q58Q59Q5:Q5;Q5<Q10Q5=Q10Q51Q52Q53Q54Q55Q57Q58Q59Q5:Q5;Q5<Q10Q5=Q10Q11Q12Q13p+01^O2Q15p+01^Q1@O2Q1HQ10Q2=Q2=Q2=fiQ1NQ1UfbO2O2Q1NQ2@f[O2O2Q1NQ2BfTO2O2p+01_O3p+01]Q12Q13p+01`O2Q15p+01aQ1@O2p+01Kf1O1Q65Q12Q13p+01DO2pB1000p+01Tf2O1Q67Q12Q13f}O2pB1000p+01Vf3O1Q66Q12Q13fwO2pB1000p+01Xf4O1Q2pQ12Q13fqO2pB1000p+01Zf5O1Q3WQ12Q13fVO2pB1000p+01\f6O1Q4KQ4HpB1000p+01`f7O1Q2pQ12Q13fsO2pB1000Q45fQfCO2Q46Q1HQ10fQfCO3S6^Q2_Q6^O1O2S6_eQ6_Q45fYfKO2Q46Q1HQ10fYfKO3S6`Q2_Q6`O1O2S6aeQ6aQ45f}fSO2Q46Q1HQ10f}fSO3S6bQ2_Q6bO1O2S6ceQ6cQ45p+01Ff[O2Q46Q1HQ10p+01Ff[O3S6dQ2_Q6dO1O2S6eeQ6eQ45p+01NfxO2Q46Q1HQ10p+01NfxO3S6fQ2_Q6fO1O2S6geQ6gp-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1^Q1_Q1dQ1eQ10g00YHS6hQ10g00Z1S6iQ10Q2BO2S6jQ1aQ10Q1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ1fQ2CO1S6kO1S6lO1S6mO1O1O1S6nO1O1S6oO1S6pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6wO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1O1S78O1S79O1O1S7:O1S7;O1S7<O1S7=O1O1S7>O1S7?O1S7@O1S7AO1S7BO2S7CO3S7DQ1eQ10Q6hQ10Q6iQ10Q1@O2S7EQ1aQ10Q7?O2S7FO3Q1eQ10g0165S7GQ10g016^S7HQ10g017?S7IQ1>O1O2S7JQ1aQ10Q79O2S7KO3Q1eQ10Q6hQ10Q6iQ10Q2@O2S7LQ1aQ10Q6zO2S7MO3Q1eQ10Q7GQ10Q7HQ10Q7IQ1=O1O2S7NQ1aQ10Q6xO2S7OO3Q1eQ10Q6hQ10Q7LQ1aQ10Q6pO2S7PO3Q1eQ10Q6hQ10Q7LQ1aQ10Q6oO2S7QO3Q6hQ10Q6jQ1hO3S7RO3O3O3O3O3O3O3Q1iO2S7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q1`Q1eQ10Q7GQ10Q7JQ1aQ10Q7>O2S7TO3S7UQ1eQ10Q7MQ1eQ10Q7GQ10Q7HQ10Q7IQ18O1O2S7VQ7OO3S7WQ1eQ10Q7PQ1eQ10Q7QQ1eQ10Q7GQ10Q7NQ1aQ10Q2CO2S7XO3S7YQ7GQ10Q7HQ10Q7IQ1<O1O2S7ZQ1hO3O3O3O3O3O3O3Q1dQ1eQ10Q6hQ10Q6iQ10Q1UO2S7[Q1cO3S7\Q1eQ10Q6hQ10Q7[Q1aQ10Q1fQ7BO1S7]O2S7^O3S7_Q1eQ10Q6hQ10Q6jQ7FO3Q1eQ10Q6hQ10Q7LQ1aQ10Q6kO2S7`O3Q6hQ10Q7[Q7XO3O3O3O3O3Q1iO2O2S7aQ1^Q1_Q7aQ1^Q1_Q1dQ1eQ10Q6hQ10Q7[Q7FO3S7bQ1eQ10Q7KQ7GQ10Q7VQ1hO3S7cO3O3Q1iO2S7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q1`Q1eQ10Q1aQ10Q76O2S7eQ1eQ10Q7GQ10Q7VQ1aQ10Q74O2S7fO3S7gQ1eQ10Q7PQ1eQ10Q7QQ1eQ10Q6hQ10Q6jQ7`O3S7hQ7YO3O3O3O3O3Q1dQ1eQ10Q6hQ10Q7LQ1cO3S7iQ1eQ10Q6hQ10Q7LQ7^O3S7jQ1eQ10Q7DQ1eQ10Q6hQ10Q7[Q1aQ10Q6{O2S7kO3Q1eQ10Q7GQ10Q7ZQ1aQ10Q6yO2S7lO3Q1eQ10Q6hQ10Q7[Q1aQ10Q6tO2O3S7mQ1eQ10Q6hQ10Q7[Q1aQ10Q6sO2S7nO3Q1eQ10Q7GQ10Q7HQ10Q7IQ1?O1O2Q1aQ10Q6lO2S7oO3Q7hO3O3O3O3O3O3O3O3Q1iO2O2S7pQ1^Q1_Q7pQ1^Q1_Q7pQ1^Q1_Q7pQ1^Q1_Q7pQ1^Q1_Q7pQ1^Q1_Q7pQ1^Q1_Q7pQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7pQ1^Q1_Q7pQ1^Q1_Q7pQ1^Q1_Q7pQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q1dQ1eQ10Q6hQ10Q7[Q7CO3S7qQ1eQ10Q7MQ1eQ10Q7WQ1eQ10Q7PQ7QO3O3O3O3Q1iO2S7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7rQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7aQ1^Q1_Q7aQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q7SQ1^Q1_Q1dQ1eQ10Q6hQ10Q7[Q7TO3S7sQ1eQ10Q7GQ10Q7VQ1aQ10Q7;O2S7tO3Q7XO3O3Q1iO2S7uQ1^Q1_Q7uQ1^Q1_Q1dQ1eQ10Q7sQ1eQ10Q7tQ7GQ10Q7VQ7XO3O3O3Q1iO2S7vQ1^Q1_Q7vQ1^Q1_Q1dQ1eQ10Q7bQ1eQ10Q7GQ10Q7VQ7KO3Q1hO3O3Q1iO2S7wQ1^Q1_Q7wQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q1dQ1eQ10Q7DQ1eQ10Q6hQ10Q7LQ7lO3Q1eQ10Q6hQ10Q7LQ7OO3Q1eQ10Q6hQ10Q7LQ1aQ10Q6qO2O3Q7GQ10Q7NQ7QO3O3O3O3O3Q1iO2S7xQ1^Q1_Q7xQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q1dQ1eQ10Q6hQ10Q6iQ10Q16Q17Q17Q17Q17Q17Q17Q17Q17Q1?O1O1O1O1O1O1O1O1O1O2Q1aQ10Q7@O2S7yO3Q1eQ10Q6hQ10Q7EQ1aQ10Q7<O2O3Q1eQ10Q6hQ10Q7LQ1aQ10Q75O2S7zO3Q1eQ10Q6hQ10Q7LQ7fO3Q1eQ10Q6hQ10Q7LQ1aQ10Q6wO2O3Q1eQ10Q7GQ10Q7NQ1aQ10Q6uO2S7{O3Q6hQ10Q7EQ7XO3O3O3O3O3O3O3Q1iO2S7|Q1^Q1_Q7|Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7|Q1^Q1_Q7|Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7xQ1^Q1_Q7xQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7wQ1^Q1_Q7wQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q1dQ1eQ10Q6hQ10Q6jQ1aQ10Q7AO2S7}O3Q1eQ10Q6hQ10Q7[Q7zO3Q1eQ10Q6hQ10Q7[Q7fO3Q1eQ10Q7mQ7GQ10Q7ZQ1aQ10Q6rO2S7~O3O3O3O3O3Q1iO2S80Q1^Q1_Q80Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q80Q1^Q1_Q80Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7|Q1^Q1_Q7|Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7|Q1^Q1_Q7|Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q80Q1^Q1_Q80Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q80Q1^Q1_Q80Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q1`Q1eQ10Q7UQ1eQ10Q7eQ1eQ10Q7gQ1eQ10Q7nQ1eQ10Q7~Q7YO3O3O3O3O3Q1dQ1eQ10Q7\Q1eQ10Q7qQ1eQ10Q6hQ10Q7LQ7FO3Q6hQ10Q7[Q7`O3O3O3O3Q1iO2O2S81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7wQ1^Q1_Q7wQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q1dQ1eQ10Q6hQ10Q6jQ7yO3Q1eQ10Q1aQ10Q78O2S82Q1eQ10Q7GQ10Q7VQ1aQ10Q77O2S83O3S84Q1eQ10Q1aQ10Q6vO2Q7{O3O3O3O3Q1iO2S85Q1^Q1_Q85Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7|Q1^Q1_Q7|Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7|Q1^Q1_Q7|Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q1`Q1eQ10Q7UQ1eQ10Q82Q1eQ10Q84Q1aQ10Q1fQ1bO1O2S86O3O3O3Q1`Q1eQ10Q1cQ1eQ10Q7}Q1eQ10Q7FQ1eQ10Q7fQ7GQ10Q7VQ1aQ10Q72O2S87O3O3O3O3O3Q1`Q1eQ10Q7GQ10Q7ZQ1aQ10Q1fQ7]O1S88O2S89O3Q1eQ10Q7GQ10Q7NQ7^O3Q1eQ10Q7GQ10Q7JQ7CO3Q1eQ10Q7GQ10Q7NQ7}O3Q1eQ10Q7GQ10Q7JQ7yO3Q1eQ10Q6hQ10Q6jQ1aQ10Q73O2S8:O3Q1eQ10Q6hQ10Q7LQ1aQ10Q70O2S8;O3Q1eQ10Q6hQ10Q7[Q1aQ10Q6}O2O3Q1eQ10Q7MQ1hO3O3O3O3O3O3O3O3O3Q1`Q1eQ10Q89Q1eQ10Q6hQ10Q7[Q7}O3Q1eQ10Q7TQ1eQ10Q8:Q1eQ10Q7GQ10Q7VQ1aQ10Q71O2S8<O3Q1aQ10Q6mO2S8=O3O3O3O3O3Q1dQ1eQ10Q7RQ1eQ10Q6hQ10Q7[Q86O3Q1eQ10Q7iQ1eQ10Q1aQ10Q1fQ1fQ88O1S8>O1O2S8?Q1eQ10Q7_Q1eQ10Q1aQ10Q7=O2Q1eQ10Q8<Q1eQ10Q7GQ10Q7VQ1aQ10Q6~O2S8@O3Q8=O3O3O3O3O3O3O3O3Q1iO2O2O2O2O2Q1^Q1_Q1`Q1eQ10Q7GQ10Q7VQ7CO3Q1eQ10Q7GQ10Q7ZQ7FO3Q1eQ10Q1aQ10Q7:O2Q1eQ10Q1aQ10Q6|O2S8AQ1eQ10Q7kQ7cO3O3O3O3O3Q1`Q1cQ1`Q1eQ10Q7GQ10Q7VQ7^O3Q1eQ10Q7GQ10Q7ZQ7yO3Q1eQ10Q7TQ1eQ10Q8<Q1eQ10Q8;Q7GQ10Q7VQ7oO3O3O3O3O3O3Q1`Q1cQ1`Q1eQ10Q6hQ10Q7[Q8?O3Q1eQ10Q6hQ10Q7LQ1aQ10Q8>O2S8BO3Q1eQ10Q6hQ10Q6jQ89O3Q1eQ10Q7jQ1eQ10Q7DQ1eQ10Q7GQ10Q7JQ7zO3Q1eQ10Q7GQ10Q7NQ87O3Q1eQ10Q7GQ10Q7ZQ8@O3Q1eQ10Q7GQ10Q7VQ8AO3Q7`O3O3O3O3O3O3O3O3O3Q1`Q1eQ10Q7GQ10Q7VQ8BO3Q1eQ10Q7CQ1eQ10Q83Q1eQ10Q7eQ1aQ10Q6nO2O3O3O3O3Q1dQ1eQ10Q86Q1eQ10Q7iQ1eQ10Q6hQ10Q7[Q1hO3Q7`O3O3O3Q1iO2O2O2O2O2O2O2Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7wQ1^Q1_Q7wQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q80Q1^Q1_Q80Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q80Q1^Q1_Q80Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7|Q1^Q1_Q7|Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7|Q1^Q1_Q7|Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q80Q1^Q1_Q80Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q80Q1^Q1_Q80Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7uQ1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q7dQ1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q81Q1^Q1_Q7vQ1^Q1_Q7vQ1^Q1_Q7uQ1^Q1_Q7uQ1jQ1_O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1kQ1_O1g00_PS8CQ10Q8CQ10Q8CQ10Q8CQ10Q1lQ10f@O2f8Q1lQ10fHO2O4f4Q8CQ10Q1lQ10fDO2f<Q2:Q10O1O4O4f2Q8CQ10Q8CQ10Q1lQ10fBO2f:Q2:Q10O1O4f6Q8CQ10Q1lQ10fFO2f>Q2:Q10O1O4O4O4f1Q8CQ10Q8CQ10Q8CQ10Q1lQ10fAO2f9Q2:Q10O1O4f5Q8CQ10Q1lQ10fEO2f=Q2:Q10O1O4O4f3Q8CQ10Q8CQ10Q1lQ10fCO2f;Q2:Q10O1O4f7Q8CQ10Q1lQ10fGO2f?Q2:Q10O1O4O4O4O4Q1nQ10O1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sg017]S8DQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1yQ10Q17Q17Q1DQ18O1O1S8EO1S8FO2S8GQ2dQ1yQ10Q8EO2S8HO4Q1{O7S8IQ2bQ1pQ10O1Q1qQ1rQ1rQ1sQ8IO6O7Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ8DQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1yQ10Q17Q1EO1O2S8JQ2dQ1yQ10Q1EO2S8KO4Q1{O7S8LQ2bQ1pQ10O1Q1qQ1rQ1rQ1sQ8LO6O7Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ8DQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1yQ10Q1DQ8EO1O2S8MQ2dQ1yQ10Q1DQ19O1S8NO2S8OO4Q1{O7S8PQ2bQ1pQ10O1Q1qQ1rQ1rQ1sQ8PO6O7Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ8DQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8KQ2dQ1yQ10Q1DQ1DQ1DQ17Q18O1O1S8QO1S8RO1O2S8SO4Q1{O7S8TQ2bQ1pQ10O1Q1qQ1rQ1rQ1sQ8TO6O7Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ8DQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8OQ2dQ1yQ10Q17Q8FO1S8UO2S8VO4Q1{O7S8WQ2bQ1pQ10O1Q1qQ1rQ1rQ1sQ8WO6O7Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ3FQ1}Q1rO1g00]HS8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q8RO2S8YO4Q1{O7g018AQ1pQ10O1Q1qQ1rQ1rQ1sfJO6O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ3FQ1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q17Q8QO1S8ZO2S8[O4Q1{O7Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8[Q3EQ2cO4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ2eQ1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8KQ2dg00_nS8\Q10Q1~Q10Q2cQ8VO3Q8[O3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ3FQ1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q1:O2S8]O4Q1{O7Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8]Q3EQ2cO4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ2eQ1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8HQ2dQ8\Q10Q1~Q10Q2cQ8SO3Q8]O3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ5MQ1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q17Q8RO1O2S8^O4Q1{O7Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8^Q3EQ5LO4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ2bQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q5LQ2dQ1wO4Q1{O7O6Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1yQ10Q8QO2S8_Q2dQ8\Q10Q1~Q10Q5LQ8OO3Q8^O3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ3EQ4:O4Q1{O7Q1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q1DQ8ZO1O2S8`O4Q1{O7Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8`Q3EQ4:O4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ4;Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8_Q2dQ8\Q10Q1~Q10Q4:Q8KO3Q8`O3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ3FQ1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q19O2S8aO4Q1{O7Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8aQ3EQ2cO4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ2eQ1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8MQ2dQ8\Q10Q1~Q10Q2cQ1yQ10Q17Q8ZO1O2O3Q8aO3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ3FQ1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q1DQ18O1O2S8bO4Q1{O7Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8bQ3EQ2cO4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ2eQ1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8JQ2dQ8\Q10Q1~Q10Q2cQ1yQ10Q1DQ8NO1O2O3Q8bO3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ3FQ1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q17Q18O1O2S8cO4Q1{O7Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8cQ3EQ2cO4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ2eQ1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8GQ2dQ8\Q10Q1~Q10Q2cQ1yQ10Q17Q8NO1O2O3Q8cO3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ3FQ1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1|Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1zQ3EQ2cO4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ2eQ1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8_Q2dQ8\Q10Q1~Q10Q2cQ8HO3Q1zO3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ3Eg00^OS8dQ10Q1vQ10Q1TO2S8eg00_2S8fQ8UO1O3S8gO4Q1{O7Q1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q1DQ1:O1O2S8hO4Q1{O7Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8hQ3EQ8gO4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ2bQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8gQ2dQ1wO4Q1{O7O6Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8_Q2dQ8\Q10Q1~Q10Q8gQ8MO3Q8hO3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ3EQ8dQ10Q8eQ8fQ1;O1O3S8iO4Q1{O7Q1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q1;O2S8jO4Q1{O7Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8jQ3EQ8iO4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ2bQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8iQ2dQ1wO4Q1{O7O6Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8_Q2dQ8\Q10Q1~Q10Q8iQ8JO3Q8jO3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ3EQ8dQ10Q8eQ8fQ1:O1O3S8kO4Q1{O7Q1}Q1rO1Q8XQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ1yQ10Q1FO2S8lO4Q1{O7Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8lQ3EQ8kO4Q1{O7O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ2bQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8kQ2dQ1wO4Q1{O7O6Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8_Q2dQ8\Q10Q1~Q10Q8kQ8GO3Q8lO3O4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ8kO4Q1{O7Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ8GO4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ8iO4Q1{O7Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ8JO4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ8gO4Q1{O7Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ8MO4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ2cO4Q1{O7Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ8HO4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ4:O4Q1{O7Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ8KO4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ5LO4Q1{O7Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q1wQ1xQ8OO4Q1{O7O8Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8YQ2dQ8OO4Q1{O7Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8KQ2dQ8\Q10Q1~Q10Q2cQ8OO3Q8[O3O4Q1{O7Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8HQ2dQ8\Q10Q1~Q10Q2cQ8KO3Q8]O3O4Q1{O7Q1}Q1rO1Q1oQ1pQ10O1Q1qQ1rQ1rQ1sQ1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8_Q3EQ5PO4Q1{O7Q1}Q1rO1Q1tQ1pQ10O1Q1qQ1rQ1rQ1sQ1uQ10Q8\Q10Q8\Q10Q8\Q10Q1zQ1~Q10Q2cQ8cO3O3Q1~Q10Q4:Q8bO3O3Q1~Q10Q5LQ8aO3O3Q2dQ8_O4Q1{O7O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8Q21Q24pB2121pB2122pB2123pB0124i2l4__x2pB012li2m4__x3pB012mi2n4__x4pB012ni2o4__x5pB012oi2p4__x6pB012pi2q4__x7pB012qi2r4__x8pB012ri2s4__x9pB012si2t5__x10pB012ti2u5__x11pB012ui2v5__x12pB012vi2w5__x13pB012wi2x5__x14pB012xi2y5__x15pB012yi2z5__x16pB012zi2{5__x17pB012{i2|5__x18pB012|i2}5__x19pB012}i2~5__x20pB012~i305__x21pB0130i315__x22pB0131i325__x23pB0132i335__x24pB0133i344__p1pB0134p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q46Q1HQ10f;f5O3S8mQ8mQ2fpB1000O2Q46Q1HQ10f>f7O3S8nQ8nQ2fpB1000O2Q46Q1HQ10f>f:O3S8oQ8oQ2fpB1000O2Q46Q1HQ10f9fIO3S8pQ8pQ2fpB1000O2Q46Q1HQ10f<fKO3S8qQ8qQ2fpB1000O2Q2{Q11Q12Q13f@O2S8rfNO2pB1000Q2{Q11Q8rQ15f@Q1UO2O2pB1000S8sQ2gQ1HQ10f>Q2=Q1NQ1UfOO2fAO2O3pB1000Q8sQ2gQ1HQ10f?Q2=Q1NQ1UfPO2fAO2O3pB1000Q4sQ11Q4HQ15fPQ2BO2O2pB1000Q4oQ2fpB1000Q1HQ10f@Q2=Q1NQ2BfDO2fQO2O3pB1000Q3nQ11Q12Q13fQO2Q15fQQ2@O2O2pB1000Q4<Q1HQ10fBQ2=Q1NQ2@fDO2fRO2O3pB1000Q2{Q11Q12Q13fBO2Q15fBQ1UO2O2pB1000Q2gQ1HQ10fLQ2=Q1NQ1UfSO2fCO2O3pB1000Q2{Q11Q12Q13fCO2Q15fCQ1UO2O2pB1000Q2gQ1HQ10fOQ2=Q1NQ1UfTO2fDO2O3pB1000Q2{Q11Q12Q13fDO2Q15fDQ1UO2O2pB1000Q2gQ1HQ10fOQ2=Q1NQ1UfUO2fEO2O3pB1000Q2{Q11Q43Q15fEQ1UO2O2pB1000Q2gQ1HQ10fJQ2=Q1NQ1UfKO2fFO2O3pB1000Q15Q13Q1SQ1TQ16Q8UO1O2S8tO2Q11Q12Q13fWO2S8uQ15fWQ8tO2O2pB1000Q1HQ10Q8tQ13O3Q2fpB1000Q1HQ10fLQ2=Q1NQ8tfTO2fXO2O3pB1000Q15Q13Q1SQ1TQ16Q1;O1O2S8vO2Q11Q12Q13fXO2S8wQ15fXQ8vO2O2pB1000Q1HQ10Q8vQ13O3Q2fpB1000Q1HQ10fNQ2=Q1NQ8vfWO2fYO2O3pB1000Q15Q13Q1ZO2Q11Q12Q13fYO2Q15fYQ1ZO2O2pB1000Q1HQ10Q1ZQ13O3Q2fpB1000Q1HQ10fPQ2=Q1NQ1ZfWO2fZO2O3pB1000Q12Q13Q1ZO2Q8wpB1000Q12Q13Q8vO2Q12Q13f[O2S8xpB1000Q12Q13Q8tO2Q8xpB1000Q2pQ12Q13fUO2pB1000Q3WQ8upB1000Q4KQ12Q13fZO2pB1000Q1HQ10f\fZO3Q1HQ10fYQ2=Q1NQ1Uf[O2f\O2O3Q1HQ10fYQ2=Q1NQ1UfZO2f[O2O3Q15fYQ1@O2Q1HQ10Q2=Q2=Q2=fVQ1NQ1UfWO2O2Q1NQ2@fXO2O2Q1NQ2BfYO2O2fZO3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB112lpB112mpB112npB112opB112ppB112qpB112rpB112spB112tpB112upB112vpB112wpB112xpB112ypB112zpB112{pB112|pB112}pB112~pB1130pB1131pB1132pB1133pB1134f0Q15fAQ1UO2fIfPfVf]feflfsp+01Ap+01Hp+01Op+01Ip+01Bp+01PfAfHfWfOf^fzp+01ofdfkfrfyf1f2f3f4f5fFfMfNfTfUf[f\fbfcfifjfpfqfwfxf~p+01@p+01Fp+01Gp+01Mp+01Np+01Tp+01Uf<f;f:f9f8f7p+01ip+01jp+01kf=OopB2125i353H65pB2135i363H64pB2136i373H63pB2137i383H62pB2138i393H61pB2139i3:7__sat22pB213:i3;7__sat19pB213;i3<7__sat18pB213<i3=7__sat17pB213=i3>7__sat16pB213>i3?7__sat15pB213?pB212Yi3@3H60pB013@i3A3H59pB013Af1f0O2n2011000010121000000i3B3r10pB213Bi3C3q10pB213Ci3D3H58pB213Di3E3H57pB213Ei3F3H56pB213Fi3G3H55pB213Gi3H3H54pB213Hi3I2r9pB213Ii3J2q9pB213Ji3K3H53pB213Ki3L3H52pB213Li3M3H51pB213Mi3N3H50pB213Ni3O3H49pB213Oi3P2r8pB213Pi3Q2q8pB213Qi3R3H48pB213Ri3S3H47pB213Si3T3H46pB213Ti3U3H45pB213Ui3V3H44pB213Vi3W2r7pB213Wi3X2q7pB213Xi3Y3H43pB213Yi3Z3H42pB213Zi3[3H41pB213[i3\3H40pB213\i3]3H39pB213]i3^2r6pB213^i3_2q6pB213_i3`3H38pB213`i3a3H37pB213ai3b3H36pB213bi3c3H35pB213ci3d3H34pB213di3e2r5pB213ei3f2q5pB213fi3g3H33pB213gi3h3H32pB213hi3i3H31pB213ii3j3H30pB213ji3k3H29pB213ki3l2r4pB213li3m2q4pB213mi3n3H28pB213npB212UpB212VpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dpB212epB212fpB212CpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212<pB212=pB212>pB212?pB212@pB212ApB212BpB2126pB2127pB212EpB212DpB212YpB212XpB212Wi3o7__sat10pB213oi3p7__sat11pB213pi3q7__sat12pB213qi3r7__sat13pB213ri3s7__sat14pB213spB213?pB213>pB213=pB213<pB213;i3t7__sat20pB213ti3u7__sat21pB213upB213:i3v7__sat23pB213vO4i3w2E4pB213wi3x2E3pB213xi3y2E2pB213yi3z2E1pB213zQ1Rf2Q16Q18O1O2g018ef2O1O6Q1HQ10Q2=Q2=Q2=Q2FQ1NQ1UQ2LO2O2Q1NQ2@Q2SO2O2Q1NQ2BQ2ZO2O2f2O3eQ2Df0Q2CO1S8yO6Q2Af0Q1gO1S8zO6Q2?f0Q1fQ1bO1O1S8{O6Q2>f0Q1bO1O6g00`QQ2>Q2?Q2AQ2DO4g019FQ2>Q2?Q2AQ2DQ1WQ10Q2FQ10Q11Q14Q15f0Q1UO2O2pB0120S8|Q4IQ12Q13Q2FO2Q15Q2FQ1UO2Q10Q10Q15Q13f0O2S8}Q11Q12Q13Q1Qf2f1O2S8~O2S90Q15Q8~f1O2S91Q12Q13Q1Qf3f2O2S92O2Q2yf2f1f0O3S93f1n2001000000120000000pB0000i3{1bpB013{i3|1apB013|S94Q10Q10Q8}Q90pB1000pB113{pB113|S95f0Q2MQ1UQ11Q25Q26Q2{f2Q28Q29Q3GpB0126pB0127f1f0O2n2011000000121000000S96O3S97pB2127Q10Q10Q8}Q11Q90Q91Q15Q92f2O2Q93f0n2001000000120000000pB0000pB013{pB013|S98Q10Q10Q8}Q91pB1000pB113{pB113|S99Q97pB2127O4Q2>f0Q1bO1O6Q1WQ10Q2LQ8|Q4IQ12Q13Q2LO2Q15Q2LQ1UO2Q94Q95f0Q2TQ1UQ96O3S9:pB2127Q98Q99Q9:pB2127O4Q2?Q8{O6Q1WQ10Q2SQ8|Q4IQ12Q13Q2SO2Q15Q2SQ1UO2Q94Q95f0Q2[Q1UQ96O3S9;pB2127Q98Q99Q9;pB2127O4Q2AQ8zO6Q1WQ10Q2ZQ8|Q4IQ12Q13Q2ZO2Q15Q2ZQ1UO2Q94Q95f0Q2]Q1UQ96O3S9<pB2127Q98Q99Q9<pB2127O4Q2DQ8yO6O8O6i3}2HbpB213}i3~2HvpB013~i401vpB0140o").
Qed.

(* =========================================================================
   4.  Adler-32
   ========================================================================= *)

Definition ABASE : Z := 65521.
Definition NMAX : Z := 5552.

(** The mathematical model: reduce after every byte. *)
Fixpoint adl (bs : list Z) (s1 s2 : Z) : Z * Z :=
  match bs with
  | [] => (s1, s2)
  | b :: r => let s1' := (s1 + b) mod ABASE in
              adl r s1' ((s2 + s1') mod ABASE)
  end.

(** What the machine runs: no reduction inside a block. *)
Fixpoint adl_raw (bs : list Z) (s1 s2 : Z) : Z * Z :=
  match bs with
  | [] => (s1, s2)
  | b :: r => let s1' := s1 + b in adl_raw r s1' (s2 + s1')
  end.

Definition adler32_model (init : Z) (bs : list Z) : Z :=
  let s1 := Z.land init 65535 in
  let s2 := Z.land (Z.shiftr init 16) 65535 in
  let (a, b) := adl bs (s1 mod ABASE) (s2 mod ABASE) in
  Z.lxor (Z.shiftl b 16) a.

(** THE DEFERRAL CONGRUENCE: reducing once at the end of a block gives the
    same answer as reducing after every byte.  This is what licenses the
    NMAX blocking, and it is the only real content on the Adler side apart
    from the compiled modulo.  Proved by carrying both reductions through
    the fold. *)
Lemma adl_raw_mod : forall bs s1 s2,
  adl bs (s1 mod ABASE) (s2 mod ABASE)
  = (fst (adl_raw bs s1 s2) mod ABASE, snd (adl_raw bs s1 s2) mod ABASE).
Proof.
  induction bs as [|b bs IH]; intros s1 s2; cbn [adl adl_raw fst snd].
  - reflexivity.
  - replace ((s1 mod ABASE + b) mod ABASE) with ((s1 + b) mod ABASE)
      by (rewrite Zplus_mod_idemp_l; reflexivity).
    replace ((s2 mod ABASE + (s1 + b) mod ABASE) mod ABASE)
      with ((s2 + (s1 + b)) mod ABASE)
      by (rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r; reflexivity).
    apply IH.
Qed.

(** CANONICALITY.  Both accumulators come out reduced, which is what lets a
    CHAIN of [adler32] calls satisfy the next call's precondition: zlib's
    [len == 1] shortcut does a single conditional subtract and is therefore
    only correct on a canonical incoming adler, so canonicality is a real
    precondition of the compiled code and not a modelling convenience.
    (Without it the walk's postcondition
 is FALSE at [len = 1] for a
    non-canonical input.) *)
Lemma adl_canon : forall bs s1 s2,
  0 <= s1 < ABASE -> 0 <= s2 < ABASE ->
  0 <= fst (adl bs s1 s2) < ABASE /\ 0 <= snd (adl bs s1 s2) < ABASE.
Proof.
  induction bs as [|b bs IH]; intros s1 s2 H1 H2; cbn [adl fst snd].
  - split; assumption.
  - apply IH; apply Z.mod_pos_bound; unfold ABASE; lia.
Qed.

(* =========================================================================
   5.  The compiled modulo
   ========================================================================= *)

(** GCC turns [% 65521] into a 64-bit multiply-high, an add-shift
    correction, and a multiply-back by [65521 = (4095 << 4) + 1].  The
    constant is the one in the image at [adler32_z+0x20..0x48]:
    [0xf00e1 << 32 | 0xd2fc5cd]. *)
Definition AMAGIC : Z := 983265 * 4294967296 + 221234637.

Definition mulhu (x y : Z) : Z := (x * y) / 18446744073709551616.

(** The exact instruction sequence: [q = mulhu x M], then
    [t = q + (x - q) / 2], then [t >> 15], then [x - 65521 * that]. *)
Definition mdiv (x : Z) : Z :=
  let q := mulhu x AMAGIC in
  Z.shiftr (q + Z.shiftr (x - q) 1) 15.

Definition mrem (x : Z) : Z := x - ABASE * mdiv x.

(** The obligation the Adler walk consumes, stated here so the walk and the
    arithmetic are separable work.  Range: the deferred sums reach
    [65520 + 5552 * (65520 + 5552 * 255) < 2^34], so [2^40] is generous;
    the sequence is in fact valid for all 64-bit inputs. *)
Definition mdiv_correct_S : Prop :=
  forall x, 0 <= x < 1099511627776 -> mdiv x = x / ABASE.

Definition mrem_correct_S : Prop :=
  forall x, 0 <= x < 1099511627776 -> mrem x = x mod ABASE.

Lemma mrem_of_mdiv : mdiv_correct_S -> mrem_correct_S.
Proof.
  intros H x Hx. unfold mrem. rewrite (H x Hx).
  symmetry. apply Z.mod_eq. unfold ABASE. lia.
Qed.

(* =========================================================================
   6.  Non-vacuity probes
   ========================================================================= *)

(** The operator is not the identity and not constant, the CRC table's first
    two entries are zlib's, and the braid exponents are the binary's.
    A definition that had drifted from the image would fail here rather than
    inside a walk. *)
Lemma probe_crc_tab_0 : crc_tab 0 = 0. Proof. reflexivity. Qed.
Lemma probe_crc_tab_1 : crc_tab 1 = 1996959894. Proof. vm_compute. reflexivity. Qed.
Lemma probe_crc_tab_255 : crc_tab 255 = 755167117. Proof. vm_compute. reflexivity. Qed.
Lemma probe_braid_0_1 : braid_tab 0 1 = 1701264198. Proof. vm_compute. reflexivity. Qed.
Lemma probe_braid_3_1 : braid_tab 3 1 = 2275855171. Proof. vm_compute. reflexivity. Qed.

(** An end-to-end value: zlib's [crc32(0, "123456789", 9) = 0xcbf43926]. *)
Definition CHECK_BYTES : list Z := [49;50;51;52;53;54;55;56;57].
Lemma probe_crc32_check : crc32_model 0 CHECK_BYTES = 3421780262.
Proof. vm_compute. reflexivity. Qed.

(** and Adler's: [adler32(1, "123456789", 9) = 0x091e01de]. *)
Lemma probe_adler32_check : adler32_model 1 CHECK_BYTES = 152961502.
Proof. vm_compute. reflexivity. Qed.
