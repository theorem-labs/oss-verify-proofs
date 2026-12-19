(* SPDX-License-Identifier: MIT *)

(** * Spec.PngModel.BwStream — the deflate bit WRITER's abstraction function
      (the round-trip emit layer, with EmitSym.v and CbEmit.v).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  Depends only on
    [Spec.PngModel.Base], [Spec.PngModel.Bits], [Spec.PngModel.ZBitsOut]
    and Stdlib.

    THE MISSING DUAL.  [Spec/PngModel/ZBitsBridge.v] gives the bit
    READER an abstraction into [list bool] ([br_stream]) and proves the two
    facts that make the reader's register machine speak [Bits.v]'s language:
    buffering is a no-op ([br_stream_pullbyte]) and consuming is [skipn]
    ([br_stream_dropbits]).  The WRITER had no such function.  That is why
    no lemma anywhere in the tree relates [Trees.v] to [Huff.v]: there was
    no vocabulary in which to state one.  This file supplies it —
    [bw_stream] — and the corresponding laws for all four emitters.

    LAYERING.  This is a bridge in the same sense as [ZBitsBridge.v]: it
    imports the TRANSCRIPTION ([ZBitsOut.v]) and the declarative bit view ([Bits.v])
    and belongs to neither.  It does NOT import [Trees.v], [Huff.v] or
    [DeflateSpec.v] — the per-symbol layer is [EmitSym.v] and the seam that
    joins the two is a third file.  It also does not import [ZBitsIn.v] or
    [ZBitsBridge.v]: a writer bridge that depended on the reader's register
    machine to borrow an arithmetic lemma would be a dependency nobody can
    later remove.  See the DUPLICATION note in section 1.

    WHAT [bw_stream] IS.  A [BW] holds bytes already pushed to
    [pending_buf] plus up to sixteen bits still in the [bi_buf] register.
    The abstract stream is the concatenation, bytes first, and it is
    LSB-first throughout because that is what the binary does:
    [compress_block] in the binary emits the low
    byte of [bi_buf] before the high byte (0x41964 then 0x41984 after
    [srli 8]), and shifts each new value UP by [bi_valid] (0x4193c) so it
    occupies the next stream positions.

    THE DOMAIN BOUNDARY, and it is sharper than "bytes plus pending bits".
    [bw_out] is NOT a pure bit-writer queue.  [Deflate.putShortMSB]
    pushes two bytes into it with [bw_put_byte], HIGH BYTE
    FIRST — the opposite orientation from everything this file is about — and
    its callers are [Deflate.zlib_header] (the header and the dictionary
    adler) and [Deflate.deflate_trailer] (the trailing adler32).  So [bw_out] is a
    MIXED queue, and [bw_stream] reads every byte in it as LSB-first bit
    stream, which is right for bit-writer output and MEANINGLESS for those.
    Three consequences a consumer must respect:
      - [bw_stream] and [bw_windup_bytes] are statements about the DEFLATE
        BIT STREAM only when [bw_out] holds bit-writer output alone.  The
        equations remain true as arithmetic whatever is in the queue —
        [bytes_bits] does not care — so nothing here is unsound, but calling
        the result "the deflate bit stream" in the presence of a header would
        be a misattribution of two bytes, in the direction that hides a
        two-byte offset error.
      - the zlib header is therefore OUTSIDE this abstraction, at the head of
        the byte queue rather than in the bit stream.
      - and it is rewritten again further downstream: libpng's
        [optimize_cmf] (0x32530, [pngwutil.c:243-286]) overwrites those two
        bytes AFTER deflate produced them, with a mod-31 fixup, and
        an audit measures EIGHT distinct (CMF,FLG)
        pairs across the synth family rather than the two literals a single
        measurement suggests.  So the bytes that reach the file at offsets 0
        and 1 are neither deflate's nor this file's.  Any inverse that starts
        from the EMITTED bytes must compose with that rewrite; an inverse
        that starts from the bit writer, as this one does, must not claim
        those two bytes at all.

    THE INVARIANT IS [<= 16], NOT [< 16].
    [Trees.v:1478] ([tr_wf]'s [wf_bivalid]) carries
    [0 <= bw_valid < Buf_size], i.e. strictly less than 16.  That
    predicate is NOT closed under [bw_send_bits]: zlib's test is
    [bi_valid > Buf_size - length], so a send that lands EXACTLY on 16
    ([bi_valid = 16 - length]) takes the else-branch and leaves
    [bi_valid = 16].  It is reachable — any run of sends whose widths sum
    to 16 does it — and zlib is correct there for a reason worth writing
    down: the next send has [16 - length < 16], so it takes the flush
    branch, where [(ush)value << 16] truncates to zero inside the [ush]
    [bi_buf], so the merged value is [bi_buf] unchanged, the whole register
    is pushed out as a short, and [value >> (Buf_size - 16)] makes [value]
    the new register.  [ZBitsOut.v]'s model reproduces that exactly
    (it writes the [u16] out), so [bw_wf] below uses [<= 16] and is closed.
    [tr_wf] is STRICTLY STRONGER, so a caller holding [tr_wf] can supply
    [bw_wf] — no consumer is inconvenienced by the weakening, and
    [bw_valid_16_reachable] at the bottom exhibits the state [tr_wf]
    excludes, as a value. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Base Bits ZBitsOut.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_BwStream () := "I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream5bw_wfI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8bw_validC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8Buf_sizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_bufC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4bool00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream9bw_streamC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut<bw_send_bitsC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream6zwriteK47Corelib4Init5Logic2eq01C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K47Corelib7Numbers7BinNums8positive01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base6u16_idK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z;lt_le_transC56Stdlib6ZArith6BinInt1Z=pow_le_mono_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base3u16C47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream>lor_shiftl_addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Bits:bytes_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_outC56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3subK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut<bw_put_shortC56Stdlib6ZArith6BinInt1Z6shiftrK46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05C56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z7neq_symC56Stdlib6ZArith6BinInt1Z6lt_neqC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_transC57Corelib7BinNums6IntDef1Z3powC57Corelib7BinNums6IntDef1Z3addC47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z9pow_add_rC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses=eq_TransitiveC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC46Stdlib;setoid_ring>Algebra_syntax8equalityC46Stdlib;setoid_ring6Ncring;eq_notationC57Corelib7BinNums6PosDef3Pos3mulC56Stdlib6ZArith6BinInt1Z3oppC46Stdlib;setoid_ring>Ncring_initial4ZopsC47Corelib7Classes9Morphisms:respectfulC46Stdlib;setoid_ring6Ncring>ring_plus_compC46Stdlib;setoid_ring>Ncring_initial2ZrC47Corelib7Classes9Morphisms?eq_proper_proxyC46Stdlib;setoid_ring6Ncring>ring_mult_compI47Corelib4Init9Datatypes4prod00I46Stdlib;setoid_ring<Ring_polynom5PExpr00C46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK46Stdlib;setoid_ring<Ring_polynom5PExpr05K46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr07K47Corelib4Init5Logic4True01C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremI46Stdlib;setoid_ring<Ring_polynom3Mon00I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring<Ring_polynom:norm_substK46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz03K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega5Tauto8GFormula01K46Stdlib;setoid_ring<Ring_polynom5PExpr06K46Stdlib;setoid_ring<Ring_polynom5PExpr03C56Stdlib6ZArith6BinInt1Z9div_smallC56Stdlib6ZArith6BinInt1Z9div_add_lK46Stdlib9micromega5Tauto8GFormula07I47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base2u8C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream<zwrite_splitK46Stdlib9micromega5Tauto8GFormula05C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream:zwrite_cutC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream@bytes_bits_shortC57Corelib7BinNums6IntDef1Z6shiftrC57Corelib7BinNums6IntDef1Z3subC56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC46Stdlib5Lists4List9app_assocC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Bits>bytes_bits_appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut@bw_put_short_out".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Bit arithmetic over [Bits.write_bits]

    DUPLICATION, declared rather than hidden — AND PREFIXED, WHICH IS NOT
    COSMETIC.  [bw_write_bits_split] below is the same statement as
    [ZBitsBridge.v]'s [write_bits_split], and [bw_land_shiftl_disj] is
    [Common/ZChecksum.v]'s [land_shiftl_disj].  Giving them the
    SAME names as the originals was a defect: a duplicate is a
    judgement call, but a RIVAL NAME is a collision, and the rule is
    that collisions are resolved by rename before either version is added (a
    duplicate under a distinct name composes; two live definitions competing
    for one name make the next reader's [Locate] ambiguous and invite an
    import-order accident of exactly the kind seen for the two
    [Code] records).  Neither original is imported:
    [ZBitsBridge] would drag in the reader's register machine, and NO file
    in [Spec/PngModel] imports [Common] (checked: zero occurrences), so
    being the first would silently widen this layer's dependency footprint.
    Both facts are about [Bits.write_bits] and [Z], not about either
    machine, and they BELONG in [Bits.v]; the recommendation is
    to move them there and have all three consumers cite
    one copy.  Until then this comment is the pointer. *)

Lemma write_bits_zero : forall n, write_bits n 0 = repeat false n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  cbn [write_bits repeat]. rewrite Z.div_0_l by lia. now rewrite IH.
Qed.

Lemma bw_write_bits_split :
  forall n m v w,
    0 <= v < 2 ^ Z.of_nat n ->
    write_bits (n + m) (v + w * 2 ^ Z.of_nat n) = write_bits n v ++ write_bits m w.
Proof.
  induction n as [|n IH]; intros m v w [Hlo Hhi].
  - cbn [Nat.add write_bits app] in *.
    assert (v = 0) by (cbn in Hhi; lia). subst v.
    now rewrite Z.mul_1_r, Z.add_0_l.
  - assert (Hp : 0 < 2 ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
    assert (He : 2 ^ Z.of_nat (S n) = 2 * 2 ^ Z.of_nat n).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. }
    rewrite He in *.
    cbn [Nat.add write_bits app].
    replace (v + w * (2 * 2 ^ Z.of_nat n))
      with (v + (w * 2 ^ Z.of_nat n) * 2) by ring.
    f_equal.
    + rewrite (Z.mul_comm (w * 2 ^ Z.of_nat n) 2). apply Z.odd_add_mul_2.
    + rewrite Z.div_add by lia.
      apply IH. split; [apply Z.div_pos; lia|].
      apply Z.div_lt_upper_bound; lia.
Qed.

(** [write_bits n] reads only bits [0..n-1], so reducing its argument mod
    [2^n] changes nothing.  Proved through [Bits.write_bits_testbit] rather
    than by induction, because that is the lemma that says exactly this. *)
Lemma write_bits_mod : forall n v,
  write_bits n (v mod 2 ^ Z.of_nat n) = write_bits n v.
Proof.
  intros n v. rewrite !write_bits_testbit.
  apply map_ext_in. intros i Hi.
  apply in_seq in Hi.
  apply Z.mod_pow2_bits_low. lia.
Qed.

(** No sign hypothesis: [Z]'s division is Euclidean, so
    [v = 2^k * (v/2^k) + v mod 2^k] holds for negative [v] too, and only the
    LOW piece needs a range (it is a [mod], so it has one).  That matters —
    [bw_put_short] is applied to values this file must not assume about. *)
(** [write_bits n] is determined by bits [0..n-1] of its argument.  The
    extensionality principle behind every [u8]/[u16] cast below: a cast
    changes only bits this width never reads. *)
Lemma write_bits_ext : forall n v w,
  (forall i, (i < n)%nat -> Z.testbit v (Z.of_nat i) = Z.testbit w (Z.of_nat i)) ->
  write_bits n v = write_bits n w.
Proof.
  intros n v w H. rewrite !write_bits_testbit.
  apply map_ext_in. intros i Hi. apply in_seq in Hi. apply H. lia.
Qed.

Lemma write_bits_cut : forall k n v,
  (k <= n)%nat ->
  write_bits n v
  = write_bits k (v mod 2 ^ Z.of_nat k) ++ write_bits (n - k) (v / 2 ^ Z.of_nat k).
Proof.
  intros k n v Hk.
  assert (Hp : 0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
  rewrite <- bw_write_bits_split by (apply Z.mod_pos_bound; lia).
  replace (k + (n - k))%nat with n by lia.
  f_equal. rewrite Z.mul_comm, Z.add_comm. apply Z.div_mod. lia.
Qed.

Lemma bw_land_shiftl_disj : forall x y k,
  0 <= x < 2 ^ k -> 0 <= k -> 0 <= y -> Z.land x (Z.shiftl y k) = 0.
Proof.
  intros x y k Hx Hk Hy. apply Z.bits_inj'. intros m Hm.
  rewrite Z.land_spec, Z.bits_0, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec m k) as [Hlt|Hge].
  - rewrite (Z.testbit_neg_r y (m - k)) by lia. apply Bool.andb_false_r.
  - replace (Z.testbit x m) with false; [reflexivity|].
    symmetry. apply Z.testbit_false; [lia|].
    rewrite Z.div_small; [reflexivity|].
    split; [lia|].
    eapply Z.lt_le_trans; [apply Hx|]. apply Z.pow_le_mono_r; lia.
Qed.

(** zlib's [|=] is an ADD, because the retained bits sit strictly below the
    incoming ones.  This is the only place the bit-level [lor] appears. *)
Lemma lor_shiftl_add : forall x y k,
  0 <= x < 2 ^ k -> 0 <= k -> 0 <= y ->
  Z.lor x (Z.shiftl y k) = x + y * 2 ^ k.
Proof.
  intros x y k Hx Hk Hy.
  assert (Hd := bw_land_shiftl_disj x y k Hx Hk Hy).
  rewrite <- Z.lxor_lor by exact Hd.
  rewrite <- Z.add_nocarry_lxor by exact Hd.
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

(** ** 2. Widths as [Z]

    [bw_valid] is a [Z] and [write_bits] takes a [nat]; [zwrite] keeps the
    conversion in one place instead of scattering [Z.to_nat] through every
    statement below. *)

Definition zwrite (n v : Z) : list bool := write_bits (Z.to_nat n) v.

Lemma zwrite_0 : forall v, zwrite 0 v = [].
Proof. reflexivity. Qed.

Lemma zwrite_length : forall n v, 0 <= n -> Z.of_nat (length (zwrite n v)) = n.
Proof. intros n v Hn. unfold zwrite. rewrite write_bits_length. lia. Qed.

Lemma zwrite_mod : forall n v, 0 <= n -> zwrite n (v mod 2 ^ n) = zwrite n v.
Proof.
  intros n v Hn. unfold zwrite.
  rewrite <- (write_bits_mod (Z.to_nat n) v).
  replace (2 ^ Z.of_nat (Z.to_nat n)) with (2 ^ n) by (f_equal; lia).
  reflexivity.
Qed.

Lemma zwrite_split : forall n m v w,
  0 <= n -> 0 <= m -> 0 <= v < 2 ^ n ->
  zwrite (n + m) (v + w * 2 ^ n) = zwrite n v ++ zwrite m w.
Proof.
  intros n m v w Hn Hm Hv. unfold zwrite.
  replace (Z.to_nat (n + m)) with (Z.to_nat n + Z.to_nat m)%nat by lia.
  replace (2 ^ n) with (2 ^ Z.of_nat (Z.to_nat n)) by (f_equal; lia).
  apply bw_write_bits_split.
  replace (Z.of_nat (Z.to_nat n)) with n by lia. exact Hv.
Qed.

Lemma zwrite_cut : forall k n v,
  0 <= k <= n ->
  zwrite n v = zwrite k (v mod 2 ^ k) ++ zwrite (n - k) (v / 2 ^ k).
Proof.
  intros k n v [Hk Hkn]. unfold zwrite.
  replace (Z.to_nat (n - k)) with (Z.to_nat n - Z.to_nat k)%nat by lia.
  rewrite (write_bits_cut (Z.to_nat k) (Z.to_nat n) v) by lia.
  replace (Z.of_nat (Z.to_nat k)) with k by lia. reflexivity.
Qed.

Lemma zwrite_zero : forall n, 0 <= n -> zwrite n 0 = repeat false (Z.to_nat n).
Proof. intros n Hn. unfold zwrite. apply write_bits_zero. Qed.

Lemma byte_bits_zwrite : forall v, byte_bits (u8 v) = zwrite 8 v.
Proof.
  intro v. unfold zwrite; cbn [Z.to_nat].
  rewrite byte_bits_u8. apply byte_bits_write_bits.
Qed.

(** The two bytes [put_short] pushes ARE the low sixteen bits of its
    argument, in LSB-first stream order.  Proved once and used at all four
    sites that emit a short ([put_short] itself, [send_bits]'s flush branch,
    [bi_flush] at a full register, [bi_windup] above eight bits) — the
    high-byte cast is where a bit-order defect would hide, so it is
    discharged in exactly one place. *)
Lemma bytes_bits_short : forall X,
  bytes_bits [u8 X; u8 (Z.shiftr (u16 X) 8)] = zwrite 16 X.
Proof.
  intro X. cbn [bytes_bits flat_map]. rewrite app_nil_r.
  rewrite (zwrite_cut 8 16 X) by lia.
  unfold zwrite; cbn [Z.to_nat].
  replace (Z.to_nat (16 - 8)) with 8%nat by lia.
  f_equal.
  - rewrite byte_bits_u8, byte_bits_write_bits.
    change (2 ^ 8) with (2 ^ Z.of_nat 8). now rewrite write_bits_mod.
  - rewrite byte_bits_u8, byte_bits_write_bits.
    apply write_bits_ext. intros i Hi.
    rewrite Z.shiftr_spec by lia.
    unfold u16. change 65536 with (2 ^ 16).
    rewrite Z.mod_pow2_bits_low by lia.
    rewrite <- Z.shiftr_div_pow2 by lia.
    rewrite Z.shiftr_spec by lia. reflexivity.
Qed.

(** ** 3. The abstraction function *)

Definition bw_stream (b : BW) : list bool :=
  bytes_bits (bw_out b) ++ zwrite (bw_valid b) (bw_buf b).

(** The closed invariant.  See the header: [<= Buf_size], not [<], and
    [Trees.tr_wf] is strictly stronger so it implies this. *)
Definition bw_wf (b : BW) : Prop :=
  0 <= bw_valid b <= Buf_size /\ 0 <= bw_buf b < 2 ^ bw_valid b.

Lemma bw_wf_init : bw_wf bw_init.
Proof.
  assert (HB : Buf_size = 16) by reflexivity.
  unfold bw_wf, bw_init; cbn. lia.
Qed.

Lemma bw_stream_init : bw_stream bw_init = [].
Proof. reflexivity. Qed.

(** ** 4. The two byte pushes

    [put_byte] appends to the byte QUEUE, so it inserts its bits BELOW the
    ones still pending in the register — it is a stream append only when
    the register is empty.  Stating it without that hypothesis would be
    wrong, and this is the shape of mistake the whole file exists to make
    impossible to write. *)

Lemma bw_put_byte_stream : forall v b,
  bw_valid b = 0 ->
  bw_stream (bw_put_byte v b) = bw_stream b ++ zwrite 8 v.
Proof.
  intros v b Hv. unfold bw_stream, bw_put_byte; cbn [bw_out bw_buf bw_valid].
  rewrite Hv, bytes_bits_app, !zwrite_0, !app_nil_r.
  cbn [bytes_bits flat_map]. rewrite app_nil_r.
  unfold zwrite. rewrite <- byte_bits_write_bits, byte_bits_u8. reflexivity.
Qed.

Lemma bw_put_short_stream : forall w b,
  bw_valid b = 0 ->
  bw_stream (bw_put_short w b) = bw_stream b ++ zwrite 16 w.
Proof.
  intros w b Hv. unfold bw_stream.
  rewrite bw_put_short_out, bytes_bits_app, bytes_bits_short.
  cbn [bw_put_short bw_put_byte bw_buf bw_valid].
  rewrite Hv, !zwrite_0, !app_nil_r. reflexivity.
Qed.

(** The unconditional half: the byte queue only ever grows at the tail, so
    the bits already handed out are never rewritten. *)
Lemma bw_out_prefix_stream : forall b,
  exists t, bw_stream b = bytes_bits (bw_out b) ++ t.
Proof. intro b. exists (zwrite (bw_valid b) (bw_buf b)). reflexivity. Qed.

(** ** 5. THE MAIN LAW: [send_bits] appends exactly its argument *)

Theorem bw_send_bits_stream : forall v n b,
  bw_wf b -> 0 <= n <= Buf_size -> 0 <= v < 2 ^ n ->
  bw_stream (bw_send_bits v n b) = bw_stream b ++ zwrite n v
  /\ bw_wf (bw_send_bits v n b).
Proof.
  ltac2:(KReplay.run1 (kr_t_BwStream ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10Q10g000NS11g001jS12f0O1g003GS13Q13g003bS14g004>S15g004\S16f1O1O2Q14Q16f1O1g006<S17O2O2Q13Q14Q15g007\S18f1O1O2g009:S19Q18f1O1g009VS1:g00:3S1;g00:QS1<g00;6S1=O1O1S1>Q16f1O1O2O2O2Q13Q14Q15f3O2S1?Q14f3Q17O2O2Q13Q14Q15f5O2S1@Q19f5Q1:Q1>f4O2S1AO2O2Q13g00;[S1Bg00<5S1Cg00<US1DO1g00=5S1Eg00>VS1Ff6f5f4O3S1GO1g00@:S1HQ1DQ1Ef4O1g00@WS1If5f6O2O3O3Q12Q1GO1O2pB1000pB1000f0Q13Q14Q15Q16f3O1O2Q14Q16f3O1Q17O2O2Q13Q14Q15Q16f4O1O2Q14Q16f4O1Q17O2Q13Q14Q15Q18f5O1O2Q19Q18f5O1Q1:Q1>Q16f5O1O2O2O2Q13Q14Q15f7O2S1JQ14f7Q17O2O2Q13Q14Q15f9O2S1KQ19f9Q1:Q1>f8O2S1LO2O2Q13Q1BQ1CQ1DO1Q1EQ1Ff:f9f8O3S1MO1Q1HQ1DQ1Ef8O1Q1If9f:O2O3O3Q12Q1MO1O2pB1000pB1000pB1000f0Q14Q15Q16f6O1O2Q14Q16f7O1Q17O2Q13Q14Q15Q18f8O1O2Q19Q18f8O1Q1:Q1>Q16f8O1O2O2O2Q13Q14Q15Q18f9O1O2Q19Q18f9O1Q1:Q1>Q16f9O1O2O2Q13Q14Q15f;O2S1NQ14f;Q17O2O2Q13Q14Q15f=O2S1OQ19f=Q1:Q1>f<O2S1PO2O2Q13Q1BQ1CQ1DO1Q1EQ1Ff>f=f<O3S1QO1Q1HQ1DQ1Ef<O1Q1If=f>O2O3O3Q12Q1QO1O2pB1000pB1000f0Q14Q15Q18f;O1O2Q19Q18f<O1Q1:Q1>Q16f<O1O2O2Q13Q14Q15f>O2S1RQ14f>Q17O2O2Q13Q14Q15f?O2S1SQ14f?Q17O2Q13Q14Q15fAO2S1TQ19fAQ1:Q1>f@O2O2O2Q13Q1BQ1CQ1DO1Q1EQ1FfBfAf@O3S1UO1Q1HQ1DQ1Ef@O1Q1IfAfBO2O3O3Q12Q1UO1O2pB1000f0Q1TQ14fBQ17O2Q13Q14Q15fDO2S1VQ19fDQ1:Q1>fCO2S1WO2O2Q13Q14Q15fEO2S1XQ19fEQ1:Q1>fDO2S1YO2Q13Q1BQ1CQ1DO1Q1EQ1FfFfEfDO3S1ZO1Q1HQ1DQ1EfDO1Q1IfEfFO2O3O3Q12Q1ZO1O2f0Q14Q15fGO2Q19fHQ1:Q1>fGO2S1[O2g00B5S1\Q10Q1;Q1<Q1<Q1<Q1<Q1=O1O1S1]O1S1^O1S1_O1S1`O2Q1BQ10Q17Q1`O3g00BOS1aQ1>Q17Q1aQ1>fIO2S1bQ19Q15Q1>O2S1cQ14Q15fJO2Q19Q15Q1:Q1>fKO2O2S1dpB1000pB1000S1eQ14Q15Q1>O2S1fg00C7S1gg00CSS1hQ1>fLf1O3pB0000i202HapB0120S1iQ1fQ1gQ14Q15Q1:Q1>fLO2S1jO2pB1000pB1120S1kQ1aQ1>Q16fJO1O2S1lQ1cQ14Q15Q16fKO1O2Q19Q15Q1:Q1>Q16fLO1O2S1mO2pB1000pB1000S1nQ1fQ1gQ1hQ1>Q16fMO1f1O3pB0000pB0120S1oQ1fQ1gQ14Q15Q1:Q1>Q16fMO1O2S1pO2pB1000pB1120S1qg00D7S1rg00DWS1sO1Q1CQ1sO1g00ECS1tQ10O1g00EaS1uQ10O1g00F?S1vg00FcS1wQ10O1g00GNS1xg00GmS1yQ1yg00HMS1zg00HmS1{Q10g00IXS1|Q10Q15O2S1}g00J;S1~Q1|Q10Q1>O2S20O4g00JbS21O7S22g00KBQ1wQ10O1Q1zO2S23g00Kdf0f2Q1\Q1Dg00LVS24O2S25Q1BQ1Dg00M6f0f2O2Q24O3dg00MbQ10Q15f1O3O4S26i214__ffpB2121i228__varmappB2122i235__witpB2123Q1cf0i247__arithpB2124S27i257__sat17pB2125i267__sat18pB2126i277__sat19pB2127i287__sat20pB2128Q1ceQ1bQ1eQ1iQ1kQ1lQ1nQ1oQ1qQ10Q10Q10g00NAS28Q1sg00NaS29g00OMS2:Q10g00P6S2;Q10g00P_S2<Q10g00Q@S2=Q1=O1O2S2>g00Q^S2?Q10g00RGS2@Q2@Q2@g00RfS2AO1O1S2BO1S2CO2S2DO3Q2?Q10Q2AO2S2EO3g00SES2FO2Q1rQ1sO1O3Q1CQ1sO1g00T1S2GQ10g00TOS2HQ10f2O2S2If1Q2GQ10Q2HQ10f3O2S2Jf3Q1tQ10O1O4O4Q1uQ10O1g00TmS2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10g00UQS2LQ10Q1=O2S2Mg00V4S2NQ1|Q10Q1`O2S2OO4Q21O7S2Pg00V[S2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}g00W=S2RQ2LQ10g00WdS2SQ1<Q1=O1O1S2TO2S2UO4Q21O7S2VQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ2LQ10Q1<Q1=O1O2S2WO4Q21O7S2XQ2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ2MO4Q21O7S2YO8O8O8Q23Q26pB2121pB2122pB2123i294__x1pB0129i2:4__x2pB012:i2;4__x3pB012;Q10Q10Q10Q1BQ10f0Q1`O3Q1?Q1?Q1?pB1000pB1000pB1000pB1129pB112:pB112;f0fNQ16fMO1Q17f5f<fFO6pB2124pB2125pB2126pB2127pB2128Q14Q15Q17O2S2ZeO4Q19Q15Q10eQ1:Q1>Q17O2S2[O2Q1aQ1>Q16fIO1Q1aQ1>fJO2S2\Q1cQ14Q15fKO2Q19Q15Q1jO2pB1000pB1000S2]Q1fQ1gQ1hQ1>fMf1O3pB0000pB0120S2^Q1fQ1gQ14Q15Q1:Q1>fMO2S2_O2pB1000pB1120S2`Q1aQ1>Q16fKO1O2S2aQ1cQ14Q15Q16fLO1O2Q19Q15Q1pO2pB1000pB1000S2bQ1fQ1gQ1hQ1>Q16fNO1f1O3pB0000pB0120S2cQ1fQ1gQ14Q15Q1:Q1>Q16fNO1O2S2dO2pB1000pB1120S2eQ1aQ1>Q17O2S2fQ1cQ2ZQ19Q15Q2[O2pB1000pB1000S2gQ1fQ1gQ1hQ1>Q17f1O3pB0000pB0120S2hQ1fQ1gQ14Q15Q2[O2pB1000pB1120S2iQ27pB2125pB2126S2jpB2127pB2128i2<7__sat21pB212<i2=7__sat22pB212=Q2\Q2]Q2^Q2`Q2aQ2bQ2cQ2eQ2fQ2gQ2hQ2iQ10Q1rQ1sO1Q1CQ1sO1Q2HQ10f1O2S2kQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2YQ2QQ1yO1Q2YO8Q23Q26pB2121pB2122pB2123pB0129S2lQ10Q14Q15f0O2S2mQ14Q15f1O2S2npB1000pB1129S2of0Q16fPO1fIO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=O4Q19Q15Q1:Q1>Q16fIO1O2O2Q1aQ1>fKQ1aQ1>fKO2S2pQ1cQ14Q15fLO2Q19Q15Q2_O2pB1000pB1000S2qQ1fQ1gQ1hQ1>fNf1O3pB0000pB0120S2rQ1fQ1gQ14Q15Q1:Q1>fNO2S2sO2pB1000pB1120S2tQ1aQ1>Q16fLO1O2S2uQ1cQ14Q15Q16fMO1O2Q19Q15Q2dO2pB1000pB1000S2vQ1fQ1gQ1hQ1>Q16fOO1f1O3pB0000pB0120S2wQ1fQ1gQ14Q15Q1:Q1>Q16fOO1O2S2xO2pB1000pB1120S2yQ2jpB2127pB2128pB212<pB212=Q2pQ2qQ2rQ2tQ2uQ2vQ2wQ2yQ2fQ2gQ2hQ2iQ2lQ2of0fRf@O2pB2124pB2125pB2126pB2127pB2128pB212<pB212=O4Q1dg00XIS2zfMg00YcS2{Q14Q15fMO2S2|Q19fMQ1;Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1_O1S2}O1O1O1O1S2~O1O1O1O1O1O1O1O1S30O2Q1aQ1>fLO2S31Q1cQ2|Q19Q15Q2sO2pB1000pB1000S32Q1fQ1gQ1hQ1>fOf1O3pB0000pB0120S33Q1fQ1gQ14Q15Q1:Q1>fOO2S34O2pB1000pB1120S35Q1aQ1>Q16fMO1O2S36Q1cQ14Q15Q16fNO1O2Q19Q15Q2xO2pB1000pB1000S37Q1fQ1gQ1hQ1>Q16fPO1f1O3pB0000pB0120S38Q1fQ1gQ14Q15Q1:Q1>Q16fPO1O2S39O2pB1000pB1120S3:Q2fQ2gQ2hQ2iQ2lQ2of0fTf<O2pB2124pB2125pB2126pB2127pB2128pB212<pB212=g00Z>S3;fMQ1jQ30f4g00ZcS3<Q1>fLQ17Q31Q32Q33Q35Q36Q37Q38Q3:Q2jpB2127pB2128pB212<pB212=f9O5O5O4O2Q1BQ10g00[JS3=fMO1fMO3g00\aS3>Q10fNQ10Q1BQ10g00]?S3?Q18fMO1g00]\S3@f0Q16fMO1O2O2g00^<S3AQ18fMO1g00^YS3BfOQ1pO2O2S3CO3i2>1zpB012>g00_6Q18fLO1fNQ16fLO1Q2{Q14Q15Q18fLO1O2Q19Q18fLO1Q1mO2Q1aQ1>fMO2S3DQ1cQ14Q15fNO2Q19Q15Q34O2pB1000pB1000S3EQ1fQ1gQ1hQ1>fPf1O3pB0000pB0120S3FQ1fQ1gQ14Q15Q1:Q1>fPO2O2pB1000pB1120S3GQ1aQ1>Q16fNO1O2S3HQ1cQ14Q15Q16fOO1O2Q19Q15Q39O2pB1000pB1000S3IQ1fQ1gQ1hQ1>Q16fQO1f1O3pB0000pB0120S3JQ1fQ1gQ14Q15Q1:Q1>Q16fQO1O2O2pB1000pB1120S3KQ2fQ2gQ2hQ2iQ2lQ2of0Q18fSO1fGO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=Q3DQ3EQ3FQ3GQ3HQ3IQ3JQ3KQ2fQ2gQ2hQ2iQ10Q10Q1rQ1sO1Q1CQ1sO1Q2GQ10Q2If1Q1tQ10O1O4S3LQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2MQ1~Q2WO4Q21O7S3MQ2QQ1yO1Q3MO8Q23Q26pB2121pB2122pB2123pB0129pB012:S3NQ10Q10Q19f0f1O2S3OQ19f1f2O2pB1000pB1129pB112:S3Pf0Q1:Q1>Q16fSO1O2S3QQ18fSO1fFO3pB2124pB2125pB2126pB2127pB2128pB212<pB212=O4Q3DQ3EQ3FQ3GQ3HQ3IQ3JQ3KQ2fQ2gQ2hQ2iQ2lQ2of0Q16fSO1fLO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=Q3DQ3EQ3FQ3GQ3HQ3IQ3JQ3KQ2fQ2gQ2hQ2iQ2lQ2of0fUf=O2pB2124pB2125pB2126pB2127pB2128pB212<pB212=O6Q3=fNO1f0O6Q1BQ10Q3?Q18fLO1Q3@Q3=fNO1Q16fLO1O2O2Q3AQ18fLO1Q3BfNQ1mO2O2O3Q3>Q10Q3CQ10Q13Q1BQ1CQ1DO1Q1HQ1Dg00`\S3Rg00b:S3SQ1DQ11g00cXS3Tg00d5S3UQ17fOO2Q16fNO1O2g00dRS3VQ3Sg00enS3WQ3=f0O1fNO2O1g00gRS3XQ3=fPO1Q3UQ17Q16fNO1O2O2Q3UQ3AQ16fNO1fOO2S3YQ17O2O3Q3VQ3SfNO1Q3=f0O1Q3YO3n0100000020000S3ZO1O1Q1IQ16Q3ZO1S3[Q18Q3ZO1S3\O2O3Q1HQ1DQ1HQ1DQ3RQ3SfNO1O1Q1IQ16fNO1Q18fNO1O2O3Q1IfOfPO2O3O3Q13Q13Q14Q15Q3[O2Q14Q3[Q17O2O2Q13Q14Q15Q3\O2Q19Q3\Q1:Q1>Q3[O2O2O2O2O2pB012>Q3CQ10Q1\Q10Q3AQ18fNO1Q3BfPQ2dO2O2S3]O2Q1BQ10f0Q3]O3S3^eQ3^Q1aQ1>fPO2Q1cQ14Q15fQO2Q19Q15Q1:Q1>fRO2O2pB1000pB1000Q1fQ1gQ1hQ1>fSf1O3pB0000pB0120Q1fQ1gQ14Q15Q1:Q1>fSO2O2pB1000pB1120Q1aQ1>Q16fQO1O2Q1cQ14Q15Q16fRO1O2Q19Q15Q3QO2pB1000pB1000Q1fQ1gQ1hQ1>Q16fTO1f1O3pB0000pB0120Q1fQ1gQ14Q15Q1:Q1>Q16fTO1O2S3_O2pB1000pB1120Q2fQ2gQ2hQ2iQ10Q10Q10Q10Q10Q10Q28Q1sQ29Q2:Q10g00h2S3`Q10Q2:Q10Q2?Q10Q2@Q2@Q2@Q2@Q2CO1S3aO1S3bO1S3cO1S3dO2S3eQ2?Q10Q3bO2S3fO3S3gQ2:Q10Q3`Q10Q2?Q10Q2@Q3dO1S3hO2S3iQ2?Q10Q3cO2S3jO3Q3jO3S3kO3Q2:Q10Q3`Q10Q2:Q10Q3eQ2?Q10Q2BO2S3lO3S3mQ2EO3S3nQ2:Q10Q3`Q10Q2?Q10Q3aO2S3oQ3kO3Q2:Q10Q3`Q10Q3oQ2DO3Q2:Q10Q3`Q10Q2DQ3gO3Q3`Q10Q2?Q10Q2@Q2AO1O2S3pQ2EO3O3O3O3O3O3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q2GQ10Q2GQ10Q2HQ10f4O2S3qf2Q2HQ10f6O2S3rO4S3sf1Q2GQ10Q2HQ10f5O2S3tf3Q1tQ10O1O4S3uO4Q1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q1~Q2LQ10Q2SQ1=O1O2S3vO4Q21O7S3wQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2UQ2NQ2OO4Q21O7S3xQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2XQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2LQ10Q1<Q2SQ1=O1O1S3yO2S3zQ2RQ2UO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ3zO4Q21O7S3{Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2YQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2LQ10Q1]O2S3|Q2RQ2UO4Q21O7S3}Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ3|O4Q21O7S3~Q2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2Rg00h[S40Q10Q2Mg00i>S41Q10Q2WQ3vO3S42O3S43O4Q21O7O8S44O8O8O8O8O8O8O8S45Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;i2?4__x4pB012?i2@4__x5pB012@i2A4__x6pB012AQ10Q10Q10Q10Q10Q10Q19Q15f2O2S46Q1BQ10f5Q1`O3S47Q1?Q14f8f7O2Q1KQ1@Q14f9f:O2Q14Q15f:O2S48Q14Q15Q3Af8Q3Bf9f:O2O2S49O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112?pB112@pB112Af0fWQ17Q16fVO1Q1:Q1>Q16fVO1O2S4:fXQ18fVO1f<f>f@fDfEfJfNfOO>pB2124pB2125pB2126pB2127pB2128pB212<pB212=i2B5heq_XpB212BQ2meQ2mg00iaQ3UQ17fPO2S4;Q16fOO1O2g00jCS4<Q19Q4;Q16fOO1O2Q14Q16fOO1Q4;O2Q3TQ4;Q16fOO1O2O3Q3TQ3UQ17fQO2Q16fPO1O2Q1DQ4<Q19Q3UQ17fRO2S4=Q16fQO1O2Q14Q16fQO1Q4=O2Q13Q1BQ1CQ1DO1Q1HQ1DQ3RQ3SQ1DQ11f1Q3VQ3SQ3WQ3=f5O1fSO2O1Q3XQ3=fUO1Q3UQ17Q16fSO1O2O2Q3UQ3AQ16fSO1fTO2S4>Q17O2O3Q3VQ3SfSO1Q3=f5O1Q4>O3n0100000020000S4?O1O1Q1IQ16Q4?O1S4@Q18Q4?O1S4AO2O3Q1HQ1DQ1HQ1DQ3RQ3SfSO1O1Q1IQ16fSO1Q18fSO1O2O3Q1IfTfUO2O3O3Q13Q13Q14Q15Q4@O2Q14Q4@Q17O2O2Q13Q14Q15Q4AO2Q19Q4AQ1:Q1>Q4@O2O2O2O2O2f1Q19Q3UQ17fSO2S4BQ16fRO1O2Q1\Q10Q3AQ18fSO1Q3BfUQ3QO2O2S4CO2Q1BQ10f5Q4CO3S4DeS4EQ4DQ1aQ1>fUO2S4FQ1cQ14Q15fVO2Q19Q15Q1:Q1>fWO2O2pB1000pB1000S4GQ1fQ1gQ1hQ1>fXf1O3pB0000pB0120S4HQ1fQ1gQ14Q15Q1:Q1>fXO2S4IO2pB1000pB1120S4JQ1aQ1>Q16fVO1O2S4KQ1cQ14Q15Q16fWO1O2Q19Q15Q1:Q1>Q16fXO1O2S4LO2pB1000pB1000S4MQ1fQ1gQ1hQ1>Q16fYO1f1O3pB0000pB0120S4NQ1fQ1gQ14Q15Q1:Q1>Q16fYO1O2S4OO2pB1000pB1120S4PQ2fQ2gQ2hQ2iQ10Q10Q10Q1rQ1sO1Q1CQ1sO1Q2GQ10Q2If1Q2JO4S4QQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10g00jgS4RQ10Q2MQ3vO3Q1~Q2WO4Q21O7S4SQ2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2MQ2RQ40Q10Q2WQ3vO3O4Q21O7S4TO8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;Q10Q10Q10Q19Q3Uf0f2O2f1O2S4UQ14f1Q3Af2f3O2O2pB1000pB1129pB112:pB112;f0f\Q16f[O1Q17f8O4pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212BQ14Q17Q4>O2Q3UQ17Q16fTO1O2S4VQ10Q1\Q10Q3UQ17Q16fUO1O2S4WO2Q1BQ10f0Q4WO3S4XeQ4XQ1\Q10Q3AQ18fVO1Q3BfXQ4:O2O2S4YO2Q1BQ10f8Q4YO3S4ZeS4[Q4ZQ1aQ1>fXO2S4\Q1cQ14Q15fYO2Q19Q15Q1:Q1>fZO2S4]O2pB1000pB1000S4^Q1fQ1gQ1hQ1>f[f1O3pB0000pB0120S4_Q1fQ1gQ14Q15Q1:Q1>f[O2S4`O2pB1000pB1120S4aQ1aQ1>Q16fYO1O2S4bQ1cQ14Q15Q16fZO1O2Q19Q15Q1:Q1>Q16f[O1O2S4cO2pB1000pB1000S4dQ1fQ1gQ1hQ1>Q16f\O1f1O3pB0000pB0120S4eQ1fQ1gQ14Q15Q1:Q1>Q16f\O1O2S4fO2pB1000pB1120S4gQ2fQ2gQ2hQ2iQ10Q10Q1rQ1sO1Q1CQ1sO1Q3LQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2WQ2RQ2MO4Q21O7S4hQ2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ4RQ10Q2MQ2WO3O4Q21O7O8Q23Q26pB2121pB2122pB2123pB0129pB012:S4iQ10Q10Q14f1f0O2Q14Q15Q3Uf1f2O2S4jO2pB1000pB1129pB112:S4kf0Q16f^O1Q17fVO3pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212Bi2C5heq_dpB212CQ2meQ2mQ1aQ1>f1Q1\Q10Q3UQ17Q16fVO1O2S4lO2Q1BQ10f1Q4lO3S4meS4nQ4mQ1\Q10Q3AQ18fWO1Q3BfYQ1:Q1>Q16fWO1O2O2O2S4oO2Q1BQ10f9Q4oO3S4peS4qQ4pQ1aQ1>fYO2S4rQ1cQ14Q15fZO2Q19Q15Q4`O2pB1000pB1000S4sQ1fQ1gQ1hQ1>f\f1O3pB0000pB0120S4tQ1fQ1gQ14Q15Q1:Q1>f\O2S4uO2pB1000pB1120S4vQ1aQ1>Q16fZO1O2S4wQ1cQ14Q15Q16f[O1O2Q19Q15Q4fO2pB1000pB1000S4xQ1fQ1gQ1hQ1>Q16f]O1f1O3pB0000pB0120S4yQ1fQ1gQ14Q15Q1:Q1>Q16f]O1O2S4zO2pB1000pB1120S4{Q2jpB2127pB2128pB212<pB212=pB212BpB212CQ4nQ4mQ4qQ4pQ4rQ4sQ4tQ4vQ4wQ4xQ4yQ4{Q2fQ2gQ2hQ2iQ2lQ2of0f:f9O2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212BpB212CO4Q19Q15Q1:Q1>f1O2O2Q1\Q10Q3UQ17Q16fWO1O2S4|O2Q1BQ10f2Q4|O3S4}eQ4}Q1\Q10Q3AQ18fXO1Q3BfZQ4LO2O2S4~O2Q1BQ10f:Q4~O3S50eQ50Q1aQ1>fZO2Q1cQ14Q15f[O2Q19Q15Q4uO2pB1000pB1000Q1fQ1gQ1hQ1>f]f1O3pB0000pB0120Q1fQ1gQ14Q15Q1:Q1>f]O2S51O2pB1000pB1120Q1aQ1>Q16f[O1O2Q1cQ14Q15Q16f\O1O2Q19Q15Q4zO2pB1000pB1000Q1fQ1gQ1hQ1>Q16f^O1f1O3pB0000pB0120Q1fQ1gQ14Q15Q1:Q1>Q16f^O1O2S52O2pB1000pB1120Q2fQ2gQ2hQ2iQ1aQ1>f:O2Q1cQ1NQ19Q15Q1PO2pB1000pB1000Q1fQ1gQ1hQ1>f=f1O3pB0000pB0120Q1fQ1gQ14Q15Q1:Q1>f=O2S53O2pB1000pB1120Q10Q10Q1rQ1sO1Q1CQ1sO1Q3LQ1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q40Q10Q2MQ4RQ10Q2WQ2MO3O3Q2NQ2WO4Q21O7Q23Q26pB2121pB2122pB2123pB0129pB012:Q10Q10Q1BQ10Q3Af0Q3Uf1f0O2O2f1O3pB1129pB112:f0Q17Q16fbO1O2pB2124pB2125pB2126pB2127pB2128pB212<pB212=i2D7__sat23pB212Di2E7__sat24pB212EpB212BpB212CQ1BQ10Q3AQ16fWO1f2O2Q17O3S54eQ54g00kJfZQ1:Q1>f3O2S55g00kkQ15Q55g00lLQ15Q55f1O3O3O3Q1BQ10fZQ3AQ3BQ55g00llS56fZQ55O2O2g00mIS57fZQ55O2O2O3g00mif[Q1Af2O3Q13Q14Q15Q57f[Q1AO2S58O2Q19Q58Q1AO2O2Q13Q14Q15Q57f\Q1:Q1>f5O2S59O2S5:O2Q19Q5:Q59O2Q1BQ10Q56f]Q1:Q1>f6O2O2Q56f=Q2[O2O3f0Q14Q15Q57f^Q1:Q1>f7O2O2O2Q19Q57f_Q1LO2Q1LO2g00nPS5;Q10Q1:Q1>Q3Af9Q16f^O1O2S5<O2Q10Q1BQ10f0Q2[O3pB012>Q1\Q10Q3UQ17Q16f^O1O2S5=O2Q1BQ10f9Q5=O3S5>eS5?Q5>Q1\Q10Q3AQ18f_O1Q3BfaQ1:Q1>Q16f_O1O2S5@O2O2S5AO2Q1BQ10fAQ5AO3S5BeS5CQ5BQ1aQ1>faO2S5DQ1cQ14Q15fbO2Q19Q15Q1:Q1>fcO2O2pB1000pB1000S5EQ1fQ1gQ1hQ1>fdf1O3pB0000pB0120S5FQ1fQ1gQ14Q15Q1:Q1>fdO2O2pB1000pB1120S5GQ1aQ1>Q16fbO1O2S5HQ1cQ14Q15Q16fcO1O2Q19Q15Q1:Q1>Q16fdO1O2O2pB1000pB1000S5IQ1fQ1gQ1hQ1>Q16feO1f1O3pB0000pB0120S5JQ1fQ1gQ14Q15Q1:Q1>Q16feO1O2O2pB1000pB1120S5KQ2fQ2gQ2hQ2iQ1aQ1>fAO2S5LQ1cQ14Q15fBO2Q19Q15Q1WO2pB1000pB1000S5MQ1fQ1gQ1hQ1>fDf1O3pB0000pB0120S5NQ1fQ1gQ14Q15Q1YO2pB1000pB1120S5OQ10Q10Q10Q10Q28Q1sQ29Q2:Q10Q2;Q10Q2>Q3fO3S5PQ2EO3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q2GQ10Q2GQ10Q1tQ10O1f2Q3qO4f1Q2JO4S5QQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2MQ2NQ4RQ10Q3vQ2WO3S5RO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q40Q10Q2WQ2MO3Q2NQ3vO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2YQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q3vQ2NQ2OO4Q21O7S5SQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3{Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2XQ2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q40Q10Q2MQ2WO3S5TQ2NQ3vO4Q21O7O8O8O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;pB012?Q10Q10Q10Q10Q1BQ10f0Q3Uf2f1O2S5UO3Q1BQ10Q3Af2f1O2f3O3Q14Q15f2O2S5VQ47Q1JQ14Q15f6O2S5WQ1BQ10Q3Af6f7O2S5Xf8O3pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112?f0fjQ17Q16fiO1fDf:fAfCfQfXfbO:pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BpB212CQ1BQ10Q5<Q17O3Q1\Q10Q1>O2Q1BQ10Q1>Q1>O3S5YQ5YQ1BQ10Q3Af<Q16faO1O2Q17O3g00nlS5ZQ10g00oJS5[Q1>g00oiS5\f=Q16fbO1O2S5]O2S5^Q5^Q5[Q1>Q17O2g010HS5_Q10Q10i2F1ypB112FQ10Q10Q10pB112Ff0Q5\f>Q16fcO1O2O1i2G1fpB012GQ5[Q1>O1S5`Q5`Q1\Q10Q10pB112FQ5`O2O6Q5_Q10Q10Q5`Q5]Q17f0O6O6i2H2H0pB012Hi2I1HpB012If0O1pB212If0O1pB212IQ3BQ1:Q1>f9O2Q52O2S5ag010eS5bQ1>f9Q16f^O1Q5?Q5>Q5CQ5BQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ2fQ2gQ2hQ2iQ5LQ5MQ5NQ5OQ2lQ2of0fDfCO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BpB212CQ5?Q5>Q5CQ5BQ5DQ5EQ5FQ5GQ5HQ5IQ5JQ5KQ2fQ2gQ2hQ2iQ5LQ5MQ5NQ5OQ2lQ2of0Q16fiO1fbO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BpB212CO5O6Q1BQ10Q5aQ2[O3Q1BQ10faQ3AQ3BQ1:Q1>f:O2S5cQ56faQ5cO2S5dO2Q57faQ5cO2S5eO2S5fO3g011HQ10Q1BQ10O1g012BQ10O1Q3AQ18f`O1Q3BfbQ1:Q1>Q16f`O1O2S5gO2S5hO2Q3AQ18f`O1Q3BQ3AQ3BQ1:Q1>f;O2S5iQ56fbQ5iO2S5jO2Q57fbQ5iO2S5kO2S5lQ5gO2S5mO2S5ng0132Q10Q10Q10pB112Fg013mQ10g014ZQ10Q15Q1;Q1=O1Q3AQ10Q10Q10Q10f1Q15Q10Q10f1Q15Q1;g015Bf1f0O2S5oO1S5pQ2=Q5oO1S5qi2J2y'n0112F0003001012J1012JQ10Q10f1Q15Q5qQ5pn0112F0003001012J1012Ji2K1xi2L2x'n0112K0003001012L1012LpB012FpB012KS5rQ3Ug015cS5sQ1BQ10O1g016@S5tO9O2S5ug016iQ10Q10Q5uQ5uO4Q3Ag017PQ10Q15Q1;Q1=O1Q3AQ5rQ3UQ5sQ1BQ10O1Q5tg018;S5vO:Q18f`O1g018bS5wQ10Q18f`O1O2Q5hQ5mg019NQ10Q15Q1;Q1=O1Q3AQ5rQ3UQ5sQ1BQ10O1Q5tQ5vfbQ5lf0Q5gQ5gQ5wQ10Q5gO2O@O;Q3AQ3BQ5jQ2[O2Q3AQ18f`O1Q3BQ5kQ5gO2S5xO2S5yO2S5zQ5zQ5wQ10Q5zO2O9i2M5lemmapB012Mf6Q5;Q10Q3BQ5cQ5@O2S5{Q10Q1BQ10Q5nQ3AQ3BQ5jf0O2Q5yO2O3pB012>Q1rg01:9S5|g01:YS5}Q10O1Q5}Q10O1O2S5~O1S60Q1CQ5~O1S61Q28Q10Q18f`O1Q28Q10Q5iQ28Q10Q5jQ28Q10Q5kQ28Q10Q5gQ1rQ10O1O3O3O3O3O3Q1CQ10O1g01;CS62g01<2S63f0f1g01<aS64Q10g01=KS65Q10Q1=O2S66g01>5S67Q10Q64Q10Q67Q10Q65Q10Q1<Q1=O1O2S68Q65Q10Q2SQ1=O1O2S69O3Q65Q10Q1]O2S6:O3Q65Q10Q2TO2S6;O3O3S6<Q64Q10Q67Q10Q69Q67Q10Q68Q6;O3O3Q64Q10Q66Q67Q10Q6:Q6;O3O3O3S6=g01>_S6>Q25Q1BQ1Dg01?;Q10Q15Q1;Q1=O1Q3AQ3BQ3UQ5sg01?lS6?g01@IS6@f1O:S6AQ1CQ5|Q5|Q10g01@jO2g01ARQ10O1O2O1S6Bg01B:S6CQ10Q6?g01B`S6DQ10Q15Q1;Q1=O1Q3AQ3BQ3UQ5sQ6?Q6@Q63f0Q6<O<Q6DQ10Q15Q1;Q1=O1Q3AQ3BQ3UQ5sQ6?Q6@Q63f0Q6=O<O4i2N3lmppB212NQ24O3dO7i2O7fv_listpB212Oi2P8hyp_listpB212PQ1BQ10Q3AQ18f_O1Q3BQ5fQ5@O2O2Q3AQ3BQ5dQ5{O2Q3AQ18f_O1Q3BQ5eQ5@O2O2S6EO2O3eQ2[f0O6O2Q1BQ10fAQ3AQ3BQ5dQ2[O2Q6EO2O3S6FeQ6FQ2{Q14Q15Q5yO2S6GQ19Q5yQ2[O2S6HQ1\Q10Q3UQ17Q16f`O1O2S6IO2Q1BQ10f;Q6IO3S6JeS6KQ6JQ1\Q10Q3AQ18faO1Q3BfcQ1:Q1>Q16faO1O2S6LO2O2S6MO2Q1BQ10fCQ6MO3S6NeS6OQ6NQ1aQ1>fcO2S6PQ1cQ14Q15fdO2Q19Q15Q1:Q1>feO2O2pB1000pB1000S6QQ1fQ1gQ1hQ1>fff1O3pB0000pB0120S6RQ1fQ1gQ14Q15Q1:Q1>ffO2S6SO2pB1000pB1120S6TQ1aQ1>Q16fdO1O2S6UQ1cQ14Q15Q16feO1O2Q19Q15Q1:Q1>Q16ffO1O2O2pB1000pB1000S6VQ1fQ1gQ1hQ1>Q16fgO1f1O3pB0000pB0120S6WQ1fQ1gQ14Q15Q1:Q1>Q16fgO1O2S6XO2pB1000pB1120S6YQ2fQ2gQ2hQ2iQ1aQ1>fCO2S6ZQ1cQ1VQ19Q15Q1:Q1>fEO2O2pB1000pB1000S6[Q1fQ1gQ1hQ1>fFf1O3pB0000pB0120S6\Q1fQ1gQ14Q15Q1:Q1>fFO2S6]O2pB1000pB1120S6^Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q28Q1sQ29Q2:Q10Q3`Q10g01CMS6_Q10Q1;Q2SQ1^O1O1O2S6`Q3`Q10Q2:Q10Q2?Q10Q2@Q2@Q2@Q2@Q3hO1S6aO1S6bO1S6cO1S6dO2S6eQ2:Q10Q3eQ3oO3O3S6fQ6fO3O3Q2:Q10Q3`Q10Q6`Q3`Q10Q6fQ2:Q10Q3jQ2;Q10Q2>Q3oO3S6gO3S6hO3O3Q2:Q10Q3`Q10Q6_Q10Q1`O2S6iQ3`Q10g01D6S6jQ10g01D_S6kQ10Q2Tg01E@S6lQ10Q2<Q10Q1;Q1=O1O2Q1=Q2<Q10Q15O2S6mO4S6nO3O2S6oQ2:Q10Q3`Q10Q3fQ2?Q10Q6aO2S6pO3Q6pO3S6qO3O3Q2:Q10Q3`Q10Q6iQ3`Q10Q6oQ3lO3O3Q2:Q10Q3`Q10Q6iQ3`Q10Q6oQ2EO3O3Q2:Q10Q3`Q10Q6jQ10Q6kQ10Q2SQ1=O1Q6nO3O2S6rQ6qO3Q2:Q10Q3`Q10Q6rQ2:Q10Q2;Q10Q6kQ10Q1<Q1=O1Q6nO3Q3iO3Q2EO3O3Q2:Q10Q3`Q10Q6rQ2:Q10Q2?Q10Q2@Q6dO1O2Q2:Q10Q2;Q10Q2>Q2?Q10Q6cO2S6sO3Q2;Q10Q6kQ10Q2SQ2SQ2SQ1=O1O1S6tO1S6uQ6nO3Q2?Q10Q6bO2S6vO3O3O3O3Q2:Q10Q3`Q10Q6rQ3lO3Q2:Q10Q3`Q10Q6iQ3`Q10Q2DQ6hO3O3Q3`Q10Q3pQ6hO3O3O3O3O3O3O3O3O3O3O3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q2GQ10Q2GQ10Q2GQ10Q2GQ10Q2HQ10f<O2f<Q1tQ10O1O4f4Q1tQ10O1O4f2Q2GQ10Q2HQ10f8O2S6wf6Q2HQ10f:O2O4O4f1Q2GQ10Q2GQ10Q1tQ10O1f5Q2HQ10f9O2S6xO4f3Q2GQ10Q1tQ10O1f7Q2HQ10f;O2O4O4O4Q1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2LQ10Q2SQ3yO1O2S6yQ2NQ40Q10Q2MQ41Q10Q2LQ10Q6tO2S6zQ3vO3O3O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2LQ10Q1<Q6tO1O2S6{Q2NQ4RQ10Q2UQ3|O3S6|O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q6yQ2NQ40Q10Q41Q10Q2LQ10Q1_O2S6}Q2LQ10Q1<Q2TO1O2S6~O3Q43O3O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q41Q10Q2LQ10Q6uO2S70Q3vO3Q2NQ6~O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2XQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q6zQ2NQ40Q10Q41Q10Q70Q6}O3Q2WO3O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ6{O4Q21O7S71Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q4RQ10Q2UQ3zO3S72Q1~Q3|O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3wQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3xQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3{Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2YQ2QQ1yO1Q44O8O8O8O8O8O8O8O8O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;pB012?pB012@pB012Ai2Q4__x7pB012Qi2R4__x8pB012Ri2S4__x9pB012Si2T5__x10pB012Ti2U5__x11pB012Ui2V5__x12pB012VQ10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1BQ10f8Q3Af0Q3Bf6f2O2O2O3Q1BQ10f:Q3Uf5f4O2O3Q1BQ10f:Q3AQ3Bf=f9O2Q3Af2Q3Bf3f4O2O2O2O3Q1BQ10Q3Bf=f5O2f:O3Q1@Q1BQ10f;Q3AQ3Bf?f@O2f6O2O3Q1SQ19Q3Uf;f<O2f:O2Q19Q15f:O2Q1BQ10f=Q1`O3Q1SQ1NQ1SQ14Q15Q3Af=Q3Bf>f?O2O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112?pB112@pB112ApB112QpB112RpB112SpB112TpB112UpB112Vf0Q56fmQ6]O2S73Q6]fFfMQ2[fmflQ17Q16fkO1Q1:Q1>Q16fkO1O2S74Q57fmQ6]O2S75Q18fkO1f9f:f;f<f>fBfEfHfQfSfZf_fdOIpB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BpB212CQ6KQ6JQ6OQ6NQ6PQ6QQ6RQ6TQ6UQ6VQ6WQ6YQ2fQ2gQ2hQ2iQ6ZQ6[Q6\Q6^Q10Q10Q10Q10Q10Q10Q10Q10Q10Q28Q1sQ29Q2:Q10Q3`Q10Q6_Q10Q1;Q2~O1O2S76Q3`Q10Q2:Q10Q2;Q10Q6kQ10Q1=Q6lQ10Q2>Q1=Q6mO4O3Q3iO3Q2EO3Q6eO3O3Q2:Q10Q3`Q10Q2:Q10Q6vQ3gO3Q2:Q10Q3jQ5PO3S77O3Q2:Q10Q3`Q10Q76Q3`Q10Q6jQ10Q6kQ10Q1=Q6nO3O2S78Q2:Q10Q6pQ3iO3O3O3Q2:Q10Q3`Q10Q6iQ3`Q10Q6eQ2:Q10Q3fQ3oO3O3O3Q2:Q10Q3`Q10Q6iQ3`Q10Q6eQ2:Q10Q3fQ3lO3O3O3Q2:Q10Q3`Q10Q6iQ3`Q10Q2DQ6sO3O3Q2:Q10Q3`Q10Q3pQ77O3Q3`Q10Q6iQ3`Q10Q3pQ6sO3O3O3O3O3O3O3O3O3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q2GQ10Q2GQ10Q2GQ10Q2GQ10Q6xf7Q1tQ10O1O4f4Q1tQ10O1O4f2Q1tQ10O1O4f1Q2GQ10Q3tf3Q2GQ10Q1tQ10O1f6Q6wO4S79O4O4Q1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ20O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zg01EaQ1wQ10O1Q1xQ1yQ1yQ1zO5Q2QQ1yO1Q2XO8O8S7:Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2KQ1wQ10O1Q1xQ1yQ1yQ1zQ22Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3~Q2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q1~Q2WO4Q21O7S7;O8O8S7<Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q70Q2NQ6|O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2MQ1~Q3vO4Q21O7S7=Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2LQ10Q1^O2Q2NQ40Q10Q41Q10Q3vQ6}O3Q2MO3O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ70O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q4RQ10Q2UQ6zO3S7>Q1~Q3|O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3xQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q6zQ2RQ2UO4Q21O7S7?Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ6zO4Q21O7S7@Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3}Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3~Q2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q41Q10Q2MQ2WO3Q2RQ41Q10Q4RQ10Q3vQ1|Q10Q1;Q1=O1O2S7AO3Q2WO3O4Q21O7O8S7BO8O8O8O8O8O8O8O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;pB012?pB012@pB012ApB012QpB012RpB012SQ10Q10Q10Q10Q10Q10Q10Q10Q10Q1fQ1gQ1?pB1000pB1000S7CQ1cQ1@Q19Q15f4O2S7DpB1000pB1000S7EQ1BQ10f9Q3Uf6f5O2O3Q19f3f5O2Q1BQ10f:Q3AQ3Bf6f<O2f4O2O3Q14Q15f<O2Q19Q3Uf:f;O2f9O2Q1BQ10f;Q1`O3Q14f=f<O2Q1RQ14f=f>O2S7FQ1RQ14Q3Bf<f=O2Q3BQ3Uf>Q1;Q1=O1O2f=O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112?pB112@pB112ApB112QpB112RpB112Sf0Q73fFfmflQ17Q16fkO1Q6]Q74Q75f5f6f:f=fBfEfHfSfYfZfcfdOEpB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BpB212CQ14Q5xQ3BQ3UQ5iQ1;Q1=O1O2Q5gO2O2Q5;Q10Q3BQ1PQ6LO2S7GQ10Q1BQ10Q3BQ3UQ53Q1;Q1=O1O2Q1:Q1>Q16fbO1O2S7HO2Q3Uf0Q7HO2O3pB012>Q60Q61Q28Q10Q53Q28Q10Q7HQ1rQ10O1O3O3Q1CQ10O1Q62Q63f0f1Q67Q10g01FES7IQ10Q66g01FoQ10Q1;Q1=O1O2O3Q68O3S7JQ7IQ10Q67Q10Q66Q68O3Q68O3S7KQ6>Q25Q1BQ1DQ6AQ6BQ6CQ10Q6?Q6DQ10Q15Q1;Q1=O1Q3AQ3BQ3UQ5sQ6?Q6@Q63f0Q7JO<Q6DQ10Q15Q1;Q1=O1Q3AQ3BQ3UQ5sQ6?Q6@Q63f0Q7KO<O4pB212NQ24O3dO7pB212OpB212PQ1BQ10Q3BQ3UQ1PQ1;Q1=O1O2Q6LO2S7LQ3UQ7GQ6LO2O3eQ2[f2O6Q1BQ10Q7LQ3UQ2[Q6LO2O3Q1\Q10Q3UQ17Q16fbO1O2S7MO2Q1BQ10f=Q7MO3S7NeQ7NQ1\Q10Q3AQ18fcO1Q3BfeQ1:Q1>Q16fcO1O2O2O2S7OO2Q1BQ10fEQ7OO3S7PeQ7PQ1aQ1>feO2Q1cQ14Q15ffO2Q19Q15Q1:Q1>fgO2S7QO2pB1000pB1000Q1fQ1gQ1hQ1>fhf1O3pB0000pB0120Q1fQ1gQ14Q15Q1:Q1>fhO2O2pB1000pB1120Q1aQ1>Q16ffO1O2Q1cQ14Q15Q16fgO1O2Q19Q15Q1:Q1>Q16fhO1O2S7RO2pB1000pB1000Q1fQ1gQ1hQ1>Q16fiO1f1O3pB0000pB0120Q1fQ1gQ14Q15Q1:Q1>Q16fiO1O2O2pB1000pB1120Q2fQ2gQ2hQ2iQ1aQ1>fEO2Q1cQ14Q15fFO2Q19Q15Q1[O2pB1000pB1000Q1fQ1gQ1hQ1>fHf1O3pB0000pB0120Q1fQ1gQ14Q15Q1:Q1>fHO2S7SO2pB1000pB1120Q10Q10Q10Q10Q10Q10Q10Q10Q10Q28Q1sQ29Q2:Q10Q3eQ2:Q10Q3jQ2:Q10Q3lQ2EO3S7TO3O3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q2GQ10Q2GQ10Q3qf2Q79O4f1Q2GQ10Q3tf3Q2GQ10Q1tQ10O1f7Q6xO4O4O4Q1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q41Q10Q4RQ10Q70Q7AO3Q3vO3S7UQ2NQ4RQ10Q3|Q3vO3O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q42Q2RQ7UO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ71Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q3zQ2NQ2OO4Q21O7S7VQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7@Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7=Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2VQ2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q43Q1~Q3|O4Q21O7O8O8O8O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;pB012?pB012@pB012ApB012QpB012RpB012SQ10Q10Q10Q10Q10Q10Q10Q10Q10Q1BQ10Q3BQ3Uf8Q1;Q1=O1O2f2O2Q3Uf3f2O2S7WO3Q14Q3Bf2f3O2Q3BQ3Uf9Q1;Q1=O1O2f3O2O2Q1KQ1BQ10f8Q1`O3S7XQ48Q19f5f7O2S7YQ48Q19Q3Af7Q3Bf8f9O2O2f:O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112?pB112@pB112ApB112QpB112RpB112Sf0Q7SfHfnQ17Q16fmO1Q2[Q1:Q1>Q16fmO1O2Q57foQ7SO2Q18fmO1f;f<fGfUf\f`ffO@pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BpB212CpB212HpB212IO4Q13Q6GQ6HO2Q3>Q10Q3AQ3BQ56fcQ1PO2S7ZQ2[O2Q3AQ18faO1Q3BQ57fcQ1PO2Q6LO2O2S7[O2S7\Q10Q1BQ10Q56fdQ53O2S7]Q56f0Q2[O2O3i2W1XpB012WQ3>Q10Q3AQ7ZQ56Q7[Q2[O2S7^O2Q10Q1BQ10Q7]f0O3pB012>Q3>Q10Q15Q10Q1BQ10Q7]Q3AQ7]f0O2O3pB012>Q1\Q10Q3UQ17Q16faO1O2S7_O2Q1BQ10f<Q7_O3S7`eS7aQ7`Q1\Q10Q3AQ18fbO1Q3BfdQ7HO2O2S7bO2Q1BQ10fDQ7bO3S7ceS7dQ7cQ1aQ1>fdO2S7eQ1cQ14Q15feO2Q19Q15Q6SO2pB1000pB1000S7fQ1fQ1gQ1hQ1>fgf1O3pB0000pB0120S7gQ1fQ1gQ14Q15Q7QO2pB1000pB1120S7hQ1aQ1>Q16feO1O2S7iQ1cQ14Q15Q16ffO1O2Q19Q15Q6XO2pB1000pB1000S7jQ1fQ1gQ1hQ1>Q16fhO1f1O3pB0000pB0120S7kQ1fQ1gQ14Q15Q7RO2pB1000pB1120S7lQ2fQ2gQ2hQ2iQ1aQ1>fDO2S7mQ1cQ1XQ19Q15Q6]O2pB1000pB1000S7nQ1fQ1gQ1hQ1>fGf1O3pB0000pB0120S7oQ1fQ1gQ14Q15Q1[O2pB1000pB1120S7pQ10Q1rQ1sO1Q1CQ1sO1Q2kQ1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2MQ2NQ40Q10Q2MQ1}O3O4Q21O7Q23Q26pB2121pB2122pB2123pB0129Q10Q1BQ10f0Q3Af0Q15O2O3pB1129f0Q56fnQ1[O2O1pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BpB212CQ7^g01GYQ7[Q2[f0O3O6Q56Q7\Q2[O2g01H<Q7ZQ2[Q7[Q7aQ7`Q7dQ7cQ7eQ7fQ7gQ7hQ7iQ7jQ7kQ7lQ2fQ2gQ2hQ2iQ7mQ7nQ7oQ7pQ10Q10Q10Q10Q10Q10Q28Q1sQ29Q2:Q10Q3`Q10Q3jQ3fO3Q2:Q10Q3jQ2:Q10Q3fQ2:Q10Q3oQ2EO3O3O3O3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q2GQ10Q2GQ10Q1tQ10O1f2Q2GQ10Q1tQ10O1f4Q3rO4O4f1Q2GQ10Q2GQ10Q1tQ10O1f3Q3tO4f6Q1tQ10O1O4O4Q1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2KQ1wQ10O1Q1xQ1yQ1yQ1zQ22Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ6yO4Q21O7S7qQ2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q1~Q6{O4Q21O7O8O8Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2KQ1wQ10O1Q1xQ1yQ1yQ1zQ22Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2XQ2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q1~Q2UO4Q21O7O8O8Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q41Q10Q6{Q2UO3Q2NQ2MO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7qQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3{Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2XQ2QQ1yO1g01H_Q1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2MQ2NQ1}O4Q21O7O6O8O8O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;pB012?pB012@pB012AQ10Q10Q10Q10Q10Q10Q1cQ1@Q19Q15f7O2pB1000pB1000Q1cQ1?Q19Q15f5O2pB1000pB1000Q1BQ10Q3Bf7f4O2f2O3Q1JQ1JQ5WQ1BQ10f6Q15O3g01ICpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112?pB112@pB112Af0Q1[fGfmQ1:Q1>Q16flO1O2Q16flO1Q2[f2f6f=fFf[feO<pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BpB212CO4O6fCf1O6i2X4HlowpB212Xi2Y4HXeqpB212Yi2Z4HpowpB212Zi2[3Hr1pB012[i2\3Hr0pB012\f1f0O2n2001000000121000000pB212Ii2]3HqrpB212]i2^4HsumpB212^i2_3HpdpB212_i2`3Hd0pB212`i2a1dpB212aQ1BQ10Q56fVQ1:Q1>Q4VO2O2Q56f6Q2[O2O3Q3>Q1CQ10O1Q1HQ10Q3SfUO1Q28Q10g01I`S7rQ3=f7O1O1Q28Q10Q7rQ3XQ3=Q3=f7O1O1Q1;Q1^O1S7sO2O1Q1rQ10O1O3O3S7tO3S7uQ1CQ10O1Q13Q1BQ1CQ1DO1Q1HQ1DQ3Rf0O1Q1IQ3UQ3AQ16fVO1fWO2S7vQ17O2S7wQ3XQ3=fXO1Q4lO2S7xO2S7yO3Q1HQ1DQ1HQ1DQ3RQ3SfVO1O1S7zQ1IQ16fVO1Q18fVO1O2S7{O3Q1IfWfXO2S7|O3S7}O3Q13Q13Q14Q15Q7wO2Q14Q7wQ17O2O2S7~Q13Q14Q15Q7xO2Q19Q7xQ1:Q1>Q7wO2S80O2O2O2S81O2i2b1lpB012bQ3>Q1CQ1DO1Q1HQ1DQ3RQ3SfUO1O1S82Q3RQ7tO1S83O3S84Q1CQ1DO1Q13Q1BQ1CQ1DO1Q1HQ1Df0Q7yO3S85Q7}O3Q81O2pB012bQ5;Q1CQ1DO1Q1HQ1DQ82Q1HQ1DQ83Q1IQ3UQ3AQ16fUO1fVO2S86Q17O2S87Q3XQ3=fWO1Q4WO2S88O2S89O3S8:O3S8;Q1CQ1DO1Q13Q1BQ1CQ1DO1f0Q7}O3Q81O2pB012bQ5;Q1CQ1DO1Q1HQ1DQ82Q1HQ1DQ1IQ16fUO1Q18fUO1O2S8<Q1IfVfWO2S8=O3S8>O3S8?Q1CQ1DO1Q13Q1BQ1CQ1DO1Q1HQ1DQ7zQ1HQ1DQ3RQ28Q10Q7rQ3=f8O1O1Q28Q10Q7rQ3XQ3=Q3=f8O1O1Q7sO2O1Q1rQ10O1O3O3O1Q7yO3O3f0O3Q81O2pB012bQ2{Q1BQ1CQ1DO1Q8;Q8?O3Q13Q13Q14Q15Q87O2Q14Q87Q17O2O2S8@Q13Q14Q15Q88O2Q19Q88Q1:Q1>Q87O2S8AO2O2O2Q3>Q1CQ1DO1Q1IQ1`Q3=f7O1O2Q1CQ1DO1Q1BQ1CQ1DO1Q85Q1HQ1DQ7{Q7|O3S8BO3pB012bQ3>Q10Q56Q3=fWO1Q1:Q1>Q4WO2S8CO2S8DQ10Q1BQ1CQ1DO1Q1HQ1DQ1IQ17Q57f8Q2[O2O2S8EQ1IQ7wf0O2O3Q8BO3pB012>S8FQ3>Q10fWQ10Q1BQ1CQ1DO1Q1HQ1DQ8EQ1IQ7wQ56f0Q1:Q1>Q4lO2O2S8GO2O3Q8BO3pB012>Q3>Q10Q56f7Q2[O2S8HQ8FQ5;Q1CQ1DO1Q1IQ86f7O2S8IQ1CQ1DO1Q1BQ1CQ1DO1f0Q8BO3pB012bS8JQ3>Q1CQ1DO1Q8>Q8JQ1\Q1CQ1DO1Q8>O2Q1IQ86Q3AQ18fUO1Q3BfWQ1:Q1>Q16fUO1O2O2O2S8KO2g01K6S8LQ16fUO1fVQ18fUO1fWQ1\Q10Q8KO2Q1BQ10f7Q8KO3S8MeS8NQ8MQ1aQ1>fWO2S8OQ1cQ14Q15fXO2Q19Q15Q1:Q1>fYO2S8PO2pB1000pB1000S8QQ1fQ1gQ1hQ1>fZf1O3pB0000pB0120S8RQ1fQ1gQ14Q15Q4]O2pB1000pB1120S8SQ1aQ1>Q16fXO1O2S8TQ1cQ14Q15Q16fYO1O2Q19Q15Q1:Q1>Q16fZO1O2S8UO2pB1000pB1000S8VQ1fQ1gQ1hQ1>Q16f[O1f1O3pB0000pB0120S8WQ1fQ1gQ14Q15Q4cO2pB1000pB1120S8XQ2fQ2gQ2hQ2iQ1aQ1>Q3UQ17Q16f\O1O2O2S8YQ1cQ14Q15Q3UQ17Q16f]O1O2S8ZO2Q19Q15Q1:Q1>Q5=O2O2pB1000pB1000S8[Q1fQ1gQ1hQ1>Q3UQ17Q16f_O1O2S8\f1O3pB0000pB0120S8]Q1fQ1gQ14Q15Q1:Q1>Q8\O2S8^O2pB1000pB1120S8_Q2lQ2of0Q16f_O1fXO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ8YQ8[Q8]Q8_Q2lQ2of0f`fNO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ8YQ8[Q8]Q8_Q10Q10Q1rQ1sO1Q1CQ1sO1Q3LQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3MQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2YQ2QQ1yO1g01LZS8`Q1wQ10O1Q1xQ1yQ1yQ1zQ2YQ3MO7O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:S8aQ10Q10Q3OQ2nQ13Q5VQ19f2f3O2O2pB1000pB1000pB1129pB112:S8bf0Q5@Q18f_O1fRfSO4pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BO7O6Q1BQ1CQ1DO1Q8IQ8>O3eQ1HQ1DQ1IQ17Q57f7Q2[O2O2Q1IQ87Q8HO2O3g01M>Q17Q86f7Q8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ8YQ8[Q8]Q8_Q10Q10Q10Q28Q1sQ29Q2:Q10Q6gQ2EO3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q4QQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ4SQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2PQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ3vO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ4hQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2XQ2QQ1yO1Q8`Q1wQ10O1Q1xQ1yQ1yQ1zQ2YQ4TO7O8O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;Q10Q10Q10Q4UQ1BQ10f1Q1`O3Q14Q15f4O2S8cQ14f4f3O2Q1@Q13Q1@Q14f5Q5XO2O2pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;f0f`Q16f_O1Q17f<fGfNfWfXO8pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BO4O6Q56fWQ8CO2S8df0O6Q3=fWO1f9O6Q88g01N`Q3=fWO1Q4WQ8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ8YQ8[Q8]Q8_Q4iQ4kf0Q16f_O1Q17fWO3pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BS8eO3S8fO6Q83g01OIQ3=f7O1O1O6Q1BQ1CQ1DO1Q8:Q8>O3Q1\Q1CQ1DO1Q7zO2Q1BQ1CQ1DO1Q7zQ7zO3Q1\p-1Q1DO2S8gQ1Bp-1Q1DQ1DO3S8hQ8hQ1BQ1CQ1DO1Q3RQ3SfYO1O1S8iQ8iO3Q1BQ1CQ1DO1Q1HQ1DQ3RQ28Q10Q7rQ3=f<O1O1Q28Q10Q7rQ3XQ3=Q3=f<O1O1Q7sO2O1Q1rQ10O1O3O3O1Q1IQ3UQ3AQ16fZO1f[O2Q17O2Q3XQ3=f\O1Q3UQ17Q16fZO1O2O2O2O3Q1HQ1DQ1IQ16fZO1Q18fZO1O2Q1If[f\O2O3O3Q5ZQ1CQ1DO1Q1HQ1DQ3RQ3Sf[O1O1S8jQ1HQ1DQ3RQ28Q10Q7rQ3=f=O1O1Q28Q10Q7rg01Q1S8kQ3=Q3=f=O1O1Q7sO2O1Q1rQ10O1O3O3O1Q1Ig01QSS8lQ5\Q16f[O1f\O2Q17O2Q8kQ3=f]O1Q8lQ17Q16f[O1O2O2O2O3S8mO3S8nQ8nQ1HQ1DQ8jQ1HQ1DQ1IQ16f[O1Q18f[O1O2Q1If\f]O2O3S8oO3Q5_Q1CQ1DO1Q1CQ1DO1pB1000S8pQ1CQ1DO1Q8pf0Q1HQ1DQ3RQ28Q10Q7rQ3=f>O1O1Q28Q10Q7rQ8kQ3=Q3=f>O1O1Q7sO2O1Q1rQ10O1O3O3O1Q1IQ8lQ5\Q16f\O1f]O2S8qQ17O2Q8kQ3=f^O1Q8lQ17Q16f\O1O2O2O2O3O1pB012GQ1HQ1DQ8jO2S8rQ8rQ1\Q8pQ8rO2O6Q5_Q1CQ1DO1Q1CQ1DO1Q8rQ8mQ8of0O6O6i2c2H1pB012cpB012HpB012If0O1pB212If0O1pB212If0O1pB212IQ3>Q10Q8DQ10Q13Q7~Q13Q2mQ19f0Q80O2O2O2pB012>Q3>Q10fWQ10Q13Q7~Q13Q14Q15Q8GO2Q19Q8GQ80O2O2O2pB012>Q2{Q8@Q13Q14Q15Q8dO2S8sQ19Q8dQ8AO2S8tO2Q8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ8YQ8[Q8]Q8_Q10Q10Q10Q28Q1sQ29Q2:Q10Q3oQ7TO3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q4QQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q5RQ1~Q2MO4Q21O7S8uQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ5SQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2WQ2RQ3vO4Q21O7S8vQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2XQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2MQ2RQ3vO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2YQ2QQ1yO1Q8`Q1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ4RQ10Q5TQ3vO3S8wO4Q21O7S8xQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q8wQ2RQ3vO4Q21O7O7O8O8O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;Q10Q10Q10Q19Q5Uf0O2S8yQ1BQ10f3Q1`O3S8zQ14f3f4O2S8{Q8cQ14f4f6O2Q1@Q13Q14Q15Q3UQ5Xf8O2S8|O2Q14Q8|f8O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;f0Q17f`Q16f_O1f<fGfMfNfWfXO9pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ2{Q8sQ8tg01R2fWQ8CQ8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ8YQ8[Q8]Q8_Q2lQ2of0fafIO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ8YQ8[Q8]Q8_Q10Q10Q10Q10Q1rQ1sO1Q1CQ1sO1Q5QQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2KQ1wQ10O1Q1xQ1yQ1yQ1zQ22Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ5RO4Q21O7Q2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q1~Q2MO4Q21O7S8}O8O8Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3{Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ8vQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2XQ2QQ1yO1Q8}O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;pB012?Q10Q10Q10Q10Q1cQ14Q15Q7WO2Q46pB1000pB1000Q8cQ8{Q8cQ7DpB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112?f0f`Q17Q16f_O1Q8^f2fNfWfXO8pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BS8~O4g01RSfWQ8CQ8AQ8~Q5;Q10Q1:Q1>Q3AQ4WQ87O2S90O2Q10Q19fXf0O2pB012>Q8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ8YQ8[Q8]Q8_Q10Q10Q10Q1rQ1sO1Q1CQ1sO1Q4QQ1uQ10O1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2MQ2NQ40Q10Q4RQ10Q2WQ3vO3Q4RQ10Q40Q10Q3vQ2MO3Q2WO3O3O4Q21O7Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;Q10Q10Q10Q1BQ10f0Q3AQ4jQ3UQ3Af2f0O2f1O2O2O3pB1129pB112:pB112;f0Q16f_O1Q17f`O3pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ1BQ10fVQ90O3Q5;Q10fWQ10Q19fYQ1:Q1>f0O2O2pB012>Q4[Q4ZQ4\Q4^Q4_Q4aQ4bQ4dQ4eQ4gQ2fQ2gQ2hQ2iQ1aQ1>Q8ZO2Q1cQ14Q15Q5=O2Q19Q15Q8^O2pB1000pB1000Q1fQ1gQ1hQ1>Q6If1O3pB0000pB0120Q1fQ1gQ14Q15Q1:Q1>Q6IO2O2pB1000pB1120Q3NQ3Pf0Q1:Q1>faO2fbfIO3pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ3AQ4lQ7wO2f0O6pB212IQ3BQ8CQ8AO2Q5bQ1>Q4WQ87Q8eQ8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ8YQ8[Q8]Q8_Q10Q10Q10Q1rQ1sO1Q1CQ1sO1Q4QQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ8uQ2QQ1yO1Q8xO8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;Q10Q10Q10Q8yQ14Q15Q3UQ3Af1f2O2S91f3O2O2pB1000pB1129pB112:pB112;f0Q17f`Q16f_O1f<O4S92pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BO5O6O5O4O4Q3=fWO1f9O6Q88Q8fO6O4Q1HQ1DQ1HQ1DQ82Q8<O3Q8=O3S93g01S?S94Q1DQ82Q8<Q8=O4O6Q1HQ1DQ84Q89O3Q94Q1DQ82Q83Q89O4O6Q3RQ7uO1g01S]Q3SfUO1Q7tO2O6Q3SQ3WQ3=f7O1fUO2O1S95g01U?Q3=f7O1fUO2O6Q13Q1BQ1CQ1DO1Q1HQ1DQ3RQ3SQ3VQ95Q88Q87O3S96O1O1Q1IQ16Q96O1S97Q18Q96O1S98O2O3Q93O3Q13Q13Q14Q15Q97O2Q14Q97Q17O2O2Q13Q14Q15Q98O2Q19Q98Q1:Q1>Q97O2O2O2O2O2ei2d4HdivpB212di2e3HgepB212ei2f6HflushpB012ff0O1Q14Q16fRO1Q4BO2Q4EQ4DQ4FQ4GQ4HQ4JQ4KQ4MQ4NQ4PQ2fQ2gQ2hQ2iQ10Q10Q10Q1rQ1sO1Q1CQ1sO1Q4QQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2MQ2RQ5RO4Q21O7S99Q2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q5TQ2RQ3vO4Q21O7S9:O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;S9;Q10Q10Q10Q14f0Q5UO2S9<Q14Q91f3O2pB1000pB1129pB112:pB112;S9=f0Q17f\Q16f[O1f8O4pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212BQ14Q4>Q17O2Q3>Q10Q3BQ3_Q1:Q1>fUO2S9>O2Q10Q19Q8Kf0O2pB012>Q1\Q10Q3AQ18fTO1Q3BfVQ3_O2S9?O2S9@O2Q1BQ10f6Q9@O3S9AeS9BQ9AQ1aQ1>fVO2S9CQ1cQ14Q15fWO2Q19Q15Q4IO2pB1000pB1000S9DQ1fQ1gQ1hQ1>fYf1O3pB0000pB0120S9EQ1fQ1gQ14Q15Q8PO2pB1000pB1120S9FQ1aQ1>Q16fWO1O2S9GQ1cQ14Q15Q16fXO1O2Q19Q15Q4OO2pB1000pB1000S9HQ1fQ1gQ1hQ1>Q16fZO1f1O3pB0000pB0120S9IQ1fQ1gQ14Q15Q8UO2pB1000pB1120S9JQ2fQ2gQ2hQ2iQ10Q10Q10Q10Q10Q10Q10Q28Q1sQ29Q2:Q10Q3`Q10Q2:Q10Q6pQ3eO3S9KQ2DO3Q2:Q10Q3`Q10Q6iQ3`Q10Q78Q3jO3O3Q2:Q10Q3`Q10Q6iQ3`Q10Q6sQ2EO3O3Q2:Q10Q3`Q10Q3oQ3iO3Q2:Q10Q3`Q10Q3lQ9KO3Q3`Q10Q3pQ3iO3O3O3O3O3O3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q2GQ10Q3sf1Q2GQ10Q3tf3Q2HQ10f7O2S9LO4O4S9MQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7:Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7<Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q3|Q2RQ7>O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7;Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3xQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7=Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7?Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7@Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q3zQ1~Q2WO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ3{Q2QQ1yO1Q7BO8O8O8O8O8O8O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;pB012?pB012@pB012ApB012QQ10Q10Q10Q10Q10Q10Q10Q7CQ7EQ14f5Q3Uf6f8O2O2Q7DQ7XQ7YQ14f<f:O2Q1OQ19f=f9O2Q1RQ1OQ14Q3Bf;f<O2Q3BQ3Uf=Q1;Q1=O1O2f<O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112?pB112@pB112ApB112Qf0f]Q18f\O1Q17Q16f\O1Q51Q4ff^f3f4f9fBfDfEfJfKfOfPfUOBpB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212BQ14Q9?Q3BQ3UQ9>Q1;Q1=O1O2Q3_O2O2Q8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ10Q10Q10Q10Q10Q10Q10Q28Q1sQ29Q2:Q10Q3`Q10Q6_Q10Q1;Q2}O1O2S9NQ3`Q10Q2:Q10Q3eQ3jO3Q2EO3O3Q2:Q10Q3`Q10Q2:Q10Q3jQ3lO3S9OQ9OO3Q2:Q10Q3`Q10Q9NQ3`Q10Q9OQ3iO3O3Q2:Q10Q3`Q10Q9NQ3`Q10Q9OQ2DO3O3Q2:Q10Q3`Q10Q6jQ10Q6kQ10Q1]Q6nO3O2S9PQ3iO3Q2:Q10Q3`Q10Q9PQ2DO3Q2:Q10Q3`Q10Q9PQ2EO3Q3`Q10Q9NQ3`Q10Q3oQ2EO3O3O3O3O3O3O3O3O3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q9MQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q42Q2RQ41Q10Q4RQ10Q3|Q7AO3Q3vO3O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2UQ2RQ4RQ10Q3zQ6zO3O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7VQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q6zQ2RQ3zO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7@Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ7=Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2UQ2RQ3zO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2VQ2QQ1yO1Q1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q43Q1~Q41Q10Q3vQ3|O3O4Q21O7O8O8O8O8O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;pB012?pB012@pB012ApB012QQ10Q10Q10Q10Q10Q10Q10Q14Q3Bf1f2O2S9QQ3BQ3Uf3Q1;Q1=O1O2f2O2O2Q14f5Q3Uf6f7O2O2S9RQ1BQ10f7Q1`O3Q14f9f8O2Q48Q7YQ14f:f;O2Q1NQ19Q49Q3Bf:f;O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112?pB112@pB112ApB112Qf0f^Q17Q16f]O1Q1:Q1>f^O2Q4zf_Q18f]O1f8f:fEfKfLfPfUfVO?pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212BpB212IQ1:Q1>Q3AQ16fTO1fUO2O2S9SQ5bQ1>Q16fTO1fUQ9BQ9AQ9CQ9DQ9EQ9FQ9GQ9HQ9IQ9JQ2fQ2gQ2hQ2iQ2lQ2of0Q16f\O1fUO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212BQ9BQ9AQ9CQ9DQ9EQ9FQ9GQ9HQ9IQ9JQ2fQ2gQ2hQ2iQ2lQ2of0f]fKO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212BO5O6Q19f6Q9SO2S9TeQ9TQ2zf7Q2{Q1JQ19f7Q30O2Q8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ1aQ1>Q3AQ16f\O1f]O2O2S9UQ1cQ14Q15Q3AQ16f]O1f^O2S9VO2Q19Q15Q1:Q1>Q3AQ16f^O1f_O2S9WO2O2pB1000pB1000S9XQ1fQ1gQ1hQ1>Q3AQ16f_O1f`O2S9Yf1O3pB0000pB0120S9ZQ1fQ1gQ14Q15Q1:Q1>Q9YO2S9[O2pB1000pB1120S9\Q2lQ2of0fAf@O2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ3;f7Q1:Q1>Q86O2Q2[f0Q3<Q1>Q86Q17Q8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ9UQ9XQ9ZQ9\Q27pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ8NQ8MQ8OQ8QQ8RQ8SQ8TQ8VQ8WQ8XQ2fQ2gQ2hQ2iQ9UQ9XQ9ZQ9\Q9;Q9=Q92pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BO5O5O4O2Q1BQ10Q3=f7O1f7O3Q3>Q10f8Q10Q13Q1BQ1CQ1DO1Q1HQ1DQ3RQ3SfWO1O1S9]Q1IQ3AQ16fWO1fXO2S9^f0O2O3Q1HQ1DQ1HQ1DQ9]Q1IQ16fWO1Q18fWO1O2S9_O3Q1IfXfYO2S9`O3O3Q13Q13Q14Q15Q9^O2Q14Q9^Q17O2O2Q13Q2mQ19f0Q1:Q1>Q9^O2O2O2O2O2pB012>Q2{Q1BQ1CQ1DO1Q1HQ1DQ7zQ1IQ7vf8O2S9aO3Q7}O3Q13Q13Q14Q15Q7vO2Q14Q7vQ17O2O2S9bQ13Q14Q15f8O2S9cQ19f8Q1:Q1>Q7vO2O2S9dO2S9eO2Q5;Q1CQ1DO1Q1HQ1DQ7zQ8BO3Q1CQ1DO1Q1BQ1CQ1DO1Q1HQ1DQ9]Q1IQ9^f9O2O3f0O3pB012bQ3>Q1CQ1DO1Q8BQ1CQ1DO1Q1BQ1CQ1DO1f0Q1HQ1DQ9_Q9`O3O3pB012bQ1\Q1CQ1DO1Q8BO2Q1IQ7vQ4YO2Q8LQ16fVO1fWQ18fVO1fXQ4[Q4ZQ4\Q4^Q4_Q4aQ4bQ4dQ4eQ4gQ2fQ2gQ2hQ2iQ1aQ1>Q9VO2S9fQ1cQ14Q15Q9WO2Q19Q15Q9[O2pB1000pB1000S9gQ1fQ1gQ1hQ1>Q3AQ16f`O1faO2S9hf1O3pB0000pB0120S9iQ1fQ1gQ14Q15Q1:Q1>Q9hO2O2pB1000pB1120S9jQ2lQ2of0Q16f`O1fYO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ4[Q4ZQ4\Q4^Q4_Q4aQ4bQ4dQ4eQ4gQ2fQ2gQ2hQ2iQ9fQ9gQ9iQ9jQ2lQ2of0fafOO2pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ4[Q4ZQ4\Q4^Q4_Q4aQ4bQ4dQ4eQ4gQ2fQ2gQ2hQ2iQ9fQ9gQ9iQ9jQ8aQ8bf0Q5gQ18f`O1fSfTO4pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BO7O6Q1BQ1CQ1DO1Q9aQ8BO3S9keQ9kQ1\Q1CQ1DO1Q9]O2Q1BQ1CQ1DO1Q9]Q9]O3Q8gQ8hQ8hQ1BQ1CQ1DO1Q3RQ3SfZO1O1S9lQ9lO3Q1BQ1CQ1DO1Q1IQ3AQ16f[O1f\O2f=O2Q8oO3Q5ZQ1CQ1DO1Q1HQ1DQ3RQ3Sf\O1O1S9mQ1IQ8qf>O2S9nO3S9oQ9oQ1HQ1DQ9mQ1HQ1DQ1IQ16f\O1Q18f\O1O2Q1If]f^O2O3S9pO3Q5_Q8pQ1CQ1DO1Q8pf0Q1IQ5\Q16f]O1f^O2f?O2O1pB012GQ1HQ1DQ9mO2S9qQ9qQ1\Q8pQ9qO2O6Q5_Q1CQ1DO1Q1CQ1DO1Q9qQ9nQ9pf0O6O6pB012cpB012HpB012If0O1pB212If0O1pB212If0O1pB212IQ7}Q94Q1DQ7zQ7{Q7|O4O6Q2{Q9bQ9eQ4[Q4ZQ4\Q4^Q4_Q4aQ4bQ4dQ4eQ4gQ2fQ2gQ2hQ2iQ9fQ9gQ9iQ9jQ10Q10Q10Q28Q1sQ29Q2:Q10Q3lQ2:Q10Q3pQ2EO3O3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q4QQ1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ99Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ5SQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2XQ2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ2YQ2QQ1yO1Q8`Q1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ5TO4Q21O7Q9:O7O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;Q10Q10Q10Q9<Q8zQ1?Q1?Q13Q14Q15Q3Af4f5O2S9rO2Q14Q9rf6O2O2pB1000pB1000pB1000pB1000pB1129pB112:pB112;f0Q17faQ16f`O1f=fHfOfYO7pB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ2{Q9cQ9dQ4[Q4ZQ4\Q4^Q4_Q4aQ4bQ4dQ4eQ4gQ2fQ2gQ2hQ2iQ9fQ9gQ9iQ9jQ10Q10Q10Q10Q10Q10Q10Q28Q1sQ29Q2:Q10Q3`Q10Q9NQ3`Q10Q2:Q10Q6eQ6pO3S9sQ2:Q10Q6vQ3eO3O3O3Q2:Q10Q3`Q10Q9NQ3`Q10Q9sQ3oO3O3Q2:Q10Q3`Q10Q3mQ3mO3Q2:Q10Q3`Q10Q9NQ3nO3Q2:Q10Q3`Q10Q6rQ9sO3Q3`Q10Q6rQ2EO3O3O3O3O3O3Q2FO2Q1rQ1sO1O3Q1CQ1sO1Q2GQ10Q2GQ10Q2GQ10Q1tQ10O1f4Q9LO4f2Q3rO4f1Q3uO4Q1uQ10O1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q2LQ10Q1<Q3yO1O2S9tQ2NQ43O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q40Q10Q3|Q3zO3Q2RQ2UO4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q3|Q2RQ72O4Q21O7Q2QQ1yO1Q2KQ1wQ10O1Q1xQ1yQ1yQ1zQ1vQ1wQ10O1Q1xQ1yQ1yQ1zQ1{Q10Q1}Q2RQ9tO4Q21O7Q2QQ1yO1Q45O8O8O8O8Q23Q26pB2121pB2122pB2123pB0129pB012:pB012;pB012?pB012@pB012ApB012QQ10Q10Q10Q10Q10Q10Q10Q1BQ10f6Q3Af0Q9QO2O3Q14Q3Af4f6O2f5O2Q9RQ1KQ19Q15f6O2Q1BQ10f9Q1`O3Q1JQ14f<f;O2Q1OQ1KQ7FQ1RQ14Q15Q3Af<Q3Bf=f>O2O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1129pB112:pB112;pB112?pB112@pB112ApB112Qf0fBfaQ17Q16f`O1Q5gfbQ18f`O1f9f<f=fAfFfHfJfNfOfTfXfYOCpB2124pB2125pB2126pB2127pB2128pB212<pB212=pB212DpB212EpB212BQ9cef1O4O4O4Q3=f8O1f0O6Q13Q1BQ1CQ1DO1Q1HQ1DQ3RQ3SQ3VQ3SfVO1Q3=f8O1Q7vO3S9uO1O1Q1IQ16Q9uO1S9vQ18Q9uO1S9wO2O3Q7}O3Q13Q13Q14Q15Q9vO2Q14Q9vQ17O2O2Q13Q14Q15Q9wO2Q19Q9wQ1:Q1>Q9vO2O2O2O2O2ei2g3HXupB212gi2h4HXltpB212hi2i3HlepB212ii2j5HkeeppB012jf0O1i2k1bn200212k00001021100011000i2l2b1pB212li2m2b0pB212mi2n3HX0pB212npB212WQ3?Q18fMO1Q3@Q3=fOO1Q16fMO1O2O2f0O6Q13Q1BQ1CQ1DO1Q1EQ1FfOfNfMO3S9xO1Q1HQ1DQ1EfMO1Q1IfNfOO2O3O3Q12Q9xO1O2ei2o6HmergepB212oi2p5Hu16vpB212pi2q3HpnpB212qi2r3HpvpB212ri2s4Hp16pB212si2t2HBpB212ti2u4HvhipB012ui2v4HvlopB012vf1f0O2n2001000000121000000pB012Ii2w4Hn16pB012wi2x3Hn0pB012xf1f0O2n2001000000121000000pB012Ii2y3Hb1pB012yi2z3Hb0pB012zf1f0O2n2001000000121000000pB012Ii2{4Hv16pB012{i2|3Hv0pB012|f1f0O2n2001000010121000000pB012If1f0O2n2001000000121000000pB012IpB012ki2}1npB012}i2~1vpB012~o").
Qed.

(** ** 6. [bi_flush] is a stream no-op

    The dual of [ZBitsBridge.br_stream_pullbyte] ("buffering is a no-op at
    spec level"), and for the same reason: moving bits from the register to
    the queue moves them across the [++] in [bw_stream] and nowhere else. *)

Theorem bw_flush_stream : forall b,
  bw_wf b -> bw_stream (bw_flush b) = bw_stream b /\ bw_wf (bw_flush b).
Proof.
  intros b [[Hv0 Hv16] [Hb0 Hb1]].
  assert (HB : Buf_size = 16) by reflexivity.
  assert (Hpv : 0 < 2 ^ bw_valid b) by (apply Z.pow_pos_nonneg; lia).
  unfold bw_flush, bw_stream, bw_wf.
  destruct (Z.eqb_spec (bw_valid b) 16) as [E16|E16].
  - cbn [bw_out bw_buf bw_valid].
    rewrite bw_put_short_out, bytes_bits_app, zwrite_0, app_nil_r.
    split; [|split; [lia|rewrite Z.pow_0_r; lia]].
    f_equal. rewrite E16. apply bytes_bits_short.
  - destruct (Z.leb_spec 8 (bw_valid b)) as [E8|E8].
    + cbn [bw_out bw_buf bw_valid].
      rewrite bw_put_byte_out, bytes_bits_app, <- app_assoc.
      split.
      * f_equal. cbn [bytes_bits flat_map]. rewrite app_nil_r.
        rewrite (zwrite_cut 8 (bw_valid b) (bw_buf b)) by lia.
        f_equal.
        -- rewrite byte_bits_zwrite. symmetry. apply zwrite_mod. lia.
        -- rewrite Z.shiftr_div_pow2 by lia. reflexivity.
      * split; [lia|].
        rewrite Z.shiftr_div_pow2 by lia.
        split; [apply Z.div_pos; lia|].
        apply Z.div_lt_upper_bound; [lia|].
        rewrite <- Z.pow_add_r by lia.
        replace (8 + (bw_valid b - 8)) with (bw_valid b) by lia. lia.
    + split; [reflexivity | split; lia].
Qed.

(** ** 7. [bi_windup] pads with zeros, and that is OBSERVABLE

    Not a no-op: [bi_windup] rounds the stream up to a byte boundary by
    emitting the register with its high bits (which are zero by the
    invariant) included.  Stating windup as stream-preserving would be
    FALSE, and the padding is exactly what a byte-level consumer sees, so
    it is named. *)

Definition bw_pad (b : BW) : Z :=
  if Z.ltb 8 (bw_valid b) then Buf_size - bw_valid b
  else if Z.ltb 0 (bw_valid b) then 8 - bw_valid b
  else 0.

Theorem bw_windup_stream : forall b,
  bw_wf b ->
  bw_stream (bw_windup b)
  = bw_stream b ++ repeat false (Z.to_nat (bw_pad b)).
Proof.
  intros b [[Hv0 Hv16] [Hb0 Hb1]].
  assert (HB : Buf_size = 16) by reflexivity.
  assert (Hpv : 0 < 2 ^ bw_valid b) by (apply Z.pow_pos_nonneg; lia).
  unfold bw_windup, bw_stream, bw_pad; cbn [bw_out bw_buf bw_valid].
  rewrite zwrite_0, app_nil_r.
  (* in every branch the emitted bytes are [zwrite W buf] for the branch
     width W, and buf's bits above bw_valid are zero *)
  assert (Hpad : forall W, bw_valid b <= W ->
            zwrite W (bw_buf b)
            = zwrite (bw_valid b) (bw_buf b) ++ repeat false (Z.to_nat (W - bw_valid b))).
  { intros W HW.
    rewrite (zwrite_cut (bw_valid b) W (bw_buf b)) by lia.
    rewrite (Z.mod_small (bw_buf b) (2 ^ bw_valid b)) by lia.
    f_equal. rewrite (Z.div_small (bw_buf b) (2 ^ bw_valid b)) by lia.
    apply zwrite_zero. lia. }
  destruct (Z.ltb_spec 8 (bw_valid b)) as [E8|E8].
  - rewrite bw_put_short_out, bytes_bits_app, <- app_assoc.
    f_equal.
    rewrite bytes_bits_short.
    change (zwrite 16 (bw_buf b)) with (zwrite Buf_size (bw_buf b)).
    apply Hpad. lia.
  - destruct (Z.ltb_spec 0 (bw_valid b)) as [E0|E0].
    + rewrite bw_put_byte_out, bytes_bits_app, <- app_assoc.
      f_equal.
      cbn [bytes_bits flat_map]. rewrite app_nil_r.
      replace (byte_bits (u8 (bw_buf b))) with (zwrite 8 (bw_buf b)).
      2:{ unfold zwrite; cbn [Z.to_nat].
          rewrite byte_bits_u8, byte_bits_write_bits. reflexivity. }
      apply Hpad. lia.
    + replace (bw_valid b) with 0 by lia.
      rewrite zwrite_0, app_nil_r. cbn [Z.to_nat repeat]. now rewrite app_nil_r.
Qed.

(** The reason windup matters to every consumer above this file: AFTER it,
    the abstract stream IS the byte stream, so a bit-level statement can be
    handed over as a statement about the bytes the harness actually
    compares. *)
Corollary bw_windup_bytes : forall b,
  bw_wf b ->
  bw_valid (bw_windup b) = 0
  /\ bw_stream (bw_windup b) = bytes_bits (bw_out (bw_windup b)).
Proof.
  intros b Hwf. split; [apply bw_windup_empty|].
  unfold bw_stream.
  destruct (bw_windup_empty b) as [_ Hv]. rewrite Hv, zwrite_0.
  apply app_nil_r.
Qed.

Lemma bw_windup_wf : forall b, bw_wf (bw_windup b).
Proof.
  intro b. assert (HB : Buf_size = 16) by reflexivity.
  unfold bw_wf. destruct (bw_windup_empty b) as [Hbuf Hval].
  rewrite Hbuf, Hval. cbn. lia.
Qed.

(** ** 8. Pins

    [bw_valid = 16] is REACHABLE, which is the header's correction to
    [Trees.tr_wf]'s [< Buf_size], exhibited as a value rather than argued:
    two 8-bit sends from an empty register land exactly on 16, and the
    third send still behaves — it pushes the full register out and installs
    the new value, which is what makes the [<= 16] invariant the right one. *)

Example bw_valid_16_reachable :
  bw_valid (bw_send_bits 170 8 (bw_send_bits 85 8 bw_init)) = 16
  /\ bw_out (bw_send_bits 170 8 (bw_send_bits 85 8 bw_init)) = [].
Proof. vm_compute. split; reflexivity. Qed.

Example bw_valid_16_then_send :
  let b := bw_send_bits 170 8 (bw_send_bits 85 8 bw_init) in
  bw_out (bw_send_bits 3 2 b) = [85; 170] /\ bw_valid (bw_send_bits 3 2 b) = 2.
Proof. vm_compute. split; reflexivity. Qed.

(** And the whole stream of those three sends is their concatenation — the
    main theorem, RUN, at a state [Trees.tr_wf] would have excluded. *)
Example bw_stream_three_sends :
  bw_stream (bw_send_bits 3 2 (bw_send_bits 170 8 (bw_send_bits 85 8 bw_init)))
  = zwrite 8 85 ++ zwrite 8 170 ++ zwrite 2 3.
Proof. vm_compute. reflexivity. Qed.

(** Windup's padding is not zero-width in general: a 2-bit register pads to
    a byte with six false bits, and the emitted byte is the value, not the
    value shifted. *)
Example bw_windup_pads_six :
  let b := bw_send_bits 3 2 bw_init in
  bw_pad b = 6 /\ bw_out (bw_windup b) = [3]
  /\ bw_stream (bw_windup b) = zwrite 2 3 ++ repeat false 6.
Proof. vm_compute. split; [reflexivity|split; reflexivity]. Qed.
