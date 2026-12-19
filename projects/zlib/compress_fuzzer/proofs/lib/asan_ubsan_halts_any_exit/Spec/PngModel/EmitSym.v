(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import Bits Huff DeflateSpec.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_EmitSym () := "K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Huff6lz_sym00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes4prod01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Huff6lz_sym01K47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4bool02K47Corelib4Init9Datatypes4list01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7EmitSym8emit_symC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7EmitSym3ll0C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7EmitSym3dl0K47Corelib4Init9Datatypes3nat01I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel;DeflateSpec>decode_lit_lenC47Corelib4Init9Datatypes3appI47Corelib4Init5Logic5False00K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Huff6lz_sym03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Huff6lz_sym02K47Corelib4Init9Datatypes3nat02K47Corelib4Init5Logic3and01I47Corelib4Init5Logic3and00C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic3notK47Corelib7Numbers7BinNums8positive02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel;DeflateSpec>decode_symbols".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Extra-bit fields

    The exact inverse of [DeflateSpec.read_extra].  That reads [e]
    bits LSB-first and ADDS the table base; this writes [v - base] in [e]
    bits, and refuses when [v] is not in the code's range.  The refusal is
    the whole content: it is what makes the inverse unconditional
    downstream. *)

Definition emit_extra (base_tbl extra_tbl : list nat) (idx v : nat)
  : option (list bool) :=
  match nth_error base_tbl idx, nth_error extra_tbl idx with
  | Some b, Some e =>
      if andb (Nat.leb b v) (Nat.ltb (v - b)%nat (2 ^ e)%nat)
      then Some (write_bits e (Z.of_nat (v - b)%nat))
      else None
  | _, _ => None
  end.

Lemma emit_extra_read : forall bt et idx v bs suffix,
  emit_extra bt et idx v = Some bs ->
  read_extra bt et idx (bs ++ suffix) = Some (v, suffix).
Proof.
  intros bt et idx v bs suffix H.
  unfold emit_extra in H. unfold read_extra.
  destruct (nth_error bt idx) as [b|] eqn:Eb; [|discriminate].
  destruct (nth_error et idx) as [e|] eqn:Ee; [|discriminate].
  destruct (andb (Nat.leb b v) (Nat.ltb (v - b)%nat (2 ^ e)%nat)) eqn:Eg;
    [|discriminate].
  apply andb_prop in Eg as [Hle Hlt].
  apply Nat.leb_le in Hle. apply Nat.ltb_lt in Hlt.
  inversion H; subst bs.
  rewrite read_bits_write_bits.
  - f_equal. f_equal. lia.
  - split; [lia|].
    rewrite two_pow_nat. apply Nat2Z.inj_lt. exact Hlt.
Qed.

(** The emitted field is exactly [e] bits wide.  Cited by the bridge, which
    has to know how much of the stream one field owns. *)
Lemma emit_extra_length : forall bt et idx v bs e,
  nth_error et idx = Some e ->
  emit_extra bt et idx v = Some bs ->
  length bs = e.
Proof.
  intros bt et idx v bs e He H. unfold emit_extra in H.
  destruct (nth_error bt idx) as [b|]; [|discriminate].
  rewrite He in H.
  destruct (andb _ _); [|discriminate].
  inversion H. apply write_bits_length.
Qed.

(** ** 2. One symbol

    [emit_sym ll dl li di s] is the bit string for symbol [s] under the two
    code-length vectors, with [li] the length code's index (code [257 + li])
    and [di] the distance code.  [li]/[di] are ignored for literals and end
    of block.  Every failure is a refusal to emit something the decoder
    could not read back: an out-of-range literal byte, a symbol with no
    codeword under [ll]/[dl], or a length/distance outside the named code's
    range. *)

Definition emit_sym (ll dl : list nat) (li di : nat) (s : lz_sym)
  : option (list bool) :=
  match s with
  | LzLit b =>
      if andb (0 <=? b) (b <? 256) then code_for ll 15%nat (Z.to_nat b) else None
  | LzEnd => code_for ll 15%nat 256%nat
  | LzRef len dist =>
      match code_for ll 15%nat (257 + li)%nat with
      | None => None
      | Some cw =>
          match emit_extra length_base length_extra li len with
          | None => None
          | Some ex =>
              match code_for dl 15%nat di with
              | None => None
              | Some dw =>
                  match emit_extra dist_base dist_extra di dist with
                  | None => None
                  | Some dx => Some (cw ++ ex ++ dw ++ dx)
                  end
              end
          end
      end
  end.

(** "Some legal emission of [s] exists" — the form the sequence theorem and
    the transcription bridge quantify over, so neither has to carry index
    arguments it does not use. *)
Definition EmitsTo (ll dl : list nat) (s : lz_sym) (bs : list bool) : Prop :=
  exists li di, emit_sym ll dl li di s = Some bs.

(** ** 3. THE PER-SYMBOL INVERSE

    Decode-of-encode, with the emitted string in front of an ARBITRARY
    suffix and the suffix returned untouched: that is the composable form,
    and it is what makes the sequence fold in section 4 a plain induction
    rather than a stream-invariant argument. *)

Theorem emit_decode_id : forall ll dl li di s bs suffix,
  ValidLengths ll 15%nat -> ValidLengths dl 15%nat ->
  emit_sym ll dl li di s = Some bs ->
  decode_lit_len ll dl (bs ++ suffix) = Some (s, suffix).
Proof.
  intros ll dl li di s bs suffix Hll Hdl H.
  destruct s as [b | len dist | ].
  - (* literal *)
    cbn [emit_sym] in H.
    destruct (andb (0 <=? b) (b <? 256)) eqn:Eg; [|discriminate].
    apply andb_prop in Eg as [Hlo Hhi].
    apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi.
    unfold decode_lit_len.
    rewrite (hdecode_code_for ll 15%nat (Z.to_nat b) bs suffix Hll H).
    replace (Nat.ltb (Z.to_nat b) 256) with true
      by (symmetry; apply Nat.ltb_lt; lia).
    rewrite Z2Nat.id by lia. reflexivity.
  - (* length/distance pair *)
    cbn [emit_sym] in H.
    destruct (code_for ll 15%nat (257 + li)%nat) as [cw|] eqn:Ec; [|discriminate].
    destruct (emit_extra length_base length_extra li len) as [ex|] eqn:Ee;
      [|discriminate].
    destruct (code_for dl 15%nat di) as [dw|] eqn:Ed; [|discriminate].
    destruct (emit_extra dist_base dist_extra di dist) as [dx|] eqn:Ex;
      [|discriminate].
    inversion H; subst bs.
    unfold decode_lit_len.
    rewrite <- !app_assoc.
    rewrite (hdecode_code_for ll 15%nat (257 + li)%nat cw
                              (ex ++ dw ++ dx ++ suffix) Hll Ec).
    replace (Nat.ltb (257 + li)%nat 256) with false
      by (symmetry; apply Nat.ltb_ge; lia).
    replace (Nat.eqb (257 + li)%nat 256) with false
      by (symmetry; apply Nat.eqb_neq; lia).
    replace ((257 + li) - 257)%nat with li by lia.
    rewrite (emit_extra_read length_base length_extra li len ex
                             (dw ++ dx ++ suffix) Ee).
    rewrite (hdecode_code_for dl 15%nat di dw (dx ++ suffix) Hdl Ed).
    rewrite (emit_extra_read dist_base dist_extra di dist dx suffix Ex).
    reflexivity.
  - (* end of block *)
    cbn [emit_sym] in H.
    unfold decode_lit_len.
    rewrite (hdecode_code_for ll 15%nat 256%nat bs suffix Hll H).
    reflexivity.
Qed.

Corollary EmitsTo_decode : forall ll dl s bs suffix,
  ValidLengths ll 15%nat -> ValidLengths dl 15%nat ->
  EmitsTo ll dl s bs ->
  decode_lit_len ll dl (bs ++ suffix) = Some (s, suffix).
Proof.
  intros ll dl s bs suffix Hll Hdl [li [di He]].
  exact (emit_decode_id ll dl li di s bs suffix Hll Hdl He).
Qed.

(** ** 4. A SYMBOL SEQUENCE

    [decode_symbols] stops at the FIRST end-of-block and returns it as the
    last element.  So the composable statement is over a BODY of non-end
    symbols plus a separately-emitted end marker, and the
    "no interior [LzEnd]" premise is load bearing rather than decoration —
    [interior_end_witness] in section 6 exhibits a body it kills, as a
    value. *)

Theorem emit_decode_seq : forall ll dl body bss bend suffix,
  ValidLengths ll 15%nat -> ValidLengths dl 15%nat ->
  Forall2 (EmitsTo ll dl) body bss ->
  Forall (fun s => lz_is_end s = false) body ->
  EmitsTo ll dl LzEnd bend ->
  decode_symbols ll dl (concat bss ++ bend ++ suffix)
    = Some (body ++ [LzEnd], suffix).
Proof.
  intros ll dl body. induction body as [|s body IH];
    intros bss bend suffix Hll Hdl H2 Hnb Hend.
  - inversion H2; subst bss. cbn [concat app].
    rewrite decode_symbols_unfold.
    rewrite (EmitsTo_decode ll dl LzEnd bend suffix Hll Hdl Hend).
    reflexivity.
  - inversion H2 as [|s0 bs body0 bss0 Hs Hrest Es Ebss]; subst s0 body0.
    subst bss.
    inversion Hnb as [|s1 body1 Hhead Htail]; subst s1 body1.
    cbn [concat]. rewrite <- app_assoc.
    rewrite decode_symbols_unfold.
    rewrite (EmitsTo_decode ll dl s bs (concat bss0 ++ bend ++ suffix)
                            Hll Hdl Hs).
    rewrite Hhead.
    rewrite (IH bss0 bend suffix Hll Hdl Hrest Htail Hend).
    reflexivity.
Qed.

(** ** 5. What the sequence resolves to

    The point of the layer, stated: a body of literals and in-range
    references round-trips THROUGH the bit stream, so the LZ77 resolution
    the decoder performs is the resolution of the symbols the encoder
    chose.  [Huff.resolve_lz] is applied to the decoded list; this says it
    is applied to the emitted one. *)

Corollary emit_decode_resolves : forall ll dl body bss bend suffix acc out,
  ValidLengths ll 15%nat -> ValidLengths dl 15%nat ->
  Forall2 (EmitsTo ll dl) body bss ->
  Forall (fun s => lz_is_end s = false) body ->
  EmitsTo ll dl LzEnd bend ->
  resolve_lz body acc = Some out ->
  exists syms rem,
    decode_symbols ll dl (concat bss ++ bend ++ suffix) = Some (syms, rem)
    /\ resolve_lz syms acc = Some out
    /\ rem = suffix.
Proof.
  intros ll dl body bss bend suffix acc out Hll Hdl H2 Hnb Hend Hres.
  exists (body ++ [LzEnd]), suffix.
  split; [exact (emit_decode_seq ll dl body bss bend suffix Hll Hdl H2 Hnb Hend)|].
  split; [|reflexivity].
  clear H2 Hend. revert acc out Hres Hnb.
  induction body as [|s body IH]; intros acc out Hres Hnb.
  - cbn [app]. cbn [resolve_lz] in Hres |- *. inversion Hres; reflexivity.
  - inversion Hnb as [|s1 body1 Hhead Htail]; subst s1 body1.
    destruct s as [b | len dist | ]; [| |discriminate].
    + cbn [app resolve_lz] in *. apply IH; assumption.
    + cbn [app resolve_lz] in *.
      destruct (orb (Nat.eqb dist 0) (Nat.ltb (length acc) dist));
        [discriminate|].
      apply IH; assumption.
Qed.

(** ** 6. Computational pins

    Each says what wrong implementation it catches.  A pin that only
    restated a definition would catch nothing and is not written.  The
    instance throughout is the RFC 1951 §3.2.6 FIXED pair, because
    [DeflateSpec.v:1314-1318] discharges [ValidLengths] for it by
    computation, so the theorems above can actually be RUN here and this
    file's premises are demonstrably satisfiable rather than merely
    quantified over. *)

Definition ll0 : list nat := fixed_lit_lengths.
Definition dl0 : list nat := fixed_dist_lengths.

(** *** 6.1 The simplest end-to-end instance: one literal

    Catches a wrong codeword orientation, a wrong [maxBits], and an
    off-by-one in the [sym < 256] test at the boundary.  Both endpoints of
    the literal range are checked, and 256 (end of block) is checked to
    land on [LzEnd] and NOT on [LzLit 256]. *)

Example emit_lit_0_roundtrip :
  match emit_sym ll0 dl0 0%nat 0%nat (LzLit 0) with
  | Some bs => decode_lit_len ll0 dl0 (bs ++ [true; false])
               = Some (LzLit 0, [true; false])
  | None => False
  end.
Proof. ltac2:(KReplay.run1 (kr_t_EmitSym ()) [] "p%1p'2g0000g000JS10g000lg001LS11g002nS12g003NS13O1O2S14O1S15g003nQ14g004PQ11Q12Q13O1g0050S16g006RS17O1g0070S18Q13g007PQ18Q13g0080g008PQ13O1O3O3S19O4O2S1:O2Q10Q12Q13O1p-0g0090g00:US1;g00<5S1<g00=US1=Q1=Q16Q17O1O5g00>4Q15g00>NQ1;Q1<g00@=Q13f0Q19O3O3Q1:O3g00@Zi201xi212bsn10112000021012100do").
Qed.

Example emit_lit_255_roundtrip :
  match emit_sym ll0 dl0 0%nat 0%nat (LzLit 255) with
  | Some bs => decode_lit_len ll0 dl0 (bs ++ [true; false])
               = Some (LzLit 255, [true; false])
  | None => False
  end.
Proof. ltac2:(KReplay.run1 (kr_t_EmitSym ()) [] "p%1p'2g0000g000JS10g000lg001LS11g002nS12g003NS13O1O2S14O1S15g003nQ14g004PQ11Q12Q13O1g0050g00A7g00AUS16Q16Q16Q16Q16Q16Q16g00B:O1O1O1O1O1O1O1O1O1S17g0070S18Q13g007PQ18Q13g0080g008PQ13O1O3O3S19O4O2S1:O2Q10Q12Q13O1p-0g0090g00:US1;g00<5S1<g00=US1=Q1=Q17O5g00>4Q15g00>NQ1;Q1<g00@=Q13f0Q19O3O3Q1:O3g00@Zi201xi212bsn10112000021112100do").
Qed.

Example emit_end_roundtrip :
  match emit_sym ll0 dl0 0%nat 0%nat LzEnd with
  | Some bs => decode_lit_len ll0 dl0 (bs ++ [true]) = Some (LzEnd, [true])
  | None => False
  end.
Proof. ltac2:(KReplay.run1 (kr_t_EmitSym ()) [] "p%1p'2g0000g000JS10g000lg001LS11g002nS12g003NS13O1O2S14O1S15g003nQ14g004PQ11Q12Q13O1g00B_S16g0070Q13g007Pg008PQ13O1O3S17O4O2S18O2Q10Q12Q13O1p-0g0090g00:US19g00<5S1:g00=US1;Q1;Q16O5g00>4Q15g00>NQ19Q1:g00@=Q13f0Q17O3O3Q18O3g00@Zi201xi212bsn10112000021012100do").
Qed.

(** A literal byte outside 0..255 is REFUSED, not silently truncated.  This
    is the pin for [emit_sym]'s literal guard: dropping it would emit
    [code_for ll 15 (Z.to_nat b)], which for [b = 256] is the END-OF-BLOCK
    codeword — an encoder that terminated the block on a literal. *)
Example emit_lit_256_refused : emit_sym ll0 dl0 0%nat 0%nat (LzLit 256) = None.
Proof. vm_compute. reflexivity. Qed.

Example emit_lit_neg_refused : emit_sym ll0 dl0 0%nat 0%nat (LzLit (-1)) = None.
Proof. vm_compute. reflexivity. Qed.

(** *** 6.2 Orientation, as a value

    The header claims codewords go out MSB-first while extra bits go out
    LSB-first.  191 = is not a palindrome, so the two orders are
    distinguishable, and [DeflateSpec.v:1269-1276] independently pins
    [code_for fixed_lit_lengths 15 143 = Some (code_bits 191 8)] against
    RFC 1951's own printed code values.  A file that emitted [write_bits]
    for the codeword would pass every length and range check above and fail
    this one. *)
Example emit_lit_is_msb_first :
  emit_sym ll0 dl0 0%nat 0%nat (LzLit 143) = Some (code_bits 191 8%nat)
  /\ code_bits 191 8%nat <> write_bits 8%nat 191.
Proof.
  split; [vm_compute; reflexivity|].
  vm_compute. intro H. discriminate H.
Qed.

(** *** 6.3 A reference with BOTH extra-bit fields non-empty

    Length 140 sits in length code 281 ([li = 24], base 131, 5 extra bits)
    and distance 1000 in distance code 19 (base 769, 8 extra bits), so this
    exercises the full four-field emission and catches a base/extra
    mismatch, a swapped length/distance table, and an extra field written
    in the wrong bit order. *)
Example emit_ref_roundtrip :
  match emit_sym ll0 dl0 24%nat 19%nat (LzRef 140 1000) with
  | Some bs => decode_lit_len ll0 dl0 (bs ++ [false; true])
               = Some (LzRef 140 1000, [false; true])
  | None => False
  end.
Proof. ltac2:(KReplay.run1 (kr_t_EmitSym ()) [] "p%1p'2g0000g000JS10g000lg001LS11g002nS12g003NS13O1O2S14O1S15g003nQ14g004PQ11Q12Q13O1g00DAg00EcS16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16g00=UO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S17O1O1O1O1O1S18O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S19Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q19O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O2S1:g0070S1;Q13g0080Q1;Q13g007Pg008PQ13O1O3O3S1<O4O2S1=O2Q10Q12Q13O1p-0g0090g00:US1>g00<5S1?Q18Q17Q1:O5g00>4Q15g00>NQ1>Q1?g00@=Q13f0Q1<O3O3Q1=O3g00@Zi201xi212bsn10112000021112100do").
Qed.

(** Out of the named code's range: REFUSED.  200 is not in code 281's
    131..162, and the refusal is what makes [emit_decode_id] unconditional
    — an emitter that clamped or wrapped here would decode back to a
    DIFFERENT length, which is precisely the round-trip failure the whole
    layer exists to exclude. *)
Example emit_ref_len_out_of_range :
  emit_sym ll0 dl0 24%nat 19%nat (LzRef 200 1000) = None.
Proof. vm_compute. reflexivity. Qed.

Example emit_ref_dist_out_of_range :
  emit_sym ll0 dl0 24%nat 19%nat (LzRef 140 2000) = None.
Proof. vm_compute. reflexivity. Qed.

(** Distance codes 30 and 31 have no [dist_base] entry, so they cannot be
    emitted — the encoder-side counterpart of
    [DeflateSpec.fixed_dist_code_30_rejected]. *)
Example emit_dist_code_30_refused :
  emit_sym ll0 dl0 24%nat 30%nat (LzRef 140 1000) = None.
Proof. vm_compute. reflexivity. Qed.

(** *** 6.4 RFC 1951's table anomaly, and why the statement is index-parametric

    Length 258 is representable TWO ways: code 284 ([li = 27], base 227 with
    5 extra bits, so 227..258) and code 285 ([li = 28], base 258 with none).
    zlib's [_length_code] picks 285.  The two emissions DIFFER as bit
    strings and BOTH decode back to 258.  That is the whole justification
    for making the index an argument rather than computing it here: a
    file that hard-coded either choice would be wrong about the other, and
    the transcription bridge needs zlib's. *)
Example emit_258_two_ways :
  match emit_sym ll0 dl0 27%nat 0%nat (LzRef 258 1),
        emit_sym ll0 dl0 28%nat 0%nat (LzRef 258 1) with
  | Some b27, Some b28 =>
      b27 <> b28
      /\ decode_lit_len ll0 dl0 b27 = Some (LzRef 258 1, [])
      /\ decode_lit_len ll0 dl0 b28 = Some (LzRef 258 1, [])
  | _, _ => False
  end.
Proof.
  ltac2:(KReplay.run1 (kr_t_EmitSym ()) [] "p%1p'2g00FBS10g00>4S11g002nS12g003NS13O1g0070S14Q13g007PS15Q14Q13Q15Q14Q13g0080S16Q14Q13Q16Q14Q13Q16Q14Q13Q15Q14Q13Q16Q14Q13Q16Q14Q13Q15Q14Q13Q15Q14Q13Q15Q14Q13Q15Q14Q13Q15Q14Q13Q16Q14Q13Q16Q14Q13Q16Q14Q13Q16Q14Q13Q16g008PS17Q13O1O3O3O3O3O3O3S18O3O3O3O3O3O3O3O3O3O3O3O3S19Q14Q13Q15Q14Q13Q15Q14Q13Q16Q14Q13Q16Q14Q13Q16Q14Q13Q15Q14Q13Q16Q18O3O3O3O3O3O3O3S1:O3S1;g00@ZS1<i201xpB1120g00F]S1=Q11g000JS1>g000lg001LS1?Q12Q13O1O2S1@O1S1Ag003nQ1@g004PQ1?Q12Q13O1g00DAg00EcS1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1BQ1Bg00=US1CO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1DO1S1EO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Q1BQ1CO1O2S1FQ17Q13O1O4O2S1GQ1GO3S1HQ1HO2Q1;g00G8Q12Q13O1Q19Q12Q13O1Q12Q13p-0f0Q1<Q12Q13p-0f0Q1<Q12Q13p-0f0Q1<Q12Q13p-0f0Q1<Q12Q13p-0f0Q1<Q12Q13p-0f0Q1<Q12Q13p-0f0Q1<Q12Q13p-0f0Q1<Q13p-0f1Q1<g00GTi211bn0112100020000i221ln10112200020020121122n10112200020020121122n10112200020020121122n10112200020020121122n10112200020020121122n10112200020020121122n10112200020020121122n10112200020020121122i231epB0123g00H0Q1:f0O6Q1<g00HLQ1<f0O2i242H0pB2124i251HpB0125Q10Q1HQ1Hg0000Q1AQ1GO2S1IQ1IO4O4Q1>Q12Q13O1p-0g0090S1Jg00:US1Kg00<5S1LQ1DQ1CQ1FO5Q1>Q12Q13O1p-0Q1JQ1KQ1LQ1EQ1CQ1FO5Q1=g00HkQ11Q12Q13O1f1f0O3O1Q1=Q11Q1Ag00>NS1MQ1KQ1Lf1O3Q1GO3Q11Q1AQ1MQ1KQ1Lf0O3Q1GO3O2O2Q1<i263b28n10112000021112600Q1<i273b27n10112000021112700do").
Qed.

(** *** 6.5 THE NECESSITY WITNESS for "no interior end-of-block"

    Exhibited as a VALUE: the premise's necessity is
    shown by computing what actually happens without it, not by asserting
    that the proof needs it.  [decode_symbols] stops at the FIRST [LzEnd],
    so for the body [[LzEnd; LzLit 65]] it returns a ONE-element list with
    the second symbol's bits left in the remainder — so
    [emit_decode_seq]'s conclusion is FALSE for that body, and dropping the
    [Forall] premise would make the theorem unsound rather than merely
    weaker. *)

Example interior_end_witness :
  match emit_sym ll0 dl0 0%nat 0%nat LzEnd, emit_sym ll0 dl0 0%nat 0%nat (LzLit 65) with
  | Some be, Some ba =>
      decode_symbols ll0 dl0 (be ++ ba ++ be) = Some ([LzEnd], ba ++ be)
  | _, _ => False
  end.
Proof. ltac2:(KReplay.run1 (kr_t_EmitSym ()) [] "p%1p'2g0000g000JS10g000lg002nS11g001LS12O1Q11g003NS13O1O2S14O1S15g003nS16Q14g004PS17Q11Q12O1Q11Q13O1g0070S18Q12g00B_S19g008PS1:Q12O1O3S1;Q18Q13g0080S1<Q18Q13g007PS1=Q18Q13Q1=Q18Q13Q1=Q18Q13Q1<Q18Q13Q1<Q18Q13Q1<Q18Q13Q1=Q18Q13Q1<Q18Q13Q1<Q18Q13Q1<Q18Q13Q1<Q18Q13Q1<Q18Q13Q1<Q18Q13Q1<Q1:Q13O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O4O2O2Q10Q11Q13O1p-0g0090S1>g00:US1?g00<5S1@g00=US1AQ1AQ19O5Q10Q11Q13O1p-0Q1>Q1?Q1@Q1AQ1Ag0050g00A7g00AUg00IDS1BQ1BQ1BQ1BQ1Bg00B:O1O1O1O1O1O1O1O1O5g00>4Q15g00IiQ1?Q1@g00@=S1CQ13f1Q1CQ13f0f1O3S1DO3O3Q16Q14Q17Q11Q12O1Q11Q13O1Q1;Q1DO4O2O3g00@ZS1Ei201xi212ban10112000021012100Q1Ei222ben10112000021112200do").
Qed.

Example interior_end_witness_refutes_conclusion :
  match emit_sym ll0 dl0 0%nat 0%nat LzEnd, emit_sym ll0 dl0 0%nat 0%nat (LzLit 65) with
  | Some be, Some ba =>
      decode_symbols ll0 dl0 (be ++ ba ++ be)
        <> Some ([LzEnd; LzLit 65] ++ [LzEnd], @nil bool)
  | _, _ => False
  end.
Proof. ltac2:(KReplay.run1 (kr_t_EmitSym ()) [] "p%1p'2g00>4S10g000JS11g000lS12g002nS13g001LS14O1Q13g003NS15O1O2S16O1S17g003nS18Q16g004PS19Q13Q14O1Q13Q15O1g0070S1:Q14g00B_S1;g008PS1<Q14O1O3S1=Q1:Q15g0080S1>Q1:Q15g007PS1?Q1:Q15Q1?Q1:Q15Q1?Q1:Q15Q1>Q1:Q15Q1>Q1:Q15Q1>Q1:Q15Q1?Q1:Q15Q1>Q1:Q15Q1>Q1:Q15Q1>Q1:Q15Q1>Q1:Q15Q1>Q1:Q15Q1>Q1:Q15Q1>Q1<Q15O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O4O2S1@Q18Q16Q19Q13Q14O1Q13Q15O1Q1:Q14Q1;Q1:Q14g0050g00A7g00AUg00IDS1AQ1AQ1AQ1AQ1Ag00B:O1O1O1O1O1O1O1O1S1BQ1=O3O3Q1<Q15O1O4O2S1CO3g00G8Q17Q1@Q17Q11Q16p-0f0Q12Q13Q14O1Q13Q15O1p-0f0Q13Q14p-0f1g00@ZS1DQ13Q14p-0f0g00GTQ1Di201ln10112000020020000000n10112000020020120120i211pn2001121000120120120Q1Di221on10112200021012100i231epB0123g00H0Q1Cf0O6Q1Dg00HLQ1Df0O2i242H0pB2124i251HpB0125Q11Q13Q15O1p-0g0090S1Eg00:US1Fg00<5S1Gg00=US1HQ1HQ1;O5Q11Q13Q15O1p-0Q1EQ1FQ1GQ1HQ1HQ1BO5g00HkQ10Q17g00IiQ1FQ1Gg00@=S1IQ15f1Q1IQ15f0f1O3O3O3Q18Q16Q19Q13Q14O1Q13Q15O1Q1IQ14Q1:Q14Q1;Q1:Q14Q1BQ1<Q14O1O3O3Q1=O3Q1<Q15O1O4O2O3O1Q1Di261xi272ban10112600021112700Q1Di282ben10112600021112800do").
Qed.

(** *** 6.6 NON-VACUITY: the sequence theorem, RUN

    Not a computation — an application of [emit_decode_seq] at the fixed
    trees, with [ValidLengths] discharged by [DeflateSpec]'s own lemmas.
    If any premise of the theorem were unsatisfiable this would not
    typecheck. *)

Example seq_at_fixed_trees : forall be ba suffix,
  emit_sym ll0 dl0 0%nat 0%nat LzEnd = Some be ->
  emit_sym ll0 dl0 24%nat 19%nat (LzRef 140 1000) = Some ba ->
  decode_symbols ll0 dl0 (ba ++ be ++ suffix)
    = Some ([LzRef 140 1000] ++ [LzEnd], suffix).
Proof.
  intros be ba suffix He Ha.
  replace (ba ++ be ++ suffix) with (concat [ba] ++ be ++ suffix)
    by (cbn [concat]; rewrite app_nil_r; reflexivity).
  apply emit_decode_seq.
  - exact fixed_lit_valid.
  - exact fixed_dist_valid.
  - constructor; [exists 24%nat, 19%nat; exact Ha | constructor].
  - constructor; [reflexivity | constructor].
  - exists 0%nat, 0%nat; exact He.
Qed.

(** *** 6.7 Coverage WITNESSES for index selection — witnesses, not theorems

    The header says this file does not prove that every length has a code.
    These are the honest weaker artefacts: a bounded search finds an index
    for every match length 3..258, and for both ENDPOINTS of every distance
    code's range.  They are what a selector's totality proof would have to
    beat, and they are labelled witnesses so nobody cites them as one.
    (The distance side is endpoint coverage, not the full 1..32768: the
    unary [nat] arithmetic makes the full sweep expensive and the endpoints
    are the structural check — a wrong base or extra width moves an
    endpoint.) *)

Definition some_index (base_tbl extra_tbl : list nat) (n v : nat) : option nat :=
  find (fun i => match emit_extra base_tbl extra_tbl i v with
                 | Some _ => true | None => false end)
       (seq 0 n).

Example emit_len_total_witness :
  forallb (fun v => match some_index length_base length_extra 29%nat v with
                    | Some _ => true | None => false end)
          (seq 3 256) = true.
Proof. vm_compute. reflexivity. Qed.

Definition dist_endpoints : list nat :=
  flat_map (fun i => match nth_error dist_base i, nth_error dist_extra i with
                     | Some b, Some e => [b; (b + 2 ^ e - 1)%nat]
                     | _, _ => []
                     end)
           (seq 0 30).

Example emit_dist_endpoints_witness :
  forallb (fun v => match some_index dist_base dist_extra 30%nat v with
                    | Some _ => true | None => false end)
          dist_endpoints = true.
Proof. vm_compute. reflexivity. Qed.

(** And the negative that makes the two above informative: 2 is NOT a match
    length (RFC 1951's shortest match is 3) and 0 is not a distance, so the
    search must FAIL on them.  Without this, a [some_index] that returned
    [Some 0] unconditionally would pass both witnesses. *)
Example emit_len_2_has_no_code :
  some_index length_base length_extra 29%nat 2%nat = None.
Proof. vm_compute. reflexivity. Qed.

Example emit_dist_0_has_no_code :
  some_index dist_base dist_extra 30%nat 0%nat = None.
Proof. vm_compute. reflexivity. Qed.
